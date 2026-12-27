import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31748 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506533) (lf 122056528592928) (lf 155655)) (node (lf 3825541157) (lf 1035926877187244060) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 1080959575597416494) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 124809334964250) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 1089564) (lf 120960775290940) (lf 9597722763)) (node (lf 1466419) (lf 95660598984734) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 1008919572671742006) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549861) (lf 990873291277369356) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111059) (lf 1026919680013271092) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 131948912214046) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862871) (lf 9372026955618059157562) (lf 140202833862871) (lf 140202833862871)) (node (lf 3449251) (lf 738668408241160206) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 16912449541) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973286981) (lf 927853678659469356) (lf 5973286981) (lf 5973286981)) (node (lf 16711983273) (lf 9150666042126304673878) (lf 16711983273) (lf 16711983273)) (node (lf 3424565) (lf 14899380244) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3441009) (lf 120957285400612) (lf 1335435)) (node (lf 3959775267) (lf 12482723868) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412365) (lf 1008905279020384308) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 15235055652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174300680324) (lf 245765) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286613) (lf 95663149137950) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 16912449590) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 7674566187574735667212) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966248267908) (lf 123154362794038) (lf 98966248267908) (lf 98966248267908)) (node (lf 17047175342) (lf 1035951066443415582) (lf 17047175342) (lf 17047175342)) (node (lf 123710025179345) (lf 131955086458956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 14899331086) (lf 3162383) (lf 3162383))) (node (node (lf 1288046537603203086) (lf 1135033558861054054) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 13758980291) (lf 1135024762163740716) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 136354877866086) (lf 811051) (lf 811051)) (node (lf 3473723) (lf 999895884366217238) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3539321) (lf 11140562982) (lf 319495)) (node (lf 90673421238057828838834188) (lf 1135020364117164060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085573321) (lf 9298086853637220974644) (lf 123709085573321) (lf 123709085573321)) (node (lf 111830139851395718072385586) (lf 16845832248) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 131950321729580) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 102258474139678) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 8412643141396086767674) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 120955674787852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214797333) (lf 1116994971095728186) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 1080959575597105196) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 125358150811726) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 84672327663636) (lf 3391773) (lf 3391773))) (node (node (lf 11476967587) (lf 117653515780124) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 810743594062610478) (lf 121509793849541) (lf 121509793849541)) (node (lf 1663147) (lf 124809334849548) (lf 1663147) (lf 1663147)) (node (lf 3490125) (lf 7969714100451206758426) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 3539327) (lf 882806686598266936) (lf 1646727)) (node (lf 96218744414351) (lf 16107044892) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855446076609906933904) (lf 9371972909123995729972) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056518695862450) (lf 1859804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1026916381478387758) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 1135009369000722462) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930377) (lf 9150548933142830039098) (lf 136904298930377) (lf 136904298930377)) (node (lf 1139548161054703836) (lf 6124994650483552600078) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969822190145161576596) (lf 125353251864660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687948871) (lf 113254932594732) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 16912449620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309863) (lf 96766955749396) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 125351036813340) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 7896044228741662457902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 1130511268542185492) (lf 16980484325) (lf 16980484325)) (node (lf 3539287) (lf 10335256602) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 990906277968871456) (lf 286739)) (node (lf 12416524455) (lf 102258474139676) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 123156980039726) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911023) (lf 124805307662368) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 126452897726492) (lf 1802300) (lf 10403045515)) (node (lf 3691405331) (lf 112155286667294) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419557713788998) (lf 688182) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 990874390789013516) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1135006071070359604) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 14362001438) (lf 33539064438813) (lf 33539064438813)) (node (lf 123160269340878) (lf 8412643151291691417676) (lf 123160269340878) (lf 123160269340878)) (node (lf 3383707) (lf 7674638246268285353998) (lf 3383707) (lf 3383707))) (node (node (lf 33537050976269) (lf 17046741118) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564270279) (lf 1035940071326973996) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664420122792) (lf 9372081014206750490710) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3408183) (lf 6789122477532624715798) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3359091) (lf 107763145932836) (lf 1597603)) (node (lf 837765199679471754) (lf 1135009369000722460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 7896044232040197341236) (lf 62127843434513) (lf 62127843434513)) (node (lf 16174948529) (lf 138003608813606) (lf 16174948529) (lf 16174948529))) (node (node (lf 1171471) (lf 95666437472300) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1026916379263352862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1117018059967332406) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 87970325725196) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 131950455947318) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416589985) (lf 1117019159478976542) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 8855446073854818779212) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 675621311992741908) (lf 3178773) (lf 3178773))) (node (node (lf 53328528793629) (lf 1135039056419192944) (lf 53328528793629) (lf 53328528793629)) (node (lf 927853687049044106) (lf 16107044908) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941731) (lf 138554572243056) (lf 1941731) (lf 1941731)) (node (lf 3350935) (lf 120956345876502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3391869) (lf 14899527718) (lf 1368199)) (node (lf 11142328842871013457934) (lf 131948912214044) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 132505178595473) (lf 117659824472116) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 1859644) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 810743599364210734) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695318) (lf 123151745204254) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426865689) (lf 9371873833230728282170) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 990900779068473356) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 13691297868) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 927840484519739436) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 138552290541646) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7231844334202947633172) (lf 3490079) (lf 3490079))) (node (node (lf 12013887651) (lf 131948911771676) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 98967723868206) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 1022399588314824718) (lf 8389533805) (lf 8389533805)) (node (lf 3490127) (lf 738675005310926874) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646725) (lf 95666437472284) (lf 108863999754296) (lf 1646725)) (node (lf 8781442908838841073806) (lf 1026943867054456860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 927843783054671926) (lf 5839151171) (lf 5839151171)) (node (lf 8121131093) (lf 2056414) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027202705) (lf 1116988374160179246) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 1008918473160097822) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570648) (lf 125356808634426) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089087) (lf 999881590177972238) (lf 2089087) (lf 2089087))) (node (node (lf 32437673615371) (lf 138546787287045) (lf 32437673615371) (lf 32437673615371)) (node (lf 127008023044291) (lf 138546787041324) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 1135033558256894036) (lf 15503777959) (lf 15503777959)) (node (lf 3522861) (lf 972858889278554132) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 138546786959388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523139655) (lf 8855274920576303972398) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 16845537300) (lf 7584211047) (lf 7584211047)) (node (lf 3277145) (lf 118757591285786) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 14899478560) (lf 1204357)) (node (lf 1384613) (lf 442396) (lf 1384613) (lf 1384613)) (node (lf 131406606491791) (lf 136351119769646) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 15235022880) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 139646903238684) (lf 14765555780) (lf 13624369291)) (node (lf 12550824099) (lf 131948911886366) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1026938369496236086) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 693631312455745548) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 112159112134710) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570810925) (lf 15033171998) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 13690896460) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 120955809005582) (lf 3260681) (lf 3260681))) (node (node (lf 10478020865789331144716) (lf 1080989263820882020) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1646789) (lf 1135020364117164076) (lf 1646789) (lf 1646789)) (node (lf 1117024664285675688) (lf 138553498501216) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3178809) (lf 87970996813846) (lf 3178809) (lf 3178809)))) (node (node (node (lf 303109) (lf 3506547) (lf 14765293604) (lf 303109)) (node (lf 33538393350181) (lf 13690830876) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 8855274923874838855732) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 138003608895536) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 102263507337260) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 1144009971319816222) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1144052852273938486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583224) (lf 90169349013516) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 963853893275631750) (lf 139646903238710) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5570601027) (lf 1135043453861691422) (lf 5570601027) (lf 5570601027)) (node (lf 8302034753247350751392) (lf 9298194953222417596492) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293461) (lf 82473304375316) (lf 3293461) (lf 3293461))) (node (node (lf 10625756950164750401552) (lf 2953035804) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535388872717) (lf 1026943867054456876) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 139654889193596) (lf 1958115) (lf 1958115)) (node (lf 3260741) (lf 990900779739562006) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3506557) (lf 122057602334768) (lf 335897)) (node (lf 11879702699) (lf 14362001436) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 125356405981236) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 15235334214) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 837765197262700590) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136309) (lf 918836583665713182) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 1026922976333430842) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2072701) (lf 14765096972) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 1135019265209892940) (lf 12416393367) (lf 12416393367)) (node (lf 8412634141899923931268) (lf 1008905279020367916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1080981565829988436) (lf 15906676933) (lf 15906676933)) (node (lf 3244321) (lf 87970862596116) (lf 3244321) (lf 3244321))) (node (node (lf 88253503491431971867082756) (lf 3624239132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323533) (lf 11677384750) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 138003608616974) (lf 7315693645) (lf 7315693645)) (node (lf 3342673) (lf 999895884634652698) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384601) (lf 8925921308) (lf 14899675192) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1135032458745249820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 1135009369000722486) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 78074720927756) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 837768495663366196) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 13825064990) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 138550948364346) (lf 139103322218701) (lf 139103322218701)) (node (lf 210015244730478) (lf 84671925010446) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 12483518602) (lf 14362386518) (lf 12483518602) (lf 12483518602)) (node (lf 8486466154191170060422) (lf 963872580610506796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081639) (lf 1144050653250650196) (lf 16712081639) (lf 16712081639)) (node (lf 3457327) (lf 7969876226739257507860) (lf 3457327) (lf 3457327))) (node (node (lf 1035920284480454790) (lf 98959670804508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 918829987132964910) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 10067140630) (lf 8523735143) (lf 8523735143)) (node (lf 3408225) (lf 90170691190816) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 96768029491236) (lf 1204359)) (node (lf 1400875) (lf 136347495350300) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 8855473078959908634670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 124805576097828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000833945388945089052676) (lf 98964972404766) (lf 14899871824) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 810743593928343582) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653084887) (lf 15301640246) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 999883789067042828) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 8926167094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532079) (lf 16643981342) (lf 1532079) (lf 1532079)) (node (lf 193520556703776) (lf 8855401037858544992332) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 1144039658604183652) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302231115) (lf 138546787287084) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 136354743648356) (lf 892971) (lf 892971)) (node (lf 3309881) (lf 747680005542428694) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3375481) (lf 828753594928267302) (lf 1351813)) (node (lf 33538124849165) (lf 1117004865827602460) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901350691461164236816) (lf 112162266251316) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 124806918275128) (lf 974899) (lf 974899))) (node (node (lf 927820697673220230) (lf 8926167084) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098979476296319124) (lf 1008905279020367902) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 8855355991966666555450) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130777) (lf 96766418878476) (lf 16712130777) (lf 16712130777))) (node (node (lf 1677910037) (lf 1026922978548154426) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 95661135872044) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 1035941170838667342) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227927) (lf 7674539170375017906196) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 102258473943068) (lf 1335331) (lf 1335331)) (node (lf 12249124496039062568972) (lf 1135032458745249836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859787) (lf 1022401787203895308) (lf 1859787) (lf 1859787)) (node (lf 3260743) (lf 14765178902) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1106053) (lf 3408255) (lf 114361021104176) (lf 1106053)) (node (lf 11879702671) (lf 1144031961552699420) (lf 11879702671) (lf 11879702671)) (node (lf 8855446076609906966728) (lf 138550545711156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 14496325720) (lf 2056371) (lf 2056371))) (node (node (lf 10805715087) (lf 963865986829303854) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289750364184) (lf 1008908577555300382) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136904298930391) (lf 1144016568389894202) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065690684) (lf 7969660050658608447502) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563877013) (lf 1144027563506122759) (lf 14563877013) (lf 14563877013)) (node (lf 1630279) (lf 1135006070465789996) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 15301640276) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 6789149498030877360148) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 5637505052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 1135002771930923054) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 1022405086275698708) (lf 7315497005) (lf 7315497005)) (node (lf 3408215) (lf 882790193923850266) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 8926167068) (lf 120959567183932) (lf 1138699)) (node (lf 16174686383) (lf 1135039055815114780) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486623812) (lf 1080976068271767606) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 112434676557187076642734132) (lf 666609714691473420) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10134659219) (lf 963869285229969460) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 688158) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295948) (lf 9371954898024021098554) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678942) (lf 7969714093854136991758) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18143888236557) (lf 15301927012) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 1080966172666970156) (lf 4899528773) (lf 4899528773)) (node (lf 16712081637) (lf 131955757547606) (lf 16712081637) (lf 16712081637)) (node (lf 3260721) (lf 999913476418306068) (lf 3260721) (lf 3260721))) (node (node (lf 2751782949) (lf 963869282075574300) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945547) (lf 113261375242286) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735087) (lf 124804905009178) (lf 8523735087) (lf 8523735087)) (node (lf 3375461) (lf 96767761055776) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155659) (lf 3539301) (lf 10737909792) (lf 155659)) (node (lf 3825606697) (lf 1080962874132037660) (lf 3825606697) (lf 3825606697)) (node (lf 131406606508239) (lf 1135002771931168814) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194287) (lf 10335576090) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 229383) (lf 122060286918716) (lf 10403029131)) (node (lf 3691421747) (lf 98959536521246) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1026933971449659446) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 999880490532110348) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 1035926879268028468) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 136347495596062) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 9298276008120105762874) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 90169483231246) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 16912523388) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352521) (lf 963882476215304236) (lf 5973352521) (lf 5973352521)) (node (lf 16712081609) (lf 9372026971011221946454) (lf 16712081609) (lf 16712081609)) (node (lf 3473717) (lf 7969687076654419230742) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3457393) (lf 122056797028388) (lf 1597579)) (node (lf 12550791339) (lf 1008908577555300380) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434573) (lf 1135006070465806388) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177937) (lf 11006861348) (lf 16175177937) (lf 16175177937))) (node (node (lf 918813498284261508) (lf 1105950) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 963865983540641822) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 17046683702) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 7969714092754625363980) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 125353251864630) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 1080987063388209182) (lf 1515697) (lf 1515697)) (node (lf 123710025179297) (lf 136353133035596) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 5903633724897170210836) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1135033558995271782) (lf 1318945) (lf 1318945)) (node (lf 13758980235) (lf 15033172012) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 138553901154406) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 96767089967126) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3187075) (lf 107763280150566) (lf 581639)) (node (lf 1433647) (lf 117653516222492) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 12080283700) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 15235514428) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 136348368306220) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 112155286749214) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 8855364999165921312826) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 122055186415628) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 55531042021443) (lf 1135002771930857516) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 126457662455886) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 6125039689778361270292) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 245788) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 6862999539014284247086) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 138003474382860) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408207) (lf 990879889286758426) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187973) (lf 9060139013) (lf 972878680487854136) (lf 1187973)) (node (lf 11745452175) (lf 16643981340) (lf 11745452175) (lf 11745452175)) (node (lf 8855446076609772716176) (lf 9298194940028278063156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 2056412) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 1035923580733145134) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 1144016568389681182) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 9298122885732774887482) (lf 136904298930329) (lf 136904298930329)) (node (lf 139105000128748) (lf 675618013457858574) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1269787) (lf 126452897726548) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 5637586988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 17046683732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 828743699323617300) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 126450682658844) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 102266258800686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1022431474555158548) (lf 15906676941) (lf 15906676941)) (node (lf 3178841) (lf 990906277566218266) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 114359947362336) (lf 548883)) (node (lf 1384615) (lf 112155286749212) (lf 1384615) (lf 1384615)) (node (lf 122609439694991) (lf 125356003328046) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718415) (lf 1022431475360464928) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 136348368306204) (lf 1818684) (lf 11476787339)) (node (lf 12550840499) (lf 5637505054) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 123151745450038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523817079) (lf 999881590043754508) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1144013270325116980) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 1080981565829988382) (lf 68723570860077) (lf 68723570860077)) (node (lf 139653010940118) (lf 8486430127586663841868) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 96766553096206) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 17046683655) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1646791) (lf 1080976068271767596) (lf 1646791) (lf 1646791)) (node (lf 1080990369708572840) (lf 125359358771296) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3424567) (lf 7969714098252183502870) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 999913477492047908) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1144016568389681180) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 102266661453876) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 11140882470) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 43433863667727) (lf 98964972404780) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 1080959575597105182) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 1144040757645852726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371723990) (lf 6125057699778824273932) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 84023517546404981246148614) (lf 136348368306230) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12349472928) (lf 1135033558256893982) (lf 12349472928) (lf 12349472928)) (node (lf 123709890896033) (lf 8486529206778466173004) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157))) (node (node (lf 10625473221738958618640) (lf 1144046255673950320) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1679437) (lf 16643981356) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 139654083887216) (lf 2056429) (lf 2056429)) (node (lf 3547567) (lf 122055857504278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3416479) (lf 828759092486406192) (lf 1630343)) (node (lf 11142328842871013425166) (lf 136347495596060) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 123709085556937) (lf 9298122882434240004148) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 2056252) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 95666437537838) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 125351036895262) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 963872580610719802) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 108861046964236) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 13691314252) (lf 5973155865) (lf 5973155865)) (node (lf 97926090784102505085681668) (lf 98961684070444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426180) (lf 139651802185806) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522847) (lf 7674566191972782178324) (lf 3522847) (lf 3522847))) (node (node (lf 8338730055520019054755) (lf 136347495153692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 1022401787338113038) (lf 7584194637) (lf 7584194637)) (node (lf 3211601) (lf 90170288537626) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253521) (lf 95666571690012) (lf 114361557975096) (lf 1253521)) (node (lf 1450033) (lf 1080987063388209180) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 102260219002934) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 5903597691702104670220) (lf 8121131061) (lf 8121131061))) (node (node (lf 7674638256168252850316) (lf 1135002772669693998) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 1026932871938015262) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 126456320278586) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832141422) (lf 82472901722126) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102264984453258) (lf 138547391594580) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023109831) (lf 918836583665713196) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1117024657037197396) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 120956211658772) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952419553286) (lf 139646432804892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535523139599) (lf 9150422825756193669166) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523751535) (lf 1022401787874983958) (lf 8523751535) (lf 8523751535)) (node (lf 3342681) (lf 14765211674) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 747687702123823140) (lf 1335429)) (node (lf 12416589993) (lf 123151745204252) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125297862) (lf 138550143057966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662171728) (lf 10738425888) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1155085) (lf 139647037456412) (lf 14765572166) (lf 1155085)) (node (lf 12550824083) (lf 136347495268382) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1117010363385823286) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 7674539165976971395084) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 112159246352438) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810909) (lf 15301640222) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 1144026463994544204) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 122055320633358) (lf 3293449) (lf 3293449))) (node (node (lf 18144022454295) (lf 1117018060839911524) (lf 18144022454295) (lf 18144022454295)) (node (lf 14564335817) (lf 688172) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 139653010145376) (lf 909421) (lf 909421)) (node (lf 3211577) (lf 6125057705276382412822) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3539315) (lf 14899511332) (lf 565253)) (node (lf 26941055082509) (lf 1026932871938015260) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 9297996781644673400884) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 11811971120) (lf 958515) (lf 958515))) (node (node (lf 113811198713999) (lf 112155286667269) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025301) (lf 98959670804510) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 7600977394952135344186) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 6494001588452941152268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963853893275631750) (lf 918836587491065914) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5033746499) (lf 1144050653250650142) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764448) (lf 9372026965513663807564) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326229) (lf 6789095454835348815892) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 95660598870044) (lf 15100813465) (lf 15100813465)) (node (lf 59928820162573) (lf 1080987063388209196) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056431) (lf 8855464099248444571744) (lf 2056431) (lf 2056431)) (node (lf 3342661) (lf 108861718052886) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 3539325) (lf 11811651632) (lf 598041)) (node (lf 97318524510351) (lf 1026938369496236060) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 126455917625396) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 16845946950) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 918829990421299246) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136297) (lf 927843783054671902) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297584074776) (lf 1080966172667183162) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065756268) (lf 14899314700) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 14563877015) (lf 14563877015)) (node (lf 1026930679425286276) (lf 1026919677798285356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 1135024762163740756) (lf 15906676901) (lf 15906676901)) (node (lf 3277089) (lf 738671706776043540) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414891845003001860) (lf 102258474057756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 1008901980485500974) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693613) (lf 16845488142) (lf 7315693613) (lf 7315693613)) (node (lf 3375445) (lf 96767358402586) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646745) (lf 102263507337244) (lf 120959432949820) (lf 1646745)) (node (lf 11216124826914795094032) (lf 1144039658134208540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 927853678659469366) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 5682263784414951669772) (lf 7852564565) (lf 7852564565))) (node (node (lf 3422724115) (lf 918833288956182580) (lf 3422724115) (lf 3422724115)) (node (lf 11585104750433446281258) (lf 1008919572671741982) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 138553499295948) (lf 139650460008506) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141422) (lf 6125039686479826386958) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102264984453258) (lf 1008923970718318597) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489772093574) (lf 12482723884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175128745) (lf 123159664394326) (lf 16175128745) (lf 16175128745)) (node (lf 3506479) (lf 999906879348441108) (lf 3506479) (lf 3506479))) (node (node (lf 1035923583082487942) (lf 837768490630152220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551566) (lf 112161863598126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 15234940950) (lf 7449927759) (lf 7449927759)) (node (lf 3440993) (lf 91270202834976) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 828752495416639524) (lf 1335431)) (node (lf 3154485291) (lf 138546787041308) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125265038) (lf 9371981913024715604014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657386792661942320) (lf 882795695173042212) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81000834017446539126980612) (lf 9060139038) (lf 14765719640) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 95661135872030) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881943) (lf 15435874358) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 84671790792716) (lf 7986798647) (lf 7986798647))) (node (node (lf 83572884127876) (lf 117656670355510) (lf 83572884127876) (lf 83572884127876)) (node (lf 2089147) (lf 16912449566) (lf 2089147) (lf 2089147)) (node (lf 123710025212121) (lf 123158993305676) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260685) (lf 114358739402766) (lf 3260685) (lf 3260685))) (node (node (lf 1288047087694594070) (lf 1144039658738401380) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 5302214723) (lf 14362001452) (lf 5302214723) (lf 5302214723)) (node (lf 909411) (lf 138553766936676) (lf 909411) (lf 909411)) (node (lf 3359035) (lf 7969741119849947774998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3408249) (lf 101166210285606) (lf 1613957)) (node (lf 59927477723149) (lf 1144026463994478620) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573325) (lf 8412634130898297126964) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 138003608961080) (lf 811091) (lf 811091))) (node (node (lf 7600842263877932630150) (lf 1089580) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002839869819446395028) (lf 1080962874132037662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 9371864826031473524794) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114393) (lf 828739301277106188) (lf 16712114393) (lf 16712114393))) (node (node (lf 2214797335) (lf 1026922978682372154) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 837765192095219756) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 1135020364117213262) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 7969687075554907602964) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 112155286552604) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 1080990361923141676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 1022405085738827788) (lf 1859755) (lf 1859755)) (node (lf 3342663) (lf 14899396630) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 3441023) (lf 118759067680816) (lf 1187975)) (node (lf 16040468655) (lf 15033171996) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 139650057355316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 15235481688) (lf 1859795) (lf 1859795))) (node (node (lf 11879456911) (lf 11677319173) (lf 11879456911) (lf 11879456911)) (node (lf 94300641405253634983526424) (lf 1026922976333217822) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 117660227125306) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347516) (lf 990873291411587086) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416458905) (lf 117656670355540) (lf 12416458905) (lf 12416458905)) (node (lf 47834058006599) (lf 1144013269854748716) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 15435874388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 747678906030800916) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 117653515894812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 7527109347266800336942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 1022407285298987028) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 972862187813437466) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006739467) (lf 9060384796) (lf 13288128572) (lf 1006739467)) (node (lf 16174686377) (lf 1135043453861691420) (lf 16174686377) (lf 16174686377)) (node (lf 12544182333624451366932) (lf 1135019264605519926) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980582645) (lf 7231790286609372577804) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094675) (lf 12080021509) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 123151745450014) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16913244364) (lf 9298185936127558189114) (lf 16913244364) (lf 16913244364)) (node (lf 3162371) (lf 990879888481452046) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477275) (lf 15436144742) (lf 33537319477275) (lf 33537319477275)) (node (lf 5436416071) (lf 1116994970222805036) (lf 5436416071) (lf 5436416071)) (node (lf 16175112393) (lf 136353804124246) (lf 16175112393) (lf 16175112393)) (node (lf 3309873) (lf 114359142055956) (lf 3309873) (lf 3309873))) (node (node (lf 3288670247) (lf 12080021532) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300559) (lf 9298086850338686091310) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 936833391532834842) (lf 7449731119) (lf 7449731119)) (node (lf 3391845) (lf 101165807632416) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286731) (lf 3359079) (lf 107762877497376) (lf 286731)) (node (lf 11342766245) (lf 1116991671687872540) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945487) (lf 117659421818926) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 15234973722) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 1105948) (lf 14496235580) (lf 11476770955)) (node (lf 3959857203) (lf 3624239134) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 1135020364117164086) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 1080962875541815348) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 138546787287070) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579599) (lf 9372080998813587701818) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 747675607495917582) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 16912449543) (lf 33537319477269) (lf 33537319477269)) (node (lf 13490512069) (lf 13690830892) (lf 13490512069) (lf 13490512069)) (node (lf 16712081577) (lf 9298276023513268551766) (lf 16712081577) (lf 16712081577)) (node (lf 3506485) (lf 990876590483390486) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3482023) (lf 11006345252) (lf 1335443)) (node (lf 12550758563) (lf 1080966172666970140) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192783) (lf 7600896326860307644468) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177905) (lf 16845668388) (lf 16175177905) (lf 16175177905))) (node (node (lf 112159649513604) (lf 126452897726494) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538661720085) (lf 11677319198) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 1026943867054456886) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 990879888347234316) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 126452763508790) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515681) (lf 1135030259721961502) (lf 1515681) (lf 1515681)) (node (lf 123710025113761) (lf 138552156323916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 18144022470681) (lf 1144040758115811430) (lf 18144022470681) (lf 18144022470681)) (node (lf 13893198019) (lf 15301640236) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 139653412798566) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 828744798835245078) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3219847) (lf 114360350015526) (lf 1171591)) (node (lf 26941189316623) (lf 688156) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353743) (lf 1026919677798547508) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056437) (lf 16846127164) (lf 2056437) (lf 2056437))) (node (node (lf 2214731791) (lf 138547391594540) (lf 2214731791) (lf 2214731791)) (node (lf 65424767508519) (lf 117653515976734) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332377) (lf 9150512904345811009594) (lf 53332287332377) (lf 53332287332377)) (node (lf 1024123) (lf 9395732492) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 1144016568860000314) (lf 5972893717) (lf 5972893717)) (node (lf 46734412161093) (lf 98959670804524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 131955220676686) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 6789122476433113088020) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 123151745007644) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849485) (lf 7527082325669036064814) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 15234859020) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 999887088541499418) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253509) (lf 8925839388) (lf 120958627577912) (lf 1253509)) (node (lf 11745419407) (lf 16912449564) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 9372080995515052818484) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1818723) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 1080959577006932014) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 927853678659469342) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570696) (lf 9371909862027747311674) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139105000128732) (lf 7969669057857863204878) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 32437673631771) (lf 131950321729620) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217821735768226848774) (lf 442412) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 1080987063388209236) (lf 16040911047) (lf 16040911047)) (node (lf 3440941) (lf 101165002326036) (lf 3440941) (lf 3440941))) (node (node (lf 30239724199971) (lf 131948911886364) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854109071898083468) (lf 8264979110216524578862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 124809334915092) (lf 16980484301) (lf 16980484301)) (node (lf 3211609) (lf 114359544709146) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 118757993938976) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 5637586972) (lf 11879653541) (lf 11879653541)) (node (lf 131406606491847) (lf 126455514972206) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114718383) (lf 124809335013408) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 138547391594524) (lf 7674737355146901635140) (lf 13624270987)) (node (lf 12148170915) (lf 360478) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 138546787287094) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147495) (lf 82472767504396) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 102263507337270) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860061) (lf 1117010363385823262) (lf 68723570860061) (lf 68723570860061)) (node (lf 139653010940110) (lf 8855365009061525962828) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211529) (lf 999900281875922958) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799962132) (lf 17046757502) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14027399365) (lf 13825065004) (lf 14027399365) (lf 14027399365)) (node (lf 1117019166727536808) (lf 131956428636256) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3473719) (lf 990879889018322966) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106501) (lf 3424627) (lf 114360215797796) (lf 106501)) (node (lf 24741897609229) (lf 112155823800348) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 8264979113515059462196) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 11141079078) (lf 974965) (lf 974965))) (node (node (lf 81604190059559036492267526) (lf 8925921324) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 1116988373152940062) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1135039055815114806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 738667308729532428) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879251) (lf 138547391594550) (lf 118207768879251) (lf 118207768879251)) (node (lf 1597507) (lf 1135039055815114782) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 8855464088253328293964) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227925) (lf 990874391325884436) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 1135043454465704056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 16912449580) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 138555109113976) (lf 1941707) (lf 1941707)) (node (lf 3195205) (lf 10066821142) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3441021) (lf 101166881374256) (lf 335889)) (node (lf 11142328842320922066958) (lf 138546787287068) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178579145) (lf 9371909858729212428340) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 15235317828) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 95666571755566) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 138546787041310) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 12482936890) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 990910674673270796) (lf 2089211) (lf 2089211))) (node (node (lf 10268893333) (lf 1080976069681348684) (lf 10268893333) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 963869282075574316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426148) (lf 9298276019115222040654) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 138546786844700) (lf 1351717) (lf 1351717)) (node (lf 130306960662733) (lf 8412526041208705155118) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194605) (lf 1022405085873045518) (lf 7584194605) (lf 7584194605)) (node (lf 3244369) (lf 999890387076431898) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384593) (lf 98964972404764) (lf 118759604551736) (lf 1384593)) (node (lf 26941189365801) (lf 1135030259721961500) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 12482723894) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7674485122781442850828) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 1144009971790233646) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 1080976068271767582) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 131953878499386) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884832141422) (lf 990876589946519566) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403070090) (lf 138546787287047) (lf 10403070090) (lf 10403070090)) (node (lf 7896134315035445444742) (lf 927843783054671916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128805) (lf 1144046255204073556) (lf 16175128805) (lf 16175128805)) (node (lf 3408175) (lf 122055723286548) (lf 3408175) (lf 3408175))) (node (node (lf 783718705347707014) (lf 11677319196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 9297996778346138517550) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 1022405086409916438) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 14899429402) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 7969741127546529169444) (lf 1597573)) (node (lf 1450153) (lf 125351036895260) (lf 1450153) (lf 1450153)) (node (lf 8191291231262545068174) (lf 139649654702126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662171696) (lf 16845635616) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 42334217805837) (lf 8925839390) (lf 14899789894) (lf 42334217805837)) (node (lf 837768498751226002) (lf 138546786959390) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748119) (lf 1144031961552699446) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 7969687071156861091852) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840616371656237060) (lf 113258623778870) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570745373) (lf 15435874334) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 117661435084876) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326217) (lf 9529950222) (lf 3326217) (lf 3326217))) (node (node (lf 18144022454287) (lf 1135032459349426276) (lf 18144022454287) (lf 18144022454287)) (node (lf 1712329) (lf 131948912214060) (lf 1712329) (lf 1712329)) (node (lf 893027) (lf 126459138850916) (lf 893027) (lf 893027)) (node (lf 3227961) (lf 738672806287671318) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1155205) (lf 3195253) (lf 792724797909237798) (lf 1155205)) (node (lf 33538393350157) (lf 1035940071326973980) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553310987325458780586000) (lf 9371783757939645825076) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 11812167728) (lf 974947) (lf 974947))) (node (node (lf 113811198697611) (lf 112159112134700) (lf 113811198697611) (lf 113811198697611)) (node (lf 828761849185206420) (lf 837768490630152222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 112162668904506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 91268860657676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117657945956486) (lf 102263507550266) (lf 117657945956486) (lf 117657945956486)) (node (lf 13356277955) (lf 1144052852273938462) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 9372062994310682837068) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162391) (lf 693635710502256660) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 98959536406556) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386436) (lf 1135030259721961516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 9372063005305799114848) (lf 1958091) (lf 1958091)) (node (lf 3162439) (lf 114359276273686) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 3359103) (lf 107763951239216) (lf 598057)) (node (lf 11879702695) (lf 1080981565829988380) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 131953475846196) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 15235416144) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 95666437783598) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136281) (lf 102260219002910) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297449857048) (lf 1116994970223018042) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 6124985643284297842702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780629) (lf 963883579015348302) (lf 10805780629) (lf 10805780629)) (node (lf 1026932878448541828) (lf 1080962874132037676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 1144031961552699476) (lf 16443547813) (lf 16443547813)) (node (lf 3326241) (lf 7231862348601457147924) (lf 3326241) (lf 3326241))) (node (node (lf 125906229436579) (lf 112155286667292) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 1026916379263418414) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 675621314609987604) (lf 8389501005) (lf 8389501005)) (node (lf 3424597) (lf 828746997858500634) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646761) (lf 112159246352412) (lf 122058944577596) (lf 1646761)) (node (lf 11879702697) (lf 1135033558256893980) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 13690830902) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 6493920523659648335884) (lf 7852564533) (lf 7852564533))) (node (node (lf 5570207763) (lf 927840488210939956) (lf 5570207763) (lf 5570207763)) (node (lf 11585104750433446281242) (lf 1080977167783411742) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15034196172) (lf 8412724206189379584058) (lf 15034196172) (lf 15034196172)) (node (lf 17114783967) (lf 6493974567954688507918) (lf 17114783967) (lf 17114783967))) (node (node (lf 102264984453258) (lf 1144031961552699399) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489704943750) (lf 1008908577555300396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999689) (lf 125358687682646) (lf 16711999689) (lf 16711999689)) (node (lf 3522863) (lf 107762072190996) (lf 3522863) (lf 3522863))) (node (node (lf 1035923583015338118) (lf 918833285130780700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920480632667160590) (lf 8412634127599762243630) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927727) (lf 16845553686) (lf 7449927727) (lf 7449927727)) (node (lf 3490145) (lf 7674638256163890004000) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 101166076067876) (lf 1597575)) (node (lf 3959791659) (lf 139646432886812) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092016033906830) (lf 837768490630168628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194321) (lf 1130511269615927332) (lf 16175194321) (lf 16175194321))) (node (node (lf 81000834017453136196747268) (lf 102263641554974) (lf 14899937368) (lf 81000834017453136196747268)) (node (lf 29140480991253) (lf 837765192095219742) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 16107044918) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 720652910220017676) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 1089590) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2089135) (lf 17046683678) (lf 2089135) (lf 2089135)) (node (lf 123710025212113) (lf 125358016593996) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293453) (lf 118756785979406) (lf 3293453) (lf 3293453))) (node (node (lf 1288047087694594062) (lf 1117019160351539302) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 5302214667) (lf 1026938369496236076) (lf 5302214667) (lf 5302214667)) (node (lf 909387) (lf 139653278580836) (lf 909387) (lf 909387)) (node (lf 3391803) (lf 91269531746326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3424633) (lf 882796790993616934) (lf 122887)) (node (lf 90673421238059478307651620) (lf 13825064988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595533) (lf 113261777895476) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 12348842040) (lf 811059) (lf 811059))) (node (node (lf 927837190414786694) (lf 125353251864620) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098977826827436180) (lf 1135006070465789982) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 927843783457488954) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114361) (lf 101164465455116) (lf 16712114361) (lf 16712114361))) (node (node (lf 3825410071) (lf 1035930177802911802) (lf 3825410071) (lf 3825410071)) (node (lf 14161600707) (lf 918829986595848236) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 9298122896727891165262) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 990876590349172756) (lf 3293463) (lf 3293463))) (node (node (lf 3422855203) (lf 113254932398108) (lf 3422855203) (lf 3422855203)) (node (lf 121510062301387) (lf 1135039055815114796) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 124803965485068) (lf 2056395) (lf 2056395)) (node (lf 3440973) (lf 720660606801412122) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253511) (lf 3473791) (lf 14765391920) (lf 1253511)) (node (lf 131403519221903) (lf 15301640220) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855378520966094717072) (lf 9298167918430513791028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859763) (lf 16846094424) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 11678031918) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 1080966172666970142) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 8412679170193105797178) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436585663037500) (lf 999880490666328078) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563942553) (lf 1089620) (lf 14563942553) (lf 14563942553)) (node (lf 56630151028807) (lf 102258474139692) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 16107044948) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 91269397528596) (lf 3162407) (lf 3162407))) (node (node (lf 1026919682161262724) (lf 360476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 7600896323561772761134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517101) (lf 1022418280415428628) (lf 16980517101) (lf 16980517101)) (node (lf 3473751) (lf 120956614311962) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1812045835) (lf 117656804573212) (lf 122059749982268) (lf 1812045835)) (node (lf 16174686353) (lf 1144050653250650140) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623764) (lf 1144026463994478646) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712114405) (lf 7674512144379207122956) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013707411) (lf 12080685108) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 125351037141022) (lf 12550824091) (lf 12550824091)) (node (lf 138553499295948) (lf 9371972912422530613306) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260675) (lf 999887087736193038) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 16107217008) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286983) (lf 1135009369000722476) (lf 5973286983) (lf 5973286983)) (node (lf 16175112361) (lf 138552827412566) (lf 16175112361) (lf 16175112361)) (node (lf 3375413) (lf 118757188632596) (lf 3375413) (lf 3375413))) (node (node (lf 3825541159) (lf 1008905279020367900) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945543) (lf 9371873826633658515502) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194343) (lf 1022431474957811738) (lf 16175194343) (lf 16175194343)) (node (lf 3424613) (lf 882793492458733600) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548875) (lf 3408231) (lf 108862389141536) (lf 548875)) (node (lf 11879653543) (lf 1144013269854748700) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 9371909855430677545006) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 16845586458) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 125353386082332) (lf 14899970108) (lf 13624254603)) (node (lf 3959873587) (lf 102258474057758) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1144027563506122806) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982748852) (lf 7969669056758351577100) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013756563) (lf 1116991672560844852) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 139646433132574) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621446862) (lf 113263388508236) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477261) (lf 17046683653) (lf 33537319477261) (lf 33537319477261)) (node (lf 14027399367) (lf 1008918473160097836) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664420122824) (lf 9372062999808240975958) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522869) (lf 84672461881366) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3539313) (lf 7969876235535350530084) (lf 1597587)) (node (lf 12550758539) (lf 1116994970222805020) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 837768492375031860) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057660081) (lf 1022425978204897318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112159850864772) (lf 138547525812254) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568025198314593337380) (lf 1008901980485435422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1135030259721961526) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 999887087601975308) (lf 17114783959) (lf 17114783959))) (node (node (lf 84022336846697872777953286) (lf 131950321729590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450145) (lf 1135032458745249822) (lf 1450145) (lf 1450145)) (node (lf 123709890961617) (lf 139651667968076) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260687) (lf 6789077440436839301140) (lf 3260687) (lf 3260687))) (node (node (lf 18144022470673) (lf 1144040757645852679) (lf 18144022470673) (lf 18144022470673)) (node (lf 13893197963) (lf 15435874348) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 136355548954736) (lf 1958125) (lf 1958125)) (node (lf 3244349) (lf 101165136543766) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1237127) (lf 3375485) (lf 118758396592166) (lf 1237127)) (node (lf 11142328842871013457958) (lf 123151745450012) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 123709085573265) (lf 1080962874132299828) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007267) (lf 811068) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 139646903238700) (lf 3288473615) (lf 3288473615)) (node (lf 11437512781245968695334) (lf 442398) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426865737) (lf 9298086856935755857978) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 107761535320076) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 112159112200268) (lf 3825475609) (lf 3825475609)) (node (lf 55531042054213) (lf 837768490630152236) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 136353267253326) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 720657308266528788) (lf 3408159) (lf 3408159))) (node (node (lf 12013854883) (lf 126450682544156) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301381) (lf 810743596075876398) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 16845471756) (lf 7584194661) (lf 7584194661)) (node (lf 3457359) (lf 87971265249306) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384581) (lf 9060057116) (lf 12348522552) (lf 1384581)) (node (lf 16040452239) (lf 17046683676) (lf 16040452239) (lf 16040452239)) (node (lf 5839167571) (lf 918836583665713206) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 1859806) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 1116988374025961518) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280873) (lf 13690830878) (lf 136901614280873) (lf 136901614280873)) (node (lf 1008925627905540248) (lf 123157785346106) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139105000063196) (lf 990874390923231246) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 32437673615379) (lf 136348368306260) (lf 32437673615379) (lf 32437673615379)) (node (lf 118211393167559) (lf 123151745204268) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 1080989262411497556) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 882786895388966932) (lf 3457325) (lf 3457325))) (node (node (lf 56628540203047) (lf 136347495268380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 8412553062806469427246) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 15234924564) (lf 1957999) (lf 1957999)) (node (lf 3227993) (lf 999917874867535898) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 14765260832) (lf 1138821)) (node (lf 12416524453) (lf 117653515976732) (lf 12416524453) (lf 12416524453)) (node (lf 122609439662223) (lf 131953073193006) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040714415) (lf 10738229280) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 138547525812252) (lf 990900782826569796) (lf 11476885643)) (node (lf 12148170899) (lf 123151745122334) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 14362001462) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 6789095450437302304780) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 102263641554998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661785629) (lf 1144031961552699422) (lf 33538661785629) (lf 33538661785629)) (node (lf 139652943757518) (lf 9371873843126332932172) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227913) (lf 101164599672846) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962124) (lf 1035953267547095140) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14564270277) (lf 1080977167783411756) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664419893416) (lf 136354475212896) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3522871) (lf 999887088273063958) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3473779) (lf 118758262374436) (lf 172037)) (node (lf 33538124898317) (lf 963882476215304220) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395921) (lf 8412553066105004310580) (lf 53331750395921) (lf 53331750395921)) (node (lf 958563) (lf 16845684774) (lf 958563) (lf 958563))) (node (node (lf 81605370651179753903570950) (lf 9060139052) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 1135002771930857502) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1144046255204073526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583256) (lf 999889286625263628) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 83573018345606) (lf 138547525812278) (lf 83573018345606) (lf 83573018345606)) (node (lf 4765294659) (lf 1144046255204073502) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 8855473095452583051340) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 999881590580625428) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884619280) (lf 1144052852743716988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 42336231399437) (lf 17046683692) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 139654620758136) (lf 1941675) (lf 1941675)) (node (lf 3227973) (lf 107762206408726) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598033) (lf 3473789) (lf 120958090706992) (lf 598033)) (node (lf 97318524510375) (lf 139646433132572) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 123157382692916) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 16845930564) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 139646432886814) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 1008908577555513402) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056379) (lf 118756651761676) (lf 2056379) (lf 2056379))) (node (node (lf 10805780631) (lf 1117004866700378188) (lf 10805780631) (lf 10805780631)) (node (lf 918844288368394372) (lf 12080021548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 14362001492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 999887088138846228) (lf 3211553) (lf 3211553))) (node (node (lf 55528894341157) (lf 139646432690204) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 9297969756748374245422) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 1022425976594284558) (lf 8389501029) (lf 8389501029)) (node (lf 3260753) (lf 91269800181786) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646737) (lf 98965106622492) (lf 14765457464) (lf 1646737)) (node (lf 62125695688749) (lf 1035953265466703900) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369477) (lf 1026922976333217846) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 7969633027961332547596) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 98964972421172) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424494424216) (lf 1135019264605519902) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117015867454455960) (lf 136351925076026) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 210015244730486) (lf 999883789201260558) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12483518610) (lf 139646903238740) (lf 12483518610) (lf 12483518610)) (node (lf 8486430125394151096454) (lf 102260219002924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999717) (lf 1135043453861691476) (lf 16711999717) (lf 16711999717)) (node (lf 3440943) (lf 9932603412) (lf 3440943) (lf 3440943))) (node (node (lf 8486285992611741450374) (lf 1135002771930857500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 7600977388355065577518) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 138003608682518) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 738678303845810208) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 91270471270436) (lf 1138823)) (node (lf 1515689) (lf 131948911968284) (lf 1515689) (lf 1515689)) (node (lf 8781587041621250719886) (lf 9298167915131978907694) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 1022418281489170468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 80999653353768227677749252) (lf 95666571690014) (lf 14765654096) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 139646432804894) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 15033172022) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 990876589812301836) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 113258757996598) (lf 99516071190675) (lf 99516071190675)) (node (lf 11658617006051033448476) (lf 16107044894) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 193520556769312) (lf 8412679180088710447180) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195149) (lf 107761669537806) (lf 3195149) (lf 3195149))) (node (node (lf 18144022421519) (lf 1135032459483644004) (lf 18144022421519) (lf 18144022421519)) (node (lf 1777865) (lf 136347495596076) (lf 1777865) (lf 1777865)) (node (lf 893003) (lf 131956697071716) (lf 893003) (lf 893003)) (node (lf 3277113) (lf 90170020102166) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1220741) (lf 3252619) (lf 96768163708966) (lf 1220741)) (node (lf 59927477755949) (lf 1080976068271767580) (lf 59927477755949) (lf 59927477755949)) (node (lf 101553901350691461298454544) (lf 918833285667848244) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 16845766704) (lf 974931) (lf 974931))) (node (node (lf 783705509597364358) (lf 112155286667271) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1098979476296319140) (lf 12080021534) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 8412634134196832010298) (lf 1777753) (lf 1777753)) (node (lf 1693419988130136120) (lf 7231916387398939181068) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 117657878806662) (lf 12483338298) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624713411) (lf 810743593928343596) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 13825114190) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211543) (lf 7231817312605183361044) (lf 3211543) (lf 3211543))) (node (node (lf 123156108083344) (lf 3624124444) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249124497688531386380) (lf 1035953265466703916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958059) (lf 1022398488668962828) (lf 1958059) (lf 1958059)) (node (lf 3211591) (lf 118757322850326) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 108863462883376) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 1117010363385823260) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 136351522422836) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 16846028880) (lf 2056403) (lf 2056403))) (node (node (lf 9731956877) (lf 95666572001326) (lf 9731956877) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 12482723870) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 1135009369000935482) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065756220) (lf 666610814203101198) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416393365) (lf 13825531982) (lf 12416393365) (lf 12416393365)) (node (lf 1026932878649892996) (lf 1116991671687872556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 15033172052) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 90169885884436) (lf 3195173) (lf 3195173))) (node (node (lf 810740302977712260) (lf 113254932512796) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130305886822541) (lf 1080959575597170734) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 1022401787740766228) (lf 8389500973) (lf 8389500973)) (node (lf 3490133) (lf 101165404979226) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 13153894460) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 1144040757645852700) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610133) (lf 1026932871938015286) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 6789068428839538032652) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812127763) (lf 98964972666932) (lf 1812127763) (lf 1812127763)) (node (lf 11585104750433446215706) (lf 117653516222494) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16913268957) (lf 9298167921729048674362) (lf 16913268957) (lf 16913268957)) (node (lf 17114718431) (lf 7674566188674247294990) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143888236565) (lf 15301910628) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 1026922976333217836) (lf 1646665) (lf 1646665)) (node (lf 16711999657) (lf 126458199326806) (lf 16711999657) (lf 16711999657)) (node (lf 3211569) (lf 990906277163565076) (lf 3211569) (lf 3211569))) (node (node (lf 1384489) (lf 98961684070428) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 8855355985369596788782) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 1022405086678351898) (lf 8523735119) (lf 8523735119)) (node (lf 3514795) (lf 999895885037305888) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 882795691481989156) (lf 1204363)) (node (lf 3959808043) (lf 102260219002908) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 12080037940) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 11006664740) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017453136398098436) (lf 8926167070) (lf 1818844) (lf 81000834017453136398098436)) (node (lf 33538930286629) (lf 918829986595848222) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 16643981366) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114800375) (lf 7231844329804901122060) (lf 17114800375) (lf 17114800375))) (node (node (lf 98966046916740) (lf 1105974) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114292399) (lf 1026943867054456862) (lf 17114292399) (lf 17114292399)) (node (lf 123710025212065) (lf 126457528238156) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326221) (lf 14765113358) (lf 3326221) (lf 3326221))) (node (node (lf 1288047087694561294) (lf 1117019160485757030) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 13893214411) (lf 1080981565829988396) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 131956831289446) (lf 909355) (lf 909355)) (node (lf 3440955) (lf 792716001816215574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3449251) (lf 120957419618342) (lf 188423)) (node (lf 90673421238059478307651596) (lf 1080977167783411740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858316945) (lf 8486430114392524308532) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 15235219512) (lf 679987) (lf 679987))) (node (node (lf 927837190347636870) (lf 126452763508780) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1098979476296204436) (lf 1144013269854748702) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769431) (lf 113262180548666) (lf 66526963769431) (lf 66526963769431)) (node (lf 16711884985) (lf 882782497342455820) (lf 16711884985) (lf 16711884985))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 11677319212) (lf 14161633475) (lf 14161633475)) (node (lf 811075) (lf 123159127523406) (lf 811075) (lf 811075)) (node (lf 3375389) (lf 999883789603913748) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 5637390364) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1144052852273938476) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 1130511268005314572) (lf 2056363) (lf 2056363)) (node (lf 3457357) (lf 7674566195271317061658) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3506559) (lf 14899609648) (lf 1384583)) (node (lf 11745452199) (lf 15435874332) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 9298185932829023305780) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 1802339) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 11677319175) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 1116994970222805022) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 8855401027962940342330) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104664527069) (lf 81373390077966) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14564139161) (lf 1106004) (lf 14564139161) (lf 14564139161)) (node (lf 56630687899719) (lf 112155286749228) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 16643981396) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227943) (lf 792714902304587796) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682362613892) (lf 123151745122332) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707800064226900869260) (lf 837765193840148526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 124804502355988) (lf 16175177933) (lf 16175177933)) (node (lf 3490135) (lf 122056125939738) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1812062219) (lf 229381) (lf 13959299132) (lf 1812062219)) (node (lf 1080961229026295952) (lf 1144052852273938460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308434414017740820) (lf 13825065014) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 7969660049559096819724) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 126450682986526) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162959) (lf 9298239979323086733370) (lf 123710025162959) (lf 123710025162959)) (node (lf 3416479) (lf 87970459942926) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 16644087928) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416069) (lf 1144016568389681196) (lf 5436416069) (lf 5436416069)) (node (lf 16711983305) (lf 139652339056726) (lf 16711983305) (lf 16711983305)) (node (lf 3391797) (lf 14765162516) (lf 3391797) (lf 3391797))) (node (node (lf 3288670245) (lf 1026919677798285340) (lf 3288670245) (lf 3288670245)) (node (lf 131405666967751) (lf 11677630510) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114734831) (lf 972862188551864346) (lf 17114734831) (lf 17114734831)) (node (lf 3457381) (lf 120957016965152) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p31748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25562718076923f056c5a948d98b6616f4022804b082e236435f891f1ba22552415c84b105619026e8ce571ca60fb46e949558cae011c025864d0962255472e84871ca5247e0238df491b3011c48f8df511b20b0c72048d9809238ba466c5831ba2193432288cd0d8218a446c90dea25744ac39c48d99cba38dc32b864d0b7e16cc02380450092012c6fa8dd31c5e09a472984b1048a121c46c4e3b9c7604448d2c7e50e57211439551a3860e2dd28cdcb5b060e2dfa71dc38109a938c602b809717721c32714c7e7106e37be3a881b0919b23346e8c45708a6466a466c6bf0c5216148d285212346011c6f780451ba238a402485b30b7e01141348e3b119a38c2714c0491c5146968d2919aa3530d1c88c51a5887a46942d980450b7e012413480471c8238dc6fa8dd31c5e233616182451199469e0778128a34b1b3403b84df0a0d443e0a9812e8e2f06ac8878716a347138c8d0c45700ed467e42d878b907e1e2a8cec675105b20fc41686408eff212c3bf51978e9a1c864218720a25720dc3a84c5f86461b02617d1830f41122634c84892256157a3e5c7cb1773211438b4b7782ba2d4e072807693c30c2c18388aa927715e449d86cf1b36392c17289e116ee30ba4f0c30716a5265e0738076927746742c285831c9624ec4cb8303060e2ee249dc5b30d9e24ec49c919718be01da4cbc6590b6619145a982b9006e27844cb8077231a317e31580e706552786185830d13c12d4e5a98c5ea33b196432686cf0c8a15e472582ed0d8239040ac82b91bd20a8462f8c2f16a70c2c5a94b7786222dda8cdc4f31cc5141e2838e68a3331f4c23e5197927624e48c65195a16a1e22388c0570e221fa28c7d18f0e1d464e21c91918fce463e41b87cc8eb320dc3ac499b9332266c03b417181ba01da0b7c171003e05ba8c6c27d04f601da8c5c6c90fe945f634e917c8fb720fc3ed51898bda108c2d2879907e11f263fb87c8a30f1eac3d251858f1a460e412880aa24f1b24893518190aa1e6c376c6c70dda18e4179517fa19e211a3f8c84b0fe145f609282caa2f70d842af5179811205b2371c5dd0dc545de21e8416a2eb0e4403b51738ea645c6388805690271d443cac8370f291f0e0558f208f33204c42587c28ec71fb43cc47098e121d8a8b7c6030c55205640a85a4a2db17fc37c516b8d4e1be237fc6ff109145868b087da8de31b1c378516980de01cc0db47f58d2e1bba382c7050fe9445e02b911705bd459e0808136a2cb17ac86e479d89f2427a274c4b9091513962eb879c8967139403984e8895b12cc32884aca2c717e486e5161907e216a1d3c3a7074a00aa8afc6c70da64576381915b8d8e1a4c2f886ec8ac714f42b151598a86181c1b586a90ad51b7633786dca2af150c2a381ee90231c2440885a4a2ab1694123881310961db28a9c6db22a3169442388571021453e1d183a100554536013816c867f024419f81090055452e897885aa2931a5437547bf904a1efa8a3c4f10bca1b9a8a2c5cd0846450e1cc8095076d450638488550dd944fe30a913d9092212c40f513ba146207289cc5cd225a185489bc76b10ae207289ac5eb0dd51e7636c88470e122154375477584de1862381d11f10a90fbe29e879d0f421bfc381876d100e2054126856307de1692383c7070ee944ce2b091318ede44be41f8808a25b086c1378246a15342a42d2512b901620943ee46f38de644a688e8246a24f0a1c1795125849a168c1f95123843e0a1c17d512188ce1222375c6c70dd5447e42b88468ee320943b8511d8ee2209442e4131817e02f400f806b0261446e02481ed0c1243b288cc2dd00ae445e3cb871190361c4288ac33506dd0afe01c8205037e076a15ac2b50c960afa889c049040e09540f651118e56443e422874ea21b032c0d540fd81fe03f4330510b806e19fc0905109870e0ffc22e51078a4a18aa882c49109321982881c03702ae01da87bc569071643da880c1bf03b2075c34282b8a1ff06fc0ec50fd88120cec1b645898812162287dc39f0b8543de02490f6823303ec08c50f981f6055c08c50f783e200a41b850f5894a128433050f3870e0ff423050f180960e2c03b50ef86463fe2050c03501411d5e4228756a1db081402481bf03e143ae12a90e98092081c0f947b590861ed20d0c2fb03421d1e3ce884b0e8d439e38490e5908e1b6a871c0ab03391c060e7830f0e01438636585e10d021b8a86fc2eb05da01da86ec6c70d2e1bca86dc39500ed436686c86db108e1c243cd882905e6168432050d98b2a166432082f321af20b441f879ea19703e408f47bd8d8e432c8614701869219cc04a853b0a9e1ff438087650f7a42cc2d183b8a1ab01ac27350d38f8216943828816a1a3119c25c8488a19f215c3cd50cd8d8e0a1c34b82fb219742dc376445fa17a145222cc45900de117a859c5d9216542b629d86750ba642b2864c5e509e9431e14582bca18b1ce441b8724a1871b1c0b28309043a0bda860c30f039e04347a950bf85ca0ae285ed0a30fdd1b9636586e4a17704940cd50b98ce2175c18886d4a16f216485ac84b0f3942ce04a8240a1630a1417950af8d961b8a856c1cf0a9d42ae36385f904361bb42d288592153212c40950a78cca175436a50a5866a0e1433e8352a147215c42a50a1812a063a2c4c33b06e9161e2c380750b11) (ReplayFast.packedGroup 6 0x45b28b5c6cd22d5446e102911aa38703840505115809644528b3c04722cd451e3659146a38317dc8a445898096162287ec04b21f943fe10290fea1f300dc87c50f7841643da08cc037023146fe04180a083db01240f641ef809207ba0f8c04903e107d602481f486e3012c1b8437580960dd21b7c04b06dd0db6025836c86e7012c1b946f98d9a1be20f9c04903e5076601c81d8814b00d4052411f806e047a08dc037023502ee02280ba817f011405f456b8a8615aa865c037219504ce0238132826f011c09b4135808e04d205ec045017902de02280b68173011405c40a3806a028a053c035014d047601b811c825f011c0974121806e04820ebc03903ad077e01c81de83b700e40ed41dd807207721a8c03b06a10d3e01d834e86ab00ec1aa435380760d4a1abc03b06ad0c063678300a1731b1485c455b8a82156a373c6cb0dcd1b8636586e0a35b01148d651198d8a44624c7c039131d455e0249156a14b00ec85247998f3216928dec23504623ac28ddc31b02dd46e625f8f1c8df71bec00651b7816e022c04685c2a36b3f3c7f981951e0d46ce1b88545067a19828d8c5bb044e0894330904b88d611b40155035a00641fc2899084985f05140198c2e9f3f40d482582c31f3d46be1fc851d08b546b606e83fb22b946061fb833b86760dba8aec08d017145062fc80ab21ba447412651338ba6073c11e51198d8e36c2872c39908420fca86bcf6502ee3f5a809c6a3095e19243604f8d8d7a1aec0b04f5992aa14e27a1c46d1c39255627089549df705dc0c18e969d57054c0a886c09c3b137c2584dbf8c020e7c20c499989be12b24c7c05f0036076a4a2cfc31f1a066477d48cd802e00640b648bf8c0210f431548498c02112431546f3807200dc4c186f3063221244058f4290931bcc2b88319063a260c2bc8849117e24e4491898f1332087489387a50f56233245fc5d7117e08744a2912712392516336893d8d8a36fa45fc319063a1b1449e89450d2617c427248498af222fc45e88c70cda21226f0d0a30ff121268ae8579230222f2379c03700721bcc405c2e50569202629e85f50d363d623fec8bf115a22a4458853d0bea1a6c0f3821f10111fc63f888488de7260c3798f430d8a15e475585710ffa232448088f1120614ec10f828710160bca3fec9830de63d0c75585710d8a15e43fe88e11272263c7de88e38a7a202e0f3869b0bea1e84412880b0ac11ff64c186f31e863aac47185d7050619c436287fd119e08746f047fd93061bcc7a18eab11c6004c2eb867100b2019c0f686c51c3a073c2b880390ffa24f2471c6f311c53d660f385609e872784478831111613c962fc8e538d8a394a3cdc14322311c26384879a9d571bcc75548e38ce21b142bc88a91162238c45e4ed58c921254360485590ae21548ad4eab91de1b142bc8671121a248c46588e39f7a173c6df46f3a1ae1bca44ad131048d1bce02c8067002601940f68571007200d4362857900220c6c097901322661a5c47188950622232448185f90436079c76a8eab046a1bca76ac21b0bf208c43794895801e018c02c80b7006e00e445488ab112a22fc0f39017053e0a947ac8ed51e4a0c940cb8f4291c715e42b8831b20261b1447188e1120222f485c85f90d2e450442348e38af215c418d90130d2e46b447185f921c946b634b85f121cb1b148a0866d0b9e1b14872518f8cda46062e786d58d8a1b52899c31b20261b1449188ef119622b449285cf0cda17e40e786932282447a809c05900ce004c0f6803911da242c4cc8931118e269418881cf03ce404a88fc53b0ff215327cad01b1f2a0b0c80947838f061d9e4128766a1d340947b782a320cd439e01a803b089e0f9286bc037007219fc86350b18c02111420d46d78d8a1b5a7dec21f21613a7613582469d233d44754817d1f8d395e30084450c55394e36a911f23011f1e41287c69c9f38ec74e817d1f7938ee0bb81831d21387610f82851bc30bcc6dfd0e70f3530be23a8e3a9277124c3304755806e00e43aa48d98d92087c17948cd90c2456a3fec1e7202d1d963fe883f0ec920262b08c2f05e51ffe2db862a8fcf1dc43d047d1a1ae19023b5c4ff0a6d092e2fa869b03ce44cc12546db90ae1daa361c809107e1f120e5c1cb0db61b0a3aac2e505751b6e31488bb006a00e436d470f904a1ffa36dce371c4a08cc6e346c3839600d401d893b0b7a0f7c4c1895d129219b42e78037006a00e401d853b0d86196432283490a9636fc6f08e1d0ffa20fc42686db04720a9415e88aa8cab17c42af464d906e1c3c02b45078fa206b43d48754886f10dc26ad18f00ad072e28386450c9a160c2c285b3119a18ac49d88d9123e15c42a486590caa16fc30886ad1cae385406984d50d7e09f403b84df02a605646f4802f1c9e394c1bd82b904f2077c3f390e9039546ae3fe883f1099393e6f4802f01a60dc401483351c9e0dfc13c87e79bea00fc720814703de38bc16181fd2231135672b86450c9a247c70a80d30d5a1b0472e83830292144c21b87cd106e1f9c26a84d3090646ac1b88027066a393c23a8de902ae046a8d5c4830d9a16f42d98e53090e37d4734815100ee036c20b850e9ba3054403b450787ce233446c85b30c56160c366864d0c8a09f48c690df0d82137c2718506923f2ddc48f86c096a71f8c39ac8430e69)) (q (ReplayFast.packedGroup 6 0x8b45d452d7a4ee0c6c6d58a611b1a06a464e869725ae369c377885f0e0a145c2618d5ca5af19ec96ad0c9215d49de93b8da8a5a717e437552d18d060a2c85792cf8b5e0c02966c10d05514b2e690868318aa1c045d452c98cca1b5a963c315258949f6233927ca58b19bc8fa52a58ba24a92961c71b0e5d4b06086847e9ad745c46b54d818d161bba6b5c7e909a135466b58d51098636026b5c4bf097235aa95fc10102654af614182c8a577086c93552b98d164a7a95bc3970b214ad60e786750a994ace1838824a56317e437852af8cde1b5a956c68d10594aae34190aea553166417c52a7839e0a9a952c3490a9d4a8e0f3917c874f0e9c2e152a18f1e190293bcc9d063649dc6d5529f8da64a7638186eea4ef1a5c6ae866f0dde216437f9276a53746c4180529989b24a1294bc43b252b0e7c91cc60724714a4e2eb86d2a52302ac125528f8aae162a946c5f124e6216c86e528b850e0c3492b4c198bf23062944c6a124f54a1e6cf853b0ade365a942c6a324f5487e338921ea5071b5c18a8ba8a50317dc86e527f8d3e49ea93ec1250976122a93dc67f05ca1b0293cc28b060149de36992758bae2ea28a5d14b1011461634d81e71012461416352738a7a1a6c4164ed58bf63b52938c3130ce21b5a937c21d0616449a936c7d50d6549ae05585fb049149a63d3872d021d499e38a8846a2e745cc0d55265850e45f23efc7df0915498e092869d09d3119c27450bf8cfe42fa930c1530269497e0368071036d49760ad925b836e01b4177525980d6118a92bc16505e9495614582b8a4a7053c09752518e561c2a927c06b09dd49362f18352a497087417b44e5862a1392924c28b0cc1491e42c92458dfe1b4a921c5cf0cda1b4a920c08b017d48fe04280a0a47b056c03b523b8e86063a91cc36b082548de35286050df145868b0848aa46b1bfc85186d30b261baa919c4b70d5d48c638186d4a45f070c0eb522d821a0c4c23f86d50fae2142915c33506d948a60c9848aa44f1b548bf82f4a44b05948ee47df8fbe20628f8c4f123e1488e0ff91f6869b1eb41a65221841607b290fc3130da9487633791e0a4370d2c3d48056a433178434086e0a42f20fc20b52158f9e20e2909c7d50d5d484636986ff0fb1483e04480b6a41b1bfc41d520b880242528a9c39922a54826080920782a204ba902c4470a6d480e013836ea40306d486f51ff842e162a8fec6670d611dee3bd870ca3f7073c42551f9811202fa8fbc70d0ef609ca8bdc5d122f547d62eb86d4a3e71cd437e51898d4601c426f91890d8147c62f286e0a3df022405c51ed88760e7c209460d8c1a47ae34f86f8a3d31a648f4885c84eb09dc13a8076a3d3460c32a51e78c1a45aa850c1a92141479623c87d71001478e27a86e0a3c3175436951dd843e47728efc4bb2139477618686d522fe0bda8edc0dd017947662f290aea3af182c8b551d581ce06da8e9c49709d9474630585030df1454e362821f061a454a8e7cfed03263eea8e6c20d03bd472e10a858aa3930dbc8e3c027025d46de080812ea35f19a426186aea34f12b4255846d025d462633e858aa2f70d242a55139897e1aba896c21f05f5447e10681d6a20308542c750ef832e404286cc69f1f7b182c37c4f4381b602f276ac21b102910562da84149c770cd41b84e1d8df61bf242bc4bb0d5d212e33a911e87df17ec1f74845873246220d0c6c90341210e36290d8907f01148db44898a7a1222272c6c509c920f61379138906f00e4880424b8a7a092a41ac69922f520ce1de91ae906304b47a1482f8ca23b52414c1851c7520963648fbc904700fc8d346558a7a195240dc6a31c3920162f7912c8263011c09847f58d8e1fd23fdc32521dd0bde36482f68a9714ec2a5410f805e043a2afc53d0abd074e01881d283a300c40e8434d80660d321a5c0330695026e016809a813b00b404e4097805a025a04cc02d0131027e016809e825700fc0954129807e04a2093c03f024d044e0178112815b00f405640b1807a02c2057c03d015d07a602081e8822b00bc08a41eb808207aa088c02f02210d8e021836286cb010c1b246ef8d8e1bba2b0c53d0ac11d0642587408fef212c3fd471590ae1c523e7c8571009003640d800c8f63206c3d8471b90361c6a3bcc81b0ef11c9e40d87268f73206c3e747af90361ee23d5c8370f5d1d7e41b875e8e7320dc39c472d906e1cb23c7c7ab0f1d1e1e3d587868ed31eac3b4474b8f561d2a3a2c7ab0e891f7e3fb87de8faf1fdc3eb47c18fee1f023a4c7f70e911d0e3fb8742902b209440a47ed904a208a3eac83f10791e0641f87808f6720fc3ea47a98f521eca3f5c7a90fd51eee3d487ba8ef71fb43bd47618fda1d823adc7ed0eb519e642286788f5b21143d646fb90861bea3aec8430eb919e641a86788c8320cc32048199062190240bc82f0c811c5641486408b4b20642d24713902e169202bc71500ad1c3638980568e171c3402b46fd8e16015a006c6fd00191e963d287ab238b218437542f38d920bca17dc6c905f50bd636482f485f31b2417c46d38d8a1b4a36cc6c50db1429e36290a68a9b14ec2a6454f8a76153a380c5d90e010cee025833aa303012c8c0515d808a4572887c047221d1d5633f87549b7f10f46df48bf8bbe22fa873c5df21cd072e36581ca8dc71b2c371516d8d9a) (ReplayFast.packedGroup 6 0x475a12ec33906a9094e129825d0b854c7e2438128813b027498f81baa86303c4151810ea85f08cc04d40538722014aa16c51f036d0afe2aa82bea857054c24d8132a8530104a13c70d0ec60b5aa12c111234a133aa11c40b22b950860ac811aa1ab01bc86a541f881e47ba3bdc0d10ef5436e0d68e73a222044271cc385081e48aa70bc0e921b53776019838122e136f603f80ac905320a4739817b1cf136e66de818702f636e23fbc7f7100d376e6ed8e171c720a946ee409f8762033c04f541d8542050c087541b827203bc093541982be0e4c2775417a2e21cbc0884df981ae020405b4dbd9bf205e46de541580fa025a0edc5410a8e076a70cc15909dd377e0a680f90235376e70c8ddf053e376a70cc2a105463862a09c0dd010250461e780a29baf50440c2817b1bad50466ef81771bf1503ea07870aa64b193438587190e564c92a07c72b022936de6db8dbd0306377a6dbc1851b6d503600b805b0145382e32390ae8177020405d4db7830e36da436c38910d937f670581771bf9502e0bb80f1185d50260aa8120a80f0bd4a02c18d28071d0c3d1540182522d4c26753ff81f6047a9fec0c322e14fee3a68735024d4fe6867877ca7ef007c05153f5827604a29f9c01f02394fc672684751cb54fbe2029314a7db15042a2835290db150c2a2849706e121ae436886f00ed21a6434886b00ed4fae0ab8120a7a7216485a82f49b8337040c18de48ef719349e942718ef609c29f4c5410a864f9e03980710b154f961ca862927c703a423053e18bd64f7e34586eaa7af00fc9eb8eea8e231c4426753dd85464f6e08e8edea7b30cd41a953d780863c649eb80431e32010487b8f06a7af129c79053d58e9e1cac08753d38ea206ba9e8d36b026d4f3e07c814d02654f360df81d6979b19c43368bcca79748842b553c98422156a9e3cfc91d5a05f47a953c58cce152a828cec3204608cc82853c381c203a41ef50bd89861a2c85e8516a783036490753bf8c4e18842e1526da4da216a9dec58500ed48e61cf843d24714eee2ee92aaa46348c437548358a7a20d29dcc67b0dc54ede90686aea76b0dac9d784b50ad6443c105802503d94ece0a881348f9f1f3c42353b1909e1fb430953af86d61aa42554def8c9a37ba8e0d24723814eb6909885aa7574e042a653a9819a09c404b877797721dda9d3d3810d5d4e9614780fd05791dfe3bf883aa7471bac2cf82f2a7431e043ea882d055211c4359539f8d624e763ea8820a73717fc8b553998a0648da9cbc50321b14e5610881dea7270e441ab448b8c6618b431886630f161f6c164848b27230b3425b86c089130d84244538f843a0bca9c6c5e525554e2e32982b6a713172436c5387a6fe21729c2c28b218e0adc0ab811aa7071fdc40f53818fee20ea9bfc7ed0c294df62e486d2a6f719c418386d4a17b42f437553798b9219c43695377a276184a9bac66f0da51e3e40481e7101e1e3c1655373a21e040c082904aa6e3039c29681b6a0971aec35c8660825b009400f812d20954dbe07e935aa6db04cc9b5c105020619829b4c08101ae02829b3c47526cb03bc08953638b4e16d41ef43e587ca16b41ee536187b20f142e1450781a6141c21a429185220894180535f821e0b5c398c7630e614d761bc832f02224cec1a5535b82aa046a87dc353069e178c87d53598eba07a412180b6a6af15441e48350a6ab00940108172a6a7188c30e85c2a6a3060c0884e2981e205dc088405180aa01440268e29099d4d3e2ed858ca69b149c315534b8d0a156a20dc475065e0d2a20ac41508354d26289909c8e3f0d2c3d4871ea68f03a4231534581c611829a1c127268300240f4533f87160dca99ec5a70b6a0f8299dc7a90e654ce60ae84eca66f04048875335a5d2046c277867f01f94c362e4930ca6671a0c3705331877e0f442e1532f840200c401f813d22e14cb610b83970d7e1642995d183102d4ca62ab8352820f041c330532781de044238ec20503d9014e2ab8590809f014c027805503a21d6c398871d264b043c0018096a64703ec08d53218d7e0bba98fc75b0e394c76078817d02214c6e1fe84a706d94c6604180a2a62f043c96b8128816301ec05853158102035c05c46ed902a1e8442e86eca62718d431e93118dd64c3e85b82f283b708340ed530da27e1b4a985c20f03b145d601d9174886f0e0c28980d3086d4c262ab8356a60f119c6b053058fa22092981c6b326031c5441c52ff850e210a97ed1ab0a954bee07b81269feb031c0628ff4a5f301fc0574ef581a6032477a504ba09612ba916c67124594bde329865f095d4bd610f8248a5e7173c8ee4e3b870a38ea978c7d510b506ee0dd81d0a5df087c871874705ed4bb634b929ea5d71bc485e8518a283079c8a04e1d83ca3872974c15902414b9e0ae84e700de06da972c7030db14b8e1498300a5c3037c05352df829e04d296ec32520cd3c060e78f00a5b7036405e52d9821e4b5e3958736a597020c0b6527781ae029a116d27725ae298418d8dab045a35746bc84670d2a43846cb86c7193a1bbc2788d211aba0d242e886730a76217442d870f0f6620b42a7847f05020a0c0e6810b18aa4b2c15e422da4ee4b5c2788d211aba0c6c6d586c709fe35142fb8399045a217486e8c9c845b34848708d9706921744339853b0e1e1efc40a854f0772))) (q (q (ReplayFast.packedGroup 6 0x16427afcf5f2a8a39e2ab0c4230c25557e2f685c70692108c9c1d3c52706184aaaec6991059556e25d847caab31f9c93553a18cd24e8297ac81d0db64bd2aabc16514c95556aaa934aaaa7008caa9555587220d3aaa9c02702e9041e0838174aaa302542ec823eaa9f0384051554d8bb22052789cfab032e3c4aa94c15726450f5e0f3952887870f0c1eb85c2aa97020c1ef5549a87e028aaa3c7150ff1551607080a6aa87169c2da83daaa47548c1805541871e0d4aa53d4a7060154fe2f78614aa7b0754015552baa4a54ac1a7514d80464532a9dc027023d54e6a1f91c2aa6f29f452c95358d1e12ec359553382b204721b4c04b06d200aaa98c0e3237d485e2db85bb0b82485aa97c153026554b6083816ca7934f242c7552b87225492a94c68d0bd2158490a86b0aa4f173411f55258ab64f240eb4563a306158a968c68325a2548ea84930aaa433b147f0951f81060292985c28b2a3e03ec863930b0571547e145938503b201c4107811b057154760f382c7048e546e3b8878ca717190c9c55519a3f202fc0458300aa2f065478a5515a76604d40a682b8a3cf14048f355138b9e19b42a654f18056012ca78433d80520cf4a7855118daa45fc893550f861a0c2c4ec550daa120a4244ac1e7112a20229c3c5eb0b8e4e1c9f0550ba1721c0c95854a18bf202aca5086eaaa130084012816ca73f4e7c30a53818ba619d4a7e938125693ab604a830f1d59541ea7e92f127c15416188821b04de42e489987698ed2214a8d0c4552341540e14f86d4aa034dec8bf92b2a9ff0a141829256a71f0a14181938ea9fb0b44a7dc6910d614a6e367929aa48f172492350db8282436a8d2c145234902760fc809ca6bf050c9af4437829210da946c6c7251946c636791b0a367012c8d948458b9621123d2c6970f4952fe0359322a9370e1ca5f54378d16526a989c07f286d04b6032812c8f1f1a6c3c7459b8b364c4a93ec69d24f946260399188907b17bc41e4837840a20daa7cc287271d53c630294f0a9b30854a6c54cb8286532a4cbc047132d50c60a19430a85f0334a175439819250e298fc13f263d026e064809aa6a305049a8537182aa4dc220dc37d08354d9e09f9366a3fb1a348fe54f7880a476a9abc39526ad0ffe1c583fe8ab30e342ac543d8a4250f2029c21100a54c8610b9320a8770e44a1d547b841651eaa21c38f288506ee0fc81baa78b171c9e248358be620d298dc387263502c606180b0a9eb08340ec4ff581923fd277ac0d51de920c63518830904704e441146558d261952891c6c9224553ce0aa9322a7af00f49eb53d9870a4f6205dc0d7017548ae1c793eca3030e1491545ab870e46020e5c5ab0395446e0df911aa22b0e1488a50ff807243fa3d2c7a5224d53c635293caa48f491c86e54bd851e52f2a77d11d24d550960a29424a9db461c42986d6a9d71a7c8b654e98b26166498854e7815617ec375885d0ee21f1c12685a307e953961cb84eea9c708542c842b382ae04841599446a9c30e0c06a86fca9bf038c05354dd870e0ff41b954db807e04fc32654d98c4a09faa6bc0dd080a47baa6ac5ad0831534e3078416a6130e4498454d182961932a67d47d0235533607091bea97f4f941b594bea9970a8c08a54c997725252a63c0e3079e4c62a62c1951b79385e10a8e16811f024404785c2a98703a410a862904fd5306073846287ff15941ff836ea97f18a488054bd851a00aa2acc3c90ab20d4238ec1bf0e3952ee300839f2973177c2e154b7a7f20aa24cbc14f132d465614382cb232a0bca924c6cf249152d62ef839f1b7e52ce12994b181b620fa1dac399076952be33d91f0a95b487c1419266a957192432886c0905f12b4351882f095552a61c3836ea94f16bc37050bb8ce248c23a5c74b2175529614590be8e971d2c43090dc94470c2c511524da49a0f821eec3dd07c2178c9ec54a1a9420672a51c14f236d52863a4885ea93b1094a4e549f81be46faa4ec0ab1e35526e3329230a93302841f2532782724c9aa4bc4a702651fa68b887e909a50cde1a79467066e104a084d45b024d041e0848106a92b01ec0618098a92700cc1bf917088030e1c200836ca923103c98a51a582224694268548f8f76015aa46c51f02de522e18d850aa91345c43a981aca823038ca085487880a037405c54858e3202641d5834ea9070e5ca195481852e044aa19c15d286551fe2ae81f0a7ab4f540d8547d803e0282990c15f264151ee2b481f0a8f344ac0d7547782fa5182a3ac39106a551ce1c58370a8e3057c35f946f872e13aa9fdd3fb035551b606f80a2a8d7043c888d111035551a606f80a0a8cf0cd41c2834ea8cb0e3c2735463819e0ec404c546180fa0262a2fc37b06c5517610b8076a8b71d8c39e54598b5a1072a2bc3b126b9515603d80c3015d0b760d5881305b9514e1c4836ca8a31d3c0d8544f842243c2a26c2170655512e07d9420a893003c00b8076a88b511408d544781fa046a398c7310229511688580fca8870f541a75441842e1632714c1411c5150fe04280870b8550f61c981530936139aa1dc55706a14ca61c89328a79b08149e6543987da02baa1bc199048a02b297cc19925f1505e0179416a86b00bc0a28383282d026e03d83b101354afe0a992bea86700d406f807687f70fec20385c2a3af199436a43398a0a) (ReplayFast.packedGroup 6 0x1f542ce85e729fa0eda4ffca0306120c0c4ff46418c82421483b92e908e63dba4ffd57f13fd0ede4fb8b4b186e0c241db56498ada43b2b23cb1b024a35f2b22c4ff0a5d280e5018b55060a2792501c3030612280ab21c303061227dab20d16f13d958fe222916eac7b059455b5619889e5862b1dc6910cca29a29e9c5dd1cad0edea7c87a10f7e4f4c04a826b076e107c3155639ac6a53e2b1bc5a10faa53f2b1ad18710c2462a25ac36b096958ce90985a0ac5b0874b165631a16a53e44ee562782ca2a32aa8c669050e589a9e9c21d2aa22ec25fdc5f917f52f2e2f593d294d30a1ca7486d514d22f2ab17d629065558b62f587a4a47748ec3d1562b860a2f3ab14c06d00d60bbaaa8c7092aa158662ef916eac2b06047544bfb8bee2feaa70c6150c265384357556da2260caaa9ed60113b954de29e932b101154d613c8320aa4f216485a8bad17622992a91c53b069255b2a5bcb092a6a2ada94bc4ff252d4aee13792baa8bf19a43568a0705a254da9c0c825192d4af616892bca5ff19a429d945ea5e7176c342953c9b27087c184809504de0bcc3849526979753a49184a69908e167c8679126904b29a4412831b1b2520f60f3883c904b29a46c9831d17964bcc2f092ab104a296a979c66914d2364c18e8a5b19ce2c446048d9102ca47742eb8ba29b670c3497f4bcb94d2364c18e8db314b64324412cce7050e19a45e58c4f05a2043418294b71049432634192ab21921b926d9c66914d2364c18e8a5b19ce2c446048d911b1605949794d2982160ad25f2c6692c292f2e3348be5154e2f2c14382d1021a0c14a5b94fe94d7087c2e7893c94d358645348a6b0b5e17849c086830516548a535d6190d224aac377866914b6216c3c08a6b189e0b4408682a9061e2e8a535c283189d29a6b0c962919ce29a4955962a94d30a1c33485e10bca29ac5348bb10f42461c387886127c234a48bd8db2ac5719a4673828714b6313c1688305021a0aa43be90cf29fe2c42a9ac2d12a6958a63fa96190bba4aac334885b10b21f5485a94fd185a27f45d88b50ac333644b1483190d2219a460492d32c322162b14cce71b222c4427b8a5b02de0c340b28fdcac4f0b44b12c10d060a0aa2affc8090fee57fab11c601296956ee35495baac4309ac95d561f820604da49ec93d05e5570618595c0a74f19a41a493a6ac3b16d4134561b8606166aae2d27d0fb65712153c781054d556e334955aac331bfc9498ba2ac2f01ac13f53819b16313c9c08ba2a4cf14ec9339242ac2b0b441418313259956860ad81b6a91f0c44ad043d785a20f5aa2fd5472ad1166e16882870d161b242d0859b27412ecea47945e97630c24a7c4a6b976655fc5d84a6994d629a4abfd57f27c1584e10e87a4ac23119c6b9560f90b61baa2b1c5630fb9238e4719122ac1b0c34ac0560ba48a20eab04c3112461450610d9140ac0f0e5422d56058bd6491ab01c4672aba216ab00c21d0616572c9e2d17f05e54e9e9d393c4aa9b0e64aa655ff8cd245ea898d131049957f610581f2abf7079cabd55f98bd64522afbc279117d565e33484672b2d57d62a18586a8db020ca3655f383ba43027b4c4bb1ed157c62fb93d2abdf073c1878f52a2df09e48b755ed82ca430caf5d403032146663479198a62317e410f9310abd3023c0b553d382ca4f4c37551998cd2119c25d87152331579e13786148533171c34586690531579613793868533217442d957f0e1e1f542a682990d6155fe29d868b0d8e19a442e885b0e1e1f54abf882cabc755a4aee87f8abc3177437355dfa19e1fe2aeec5fb073220423c2c7850551576e2eb95d98bf250daaebc84d0f6611f2aeac5f70dd548ce91993ae9e4b0c2c10e85d71e49574e2eb929eaba3573442655cf861a1b5aae6c7d510ad572e18592c4a9db0c1ca7655c986162e8aae3c0d90171571642d87f4ab87537caa2862aab830874a88553dab1e54f2adfc039006e0af2adec36b0d52181c9e555bb86d64f2aadcc5f9246156de354929aab6b13d490c4de1a7c23784ab455b39efe426c23a90908c831b1c32055b1908e56be85193e08b431e7c2d046418b36190441691870b43216c9d1459b8b42166aa76d4ed104956b6842907708ea3dbaad5c38f09dd56a61c584acab4f12bc256846b06dd52d6a5a88beab4b04347b755a3a01e3dfc0c18ed0a7f34fe4a7f52ef82ca4bbaad0c0ab1e29567e05b8416ab3b10f4acdc39f07bd56661c68356a5b303bc09c92d8a3e747cc0944107811e041a1b4c3692795565e347930110ad56561c78356ab27434c1da55918d0217842ad558f807600e42ad553daa7a55528f2c66906924794ab4555b88ce556a956c53d255956363c38852ab030a1c3379580ab1719bc36284672ab956062339580ab13059453355878cfa5492ac2c3490769560e1c087e8a2a717542fd9152ab031a74421557f8d5e11bc9e2557d8092012c2b552ff8d224bfa9d0c69105064e82402c1e710091f2e3e5843483df06fc0f7557b8bd21a342b05579a32e06b296cd2d9024d55de34686b0aaeb17b430a555d8a7a5572ab9c06b27ed55c607e811e8f0b1f5c3c2556f88460ed2ab6c4790fae206242bc66910ad54d63349534aac317b4ab0556b8f821e12ab4c3492789559e04181729ffb3ff40c18f66aacb007c08d48578d1e215aab1c07300e2)) (q (ReplayFast.packedGroup 6 0x556495943a1889e0f841f283a128e927e6227862a93b7087caac9300908310f420948258bae5702359c303177d0f5e35989db08ce0f5c3348a512b9e0c3442390cf24ae2c221f7c07307dd1ace4208825098627e44ed846707ae31243598a5093f3210441284c30d5a0f5c25989db08ce1a444fc8d7c945f05947f449f988ce1a0c95590e10dc642142f289f90612294c52a93a7145d27e65cf8b9d274e2e0a420c9f913b6119c1eb8a5113b6119c31d83d70d92312416883052aa24e843c3879f1082495ca5b49f987ae276c2338a511afa1a0c8f88b9b1a2a0c2404a8b0902ca54824edc9f907ae19a4348828713b61654369884d0faa215c33489f907ae36cc52849db8cd21b24416884d2b9e4a4cacb89da93f30f5c35689f918c22edc4fc853d14760f5c72f8e031afa12ec72c851b246e318c3598a749c0727e451d8e5f07ae1ab470184bb1cb2146c18e923728de01c40af815303e638f46f882c31c55380e4fc853b07ae43846ba4bb793f20f5c3568bb718c3209425984c31cb12ede4fc853d14760f5c34882871cbe318425d8e590a3648dc5db8a75165605940928e03257e37c25dbc53d0a7643847238a6f06122eda630cd7d0a761b2434184f121c2391c3718c6106122e724fcc6690d220a1c364882b107627e48d7882493f30a1c364959713f13626106832a93f30f5c6be83d70d920a1c3348691105a362438a877d0f3e27e4aa88c4893f327e49c789da9b131a4414386c90d0647c487086e31a2a35e497f8d7498c358ec52a4a3b87ae0edc8988669076e1a449d7940318c24edc8f095cf14753186a018c611b1231841db94190a7614f46ce856d1b4936261eb83b714b2362435985dd249d4ebe9d7945f076e36c2a2fd40318c2177c1eb8669076e1a4435682870d924aac8a384b31cb220ac41d94fd28bd500e1eb83b7097635fa630d40318c2209426186ad07ae12cc72c5403a806506614386c92b2d500e1eb83b71afd4fe6143819305f5318663093af8cd20edc1eb8d7f14ce5744ae74c61876e31846d883d7076e1a446bf8dab1a4e299c25d93a70d663674999d65718b5493e9558c4c98c30edc6d883b707ae44c43348691050e1b2427885e524324ccc72f882b0e2a20ec3be945f2aa2313425d8c60a263119c6bf45e18bc2563a1dac349076942860b2925728064282384c70921651fce037924e8eff0e64ac943b588420ed22f3c5c714064e74aaf43ef80d611721ebc6690d220bc43bf83d70bfe590c41284c3063a0ce40b785e70d660fbc3f984f71636555c7f547f385e205bc2ee90c917922adc61e821f0bf602ac0b2965523b63bc22f3c28713da087c2f3953d14c9179e51e89c313da02ac2fd882509861a4435685dd219259544fd91db05a23c74a0c8f0e87af1dfc33482f122620f5c2f384f702de0c741f78b1b02ca3faa2f3d13107ae209426186b30efe1a44864833918aa1fcc61e43d7a2621dfc33482f10a020c748b592370672169c2f3816f07de0f5cb2643ef861a573c42390cf24ae4c0455243d78cd21a4436492ab27f20f5c0b28feb09e24ebc5e48c53187a30e410f912303ce172c1f743d7954a2c541eb8ab6a7f3315458b93afa7f25542898ca610efe44c44128691067228f43f9c4250fe544c6280831d067245ac91b89ed147a270c2f3913114bd1dfe1db8a670efe0edc33493af29fb0edc33485dd29f91dfe1db8a670cd21dfc9d7cdb1061a573c42390cf163a495e14392568eff4ebc1db8a67104a130c35990c918b51ace334869105a255443bf86b2aabf17b42128612a75f0edc6d586910d5a0a1c36491471a4e59642f08d9d25fe4e9caaf8465096e352c27f93af0b0d59661db866914ce53f69558c5b2aa21e1c42094fcacaf178495556558c5609ac8d782490db620e23f9c4c30a2a1fccb29c7d5235d1e661cc8798aca31f243b9564fa41a46baafdd2430f9e202290ac6912bf648548d7564d9b522c6c6d18d49182644c605595fb043e079c898564b8e0e0932980c28711b13186630853b2602280ab21c50127354c5e0779316ac7b0e1cad3563b945e4bfc52944b58d5212d21a8c33506a158de6a981251609549e25f8d52876f462c32083b72a4d58d63008416ac3717ac309557f819645caaa6c5f72a9953a618689dca803173c94f5235907648d441c43a78c020e9a6b4c13f28011906b1d830d0c8227724ffcd691012300a320c30b2c750f8e2da83e28b431a0c37242a78cce0a1c16881cf271e0c0c153879e8b3719aca7e43b78b360edc3488287148a35742ee86e32556198c62183052c6d0ede32089dd0c820edc8649381098616845a74641876e43248709381098627fc2ee95e109ea1904b0d89fa8c8319a434882870b420c249888641078e45bc5e443b7876e166e2cd8b9327c2216485a8bb11489166e87082872afe2e94143957f27c2216485a8bb114b90ede1db8ba9043a166ca748fe114c258ce0b28b16a9d30c24530459b850e058cb1a82fa876f58cc2cd8b93228e0eda2cdd63d2c8653a42cd56438bba4aac5a7563dac36177495596432c7a27eab21c5dd25563f8418489faac670bc40b754e9860a277261bc1a9085a1462501c6670d5d1686348828705a219ac18286b30faa16824ffc4c30cd21a4414389ff2c650ede37186630bba4aac3488287043a590c2d094e90f4a) (q (ReplayFast.packedGroup 6 0x321e322866318c619fc42687d50d5e1234694885703c632bc2f68c87192a4a5c6554caf83c632ba631c64503c6318c2f48daa98c7198c36286410cfe21343ea884f0e1e173c346854b0d5e11bc93384c923fa0d1c3f691830c8a078c2b082c118c6184c6d54c638cfe1a3442791830ac221343ea86630c821c3c8fe8bfb2a26078c14b8c6301aa4c346574645aab21914694c1e30c82490c427870f1cb2349a35bc16505f119160f186410d06198c6d885cf229e078c3418db11a5217042db85df0cfe190433183410d6e113c322862aa29f4bf49214d2983c62c74aac81e30c9634a41808a6719e60c340b28fe09a531904aac85cf0cc61a0c33f81e31a52113c2ef9243109e213438787d52a26152c0e683411312453c07d82b5059a58da8a7c8cd2a1205b48a7954aac6f078c33f86632c6e1ac2694cdb10d6f12349c085cf26ea213c426870f0f661f54a8991af0d6e073431b82cd1a5211f2042c0852385333e6678e58ac6f1a446514645a7861912ae7c1e31b551a160f18ca28c8b191c32286849a0332bc1eb8d00ab3b40340c38eceab2f33941eb8c94aab31a0c0f18db09d3f3a7c0c28e7aa9cf0f5c651540187ae31d2919c4c3207e21343d995cf10a21c143ea884f0e1e173c8d7854b2a261adc31b8691068e080423e959700024d7a7fecffd1d7d42ae18c8c129a7734ec3204e1d97f60b5a667d1ab2439322e66783b71915354e300841297f70804a8946edaab21fe228cc51919e11a162e1923f07bd14661db8ca0891b130c9c041e3a8021bb434181e319e2567418c8d5283c75004376868319e219fc0f18519270250043458683063238743428bfb0dd6304c246885c9c3b0c64a0086831826146432086830cfe5004692868b0bf21bac601c85d0e1e3962246c5190cfe078c9c091830ee250043418685175a086c6018809163635246d1926b0bfa1232601d4011805354ea00868318262174a0086410d0617e43f68da90b8e18541378bac9a77213492149ff89fe48ca376c9ff0cfe1a2c32086ed0cfe0edc601c68319412e660a381b110260b5a4ffc67f0d0650041db8a1b12db0c245b4496b876e286a4b4c3150616287a376d29d231d1466a0084cd8d063582246c26b13f1078eb3583190cfe1bb4b3294010d161a0c60181e302c6123426694a0891b190c341867f0d165994a008c032562216c3ed885d230632344ff8d3b091a54240f1448d8c0e32349e595bb06b212320f1c67f0dda59acb3294010d06300c958885d2306190464689ff0d1614ec325864306020a445cc85b7044e174c85581e3099b06a4526448d9aa658dc1cdc4bf0919078e9e58359191a300c958885f0e0a25a44b5896d0d16145c28c84cb097e13346a995bd06d234ec076842729ce0e6c1ce81e31c39500633f868b0c82198ca00566d863227b2978c68b27c24bc45015653aca6216ab35c67f0d1659ac3fa885b0faa46bc33f966b0fea216437f83b70c821a0c9218cd6acd71904ace88590dfe490cb32868319195996ace885b0cfe596e3ea868b235d56766c0867e8ddb19fc34586ef0c821a0c42c86ff0dda40fc58d46eda4862c1233fd65b0c825674376867f2486211c851918b193d1bb637683192cb656743209243108e428c33f9664a09f1a5452b46f18e061bc281fc5cf26e929a61858a688d0b586422785df0d0a191c3228601297622fc13e921727b254e472f4f11a09e3c44122903eacd313ec2975667812a2eaab32cc9f22c63042b31c56b0b191dfe1a4877e8ddb19fc67745638d8e17dc1cc86ec891f158c24747d18d8e0a1c3e89126a44f0c340b292310c72489a6c2c4b91b09598634b8c9eacbf17ac378565d88ce12e43ef559d8cfe2c64b2e867f19de0c6cace565dacba567433f831d1821597633f965b0c82173c331922514c5596e33f86831b591f7e3648287024a1a743ef41a1824a0682b2cce5923561b52b2ac0f128d70504a35559d8cfe36ba320c6850c8219fc6cc55938d2e29a2320c6851ab219043428c0b2b26211c851959d2c9b1a2c96952338cc6192491955938d0a564c5d292c714b958eeae28c9c8c831904ace560b871608442c855f58b924dd29dac6072769574631285c2ab9f00bc0198480ab3b56743428d9cab3b1a1418d8ce907ae3262acbc5170a2a051c0699426a41b483490e4641ab261a1418c8ce90c8232623e7c5c92af61f3c36955938d061a146cd4bfd8bda17bc5fe556b9442557e1eb8a10a4070e2c9015559a1461bbaaa8c29927c154f6216845eaa43182c20954fd87120dc2a5bc2351da105d60448174a8bb0e54a2e54ad9e42065c7dd545f804a447a3f8c4250b9214543f886d2a8530a0c33b882aa8331bfc36c436786ce1052a01c669276f1724b058856a6871f1c1fa475f8e721d7c9a153af80f602b29d3c135025e1a8c9b546e18cf61b829d0d05b1ec211d482a5313a00a403423a8f50a5ff055408c52bf8e5e044a95ac49d08294ace052951f044e0c02952c01f00d60472927d56b055127e62ef89f8a3c31504afa517b818e4c4a096c05d025945ae33992a49cbf177cace4e598ce645ea71ec5d32569380e8788077008a10526d9c6712959318e018942898c301b42c84bb78282505a5cfc5d107692e76182830916b52e0e5738b130e022a32529c50122d51f8638387e09477190c8b643e1843e) (ReplayFast.packedGroup 6 0x25475b4f359cf23d1c0bc8f34ad2724e42f08942ad23248c2f0892ca35f1a348d7568f8b9e175c45e568d925a242416889acaa97175caa5568b843a44ca906d20d10ad5a261a490acad0f1c0446345e18d0217823e5d49507da1f2a1a8c38506a14ff6016803d27f94fce036807127e60282b42c0c929255a0e97481bd288d4fee0c9813b27f544ae89581aa948f4a5c52356818966426ab3fc15d0a5206dab3ece0b09ed59ee345866f246a1ac2b3cc155036d59de0aa942caceb096405b560b872a582ab39c32f06c54d465dc872b26a20262b38c0d1036151861bd9170a8a304543959450a387036c8e14e0182f251826f2ce0102ee3792abcce0102f6390a713c0430082389aa62c1952af25312b37c3ab06a9440e10b9102acd7147c73356658a5a57aab2cc31d0a194e0e2e39382a62f04e498b486f9bb621bab27c5252b1958de38d8096ac1715042a1960aa9a30df4a68560b8c52472ab04cc2518820c2c5a455fb8c22162a726ce4d0a821514a3a519b8b6215042d485430b0e466c3154257808e040412b55eb81ce573e0ae81b6ab2f037c0db558d82aa4752a65c0730235455e327865b008e012c258475781c60f3c053464181b206da1a3c4cf091a134a12bc5470a8a00d432041d3840e095c8ab400980fa033404b40018ea21e543a787570e56050c01782010546532c08782df05ae000400480f501e61a44334864d03a2074c38a85d30ff20d1a8e1c259241d020604091c2977717ac2f88bbaa33f467c1654dcd85a22dea6e4cdcd032606546e4513d8c2a44f44d353a38c9e191c3608159247537b632785410a86191c9d14dcd9bda06646e65589ab122c72aa5c21d127953863a681aa9a0b197461ac5410a8e191ca7a82b68d6730d468286b318c9382e2d48e0aa81719b42e784cca7e3552c4f54d358ce64fc2689cde72816381248fc2170c9e15042a1864723fe247ca704c7d98fa344c69a83d719755566aa58bbf13d60c345bf554baa96341418a8a2aaa970c2c1848a7eaa4738f4aef938eaa370384a24d4490141544e1c18438a33708546034c35a3360c441858c34a9c316c42d4862aa7e3173cb2c4deba7e2379a6e5cdeb1b96065c6fb54d586f6505aa2cc64f0c8e1b02a27c031040237ba9efc5410a864ef6037806d0b154d460019350a7471b041cb91caa61f0e5c2c5502185420a8c81052fd87261182971c0cb0282060c0d552a9872646842774171872605c294bd3811b1d49c6807909b0a26425a933c5a729a92236446830f1211492e188831510d50cde1c88336a477160c9de5233a01e060c0bc8f7f26463faa909c5a728b1425684c909507da3c828bbc601009601141cf9176a3fb17dc9ef51958c0a1a94abe515187120e4c209514f862649c4ac682aaa27300e4a275109804e0db2104c20903d943961a48ebea0e720246754ee38476025a1fbc387221211741fb85c29ca704347c04e1d8612025491d8e1c8e8f19cca91424da2fa546c12641a1850e06820cdc74703353876184924a9b6b41cc7b5847521011f9e2fa87e69b0f0c2c10e8d3b8bf227fa694d2a9243d333e2eb96089993175c18a86d4995f02ac7714c87862648c217cc285021a57ac17c4c63850a19c449e4843824a465231ec53b0b9e45448c7463b8c7618bc31a863d1085306e8c388530db10bde10f82f6980f150c2a0858c9027204c0d849ff9ca627fc319930e93ff1bac3168e52934f172436a49758d2e4e8a389c53b0ba20e6438947e7a602079c3f3824692b306f438e81ed04120ada420c21103b120467d681971e291e66a8481dc8cff19dc08682aa8c8b047c9ff92e28c83020c015439d891a36d425c8d86851306f415b82b3057907560ea90ff2c1615aa0dec67f073a0a2425d868f0cc6484c69d81bc89ab0c6c67842898cfe19041ce8645270206f481f84d505111d6e18d8cec89ab1a44b27428989aa0a2463644d58cc60a5c33f839d0c8a4e040de864109aa173c1788685244a48ca341c39f108106f633f839d037a1a0c3ad46458f3213541ce81bd0cfe1a0cb218501063648dc408864519420f5c675883d16f920461ce867f10220f5c32084d5037a0c6c2e786630d0a489450848118c8213543cc81bd0a020c6c91b8ceb2bf631b23ccc289073a1e6433f47cd9e1e3e9c0cb8ffa8f33336c1eb8c8e8eb70c6c67883d719411bee1eb8c9c8d0b2b5c1eb8ac68c8b32b41eb8cfe89ab0e740de867f063a2f441eb831b17c50d1e1a3854a899b0c3449e439d837a0c741ce8bfe899345fc8c7439d8512333410f8641099a173c3318c892a1e54421a1c53b0ba21e648724289863606f20f1c68f227106f60f181bd1ac508ae2fe93ca837b078c3418db10c82490c33f81bd0d221a120decc631a5219042e78663109e1c3c2a58343068e544c018867f109a1f5442b87ed108e333c36281e30a760a5c35786b1235e1234264846f17f6499c0de864513fe4c3430980d5051208ac21a839d0f9a25d432642898b9e184c5fd80010512524c3cb8e1c873b10d426a87cd252e269c326422b8d5e1324362898b0c26035401894e10e1a1bec3ad839d03a208ac40844d5886a256426a49ff8c8a318c42687d513fe321a322c6452b9d27fe33f83d70cc61abc246885703c617bc6578c1b13fe565c18c8c06983733ac18c8c1a995f17b45fe83191991))))) (q (q (q (ReplayFast.packedGroup 6 0x21a614e8059001e0edc49f88b12bca5a4a3aad69d2d5601642fc88c3125625044459612875f1d541d7829d0fa2018c01c806704fe40623aac00f053a26a43aa8058875f003c14e89a900b20ebc3aac26f11890ebe3aa800f006e00e41d7880b12110ebe00788c50eaa003c14e89a900b217e436387d100c600d401d8067043617340e7827f132a415475c8e330cfa21a4b5a881f12a20ebc8544755801e0a744d480590bf200dc01a89ad0d1622ec7b08eb91132231410d82390eaa242433582a3273d1d563aa80589177018c14e87d100ce09fa44cc00f053a26a42e688c490d3563c2e28614853b0a7445d803510d222641198ec4913322ec14e887190e221a601a803923790a7614e889910d24ee49dd88f980ca019c47ac8f305de234a479c0370072235614f82a11ead234e01b8039203a0a947b2489990d24ee49dd80591176086c2fc87d10026241c47b88ef22c621743b891830492202444c80ab1206571447a85fd2b7623e2434c00f006e00e44348909037a0ad4863892d05ca250c1db89ac90d3003c14e88bb052e223214ec0591176086c308800f10d20a7446996a9132a15b446a89a091cb0a1498848d5801e26b434589090bf224b4b4682832a39234e007829d10d2242445d81cf10e300e4812429d90d222ec0328037007200ec03485e127721b8c72390251ede41dc331829d039e23dc1a4847511e642148a384ee853b1b1c480899312c20a8c14e868b08ea11cc9814869a776016445d821b0eab17e4007969d125a1e944a1400f8eaa21c400787d110d25814465486990d22452438c6630cde19b4b5a896090d31d543e8969d11a62354464831110e2178c43448d5801e5a7446985c90bd6235448c96a711ed2356007969d11a609bc2f5866f2619234e00785c90bd622b445c88ab0d2e19bcb51923090d31f44032806300ce01a446988d511962f34464886911c20a0c08681cf229d234e00788d3258a211c851916311de541449148d391ee54144b048718fa2234c46a88b911ee19c443848d3801e1f440328063002600ec03380690cde269c42688470f02428c31e887111962324434828317ca04348a788e7039e561c4704871801e17ac137930c8c7b1f4431e88a88eab1d5400788d310e2244449595b1243921c63aa88712c0a003a469c75510e2003c2f59247123121c6332866f12cd1d563aa969d11a62394338800f0b924df48af9605108e249448c90a30ade44d44918637069248b443848d3801e251c46e89108eab003c3e8891511a6235490e884721461d5248ac00f122a24d446e890c922b003c2e48d3b061a21e400785eb0cde491c43848e5801e23bc47b88dd8cde5812435c10d2ab51d568b288ca8b3710b484b40598fa22372007c97d0b3617543aa87d1001e42ec02c857911ee259c46a88b906221a2cadc40598fa223740078059117a22acb51918f108e428c31ed16311590166007875500b223dc85c88472146458c491405980ca018c03380692496086c2fc859b0d8e0194031806700d2463c31e884f0e1e016404a83af215a21aa02cd18f108e428c8b1884f0ece166c10d85d50482073c477400f8b360eac3e8800f2d3a01644a788a880b3166c1d5800f2d3a17542fc8059117a24e410d891480b35a74472866d1e4a016418a887280b319b4792918f108e428c8b1890c801f0164008800f002a4bca85dc67111ed166e2cd88ba9a77087c69d48e5806e00e415a88ad05ca5a522cdc75511ca166a4a7c8e1119e232c3368a68922b0c2c4ff48e5837a1f4446a89472d6a2584336969d1e4a24d22cdc5d70fa2245434b859b11ca24142fc90ba8b371b44379897f286e42e442687d50b352456b4f8927286e0c442eb87d1122a253caec88d2922b42e442390a3006a00ec72f897f23fa2452a1bc5d70fa20194031806700d2232448385f9249650dab5bc6650ce2241ab4fc9270da21bca3aac7551239278601b803910162782b4ec037007206f486347558fa21d5446e88fd22c6216437f90b911751d5633787552d2a175cae081bd006e00e48638936ad2b06f401b803911860edc86388b08eab1d5414588bb0cde175cae089369ea70a0c8ce47d1923a1f44b4f866f2d2a1a5c7a9897d2d3744d4b0dc70326f93d4e3e8969d0af25a3cb4f866f123a22ecae0969a976321c408688ee8fa30c643e88936929b1fb4b0d47d1923a5a745d887d1118a4ee446047d1ad3e5aec339853b2d725a5434b8037007208744a689090606073c3e896b708e63d4a4a6d6b92d3e5a7401c803b0cf642bc37185e5120a253418181cf0692407ab5dd69d2d52178433d86e313212ec645d96b92d2a4594032806300ce01a442c90b517624e3c43556b9ad565a72b5bc8c5121253e4aef90ac94d31a5c53456b5807200ec2f1855aad6717ac30a56b18b8e1852b57c5dd0dc15ab633b86c70d2e0a0c38a8473055546ae85c91ab21595aae01b803910155aa64ca857913515066a0c881ead4f1a5c85dc31121755a7eb4a89190fea216485a889f11725a54b4f90c310f15a964b0892307ae24e2b51c31310c95a8634b87d091170c24445569f863224d2b4ec97f2d2a24741db969b863224dab4cc36b0b19467629d919c9f83073c7564ea39e9a3a8c0be8fc09f1f06647c756978a361be2b4ac31d1311122e092848a9e8f059470e4eb78692) (ReplayFast.packedGroup 6 0x4d4254936a91233d0c20894b0801308d40c08008911b003c86f488ba35a02f405c846108b6022c30194b89103003ca2e4879a2d213b23d7c19302510d8e06294c4800f1c9c3d780af000e0d8a439c37f0066034c0a3870a90d300b406186fc90cb00b432686fd0e321ed4a4a836307560cb41a744c58086131425c8bb28d87157c36183f09097003ca5582172479186e2f68425235e4e7430d47fd8cca19bc6af47d1819638023aac1592d05120634784bf140511ee2e6821b04de08f2239c28305a221a20e1cf6f03063b12034c3810695019e0a280d30a2606149ea4065837a0a3c15e4063827e04a202cc4810c6211ea01dc00f042a01da01cc00f1c2d00de00780471ba100560be9430802706f419182b5057208340e181d8801f003c0098281037a56fa009c91d007211cc00a830b00250056009803910ca11ca009c039002611cc8c78847219e005442687d5006e0b3433694fa802b00543e888e7260224aa01cc03908e6490c009403980d2243400a89410d2200dc1668473002619b42e7853b0d8a213c426870f0faa20b42a586b508de24d201bc00f006e00e415a403589924c0200ad6ab001d004e034800f037a1f440318035002600e401d8067002a233c49c934b2d6a176c0f6890d126622c413f893f04de01644a0856f10e633ac04a81e71d65016603487d1002a233c01d800f127222c401c934b0bb624fc13785ef08e61994986401580b211cc0078039007600543fe934b117a0c2c49193010f42461c3f688531096264c03287551321212e8eb84728ffb0164239800f037a212c45e96b5115a22d43fe88c310f22196186886490f34c048bf90a68ffb22b4143806908e61b143e889e10ade1ff2425c01500b211cc185884b0bde09bca0c8614909711cc18580591096306c980484b9246176c49347558bde579a370c50306d9016600787d1007200ec470934b0b8a22a4370847306161f444658287278a11cc18586d8802b11cc0078039007617149a5968e802317041ef400f801e004402c89ab11fa1d544638015001e26bc2e487d111da17bc89f90b88eab003c3e888ed04de231a379c5c92a010166008897d08e623f402c85c92a020c6c49b4473802a260a1d7d38f039e433c425406986360eba008c01100cb00543794011807200543e880650022004c0338069120e230c4d683112d6e07b4177892b050611cc4c981cf025e3e52239c015135a1b143e888e7006e00ec2b68967133a1a6c0f39537207a11cc7ad406980ca019c3aa82ef11de22ac00a890900ca018c03380692496019c3e8801303da0194008906720820b0c0978fac9017073c7ca475580ce01943aa82ef006e00ec034880b2c8613ac440888d05a241847b19063111611d443c488d806e246448d8bb11ed1222e0088065026600dc7b18fa5021a246444f812512b5220600a8881111a2312440c3112d45202e033806505de2244033806505de01a4277906705a2246424690848eab003c4638015001e26bc18887d111da019403180130072019c03481ed12620bbc168901b2072073c0f3899b0ada26922f0c2d120cd005601b80390bc2202c03185e127721f44033827f002a232445588bb1115178600a83af006e00e42f082b5120e0c6c3aa88f08bc3178403380691102019403382ee802b019401c8067052e005445c88c1204a0a8c17790669183005414b88f89173005414b8065006e019c47a8f6e802b19ec85786e50bca005427a489191e6234a445c035007222621a1c0ab068521c610f87e690d319d4953475591ee0f5c47746e18fa2087c10e88a8875f003c4c44015801e26241d780150bba1b8433d869f29d617fc28e851b18be18aa00ac3af0bc2003c03380690eaa00544b7475590e20ebca57800f0fa2018c033886911da254c4d58891118e09fc137875490d3019c2f08069075e005634f858b23a21f44009801500d2181443448718bc225da1d7c5e1075e264c007806700ca018c03485e113360c6cb5243af80b20ebc4bf4755806a00ec75b43af80ce01a42f0859110e2003c30883af12de21e44a3831b126a22e410f875490e3003c438889111164eec1d7890b2d0e254a445c5e1118121c62f0806700d221c4440d3bb0b2121c62f0888b0692230443888809183019c03485909117178403380690b220ebc4a4487192ba019401b803b00d2590c47e84eb12e2043425d8f7090d348dc280836d27951d561848095006a00ec3848755277643944b247098612073c384938e8eab0c2404a80350076439447b463d821a0c3c73c43af89e2439a14ec2871b25003e3aa800f075e0a7402c886910e2230c31e867b007642bc83b85e5116a0d2445c463d92020ebc3aa8871118619ec02c829d001e21a446085c7111622ec2fc8037006a00ec15290af1d0a3dd42f288b50c7a0ec49bb490190e200dc01a80391eae3ac4812818910c921c602c829d001e222c45d83af10d2073c43848bb920a09bc455488b853a003c03187d100ce09fc01a8039111622ac44cd0191d7208e4829488b80c60a743e8806704fe00dc01c90191ec20a94829486980c61f44033827f0bc200e44c888bd120209bc80c9053006e00d411c82a51ce91d56033829d00d20ebc2f086ad0b21003e14e80590bf2003c01b80392d3a0ad416687550d1621a44939691115a199c2e3826f273d)) (q (ReplayFast.packedGroup 6 0x42bc2e285a921c24ee45c585eb10b61e2c42e87ed0e1e1b2c3308bef059a0b2419882c691672e24404831916790cc65d288b3171622dc996854b0c2a184c19881fb01aa10c4544846f027e486a544c2fd064a2a247f4819320192fbe33d90af0b8a4ee45c584730bd6217c382885d0fda1b0425b861504d60cac0d1851697b71dd45ed885d0e1e2fbc8708e3d1a552fbe3ba8bef10ba1dc43878e3d196a438463b880506322fd25f7d3b921c21f9c6964bdb8eea217438793b90ade2f6c71e8d2c97b717343ba885d17b632dc23985eb06322fd4137937e97b71dd43f3d0a317dd0b1e34b82c68eeb2e143f384730eea32d42b793b9271e433c5f78d2d271e433c2e691fb1a391dd63f38b8517b60a143ba4bdb88e64ee465d8cb919d60c745ed826f043622546334775970a4ee49c790cf0eea34bc2e691fb21c234aa3bacb85271e1e7c3c587e70eea4ee46398d33063a0ce45fb8aed1a324a8c63c4c73970a4e3c3cf878b219e1f9c3ba85cd1a4e31d418e833923f6438468b8aeb25462fd25f7c5d323f51f9e9dc87e70d2e597c63c47e7a77244d469047759a364ee45c28cb3060608749c790cf0eea34342e68f791a1e0c745f791fb04de34242b78d0b0fce31ca7bcd3b91a1a17acb098c728eeb2e149dc8cb31ef24ee46908d27084a17b418e8bf30b9a4e3c3d087ed0ee932ce6598fa508e632d27d2d3b91ef317dcb2f86eb0d2e31e2659d3b91a1a32ccb2f847283372d94546816529fe06a4092819a9ee30a1c60f4f69804600a41144f5980ea01c42734f25a30e218496948559cb221543fc4c6f98de079c5f34ee798560a0c6364ecf84c646b42e148bb837a0a2ca5348b9917222ecb114ecb860a239275bc1a921793ace14681d89d5706d40d989a89cf302fc05e802100da07b273ac2031bdd391e0f09158890b1a3c89787d5255a157c24286ae9c3307641708d8888e725742394e1789ea5782239c31b18b643842394803a0fa3de4152902a88e7200c239831b175e358c33d91d91a4e1c04533480386363672239c31b100636746d78a67061e11ca401c31b175d1e1e37286e70c964b3a239ce3d10061e1c2398ca29c07179476294df20fd380603992589ba33ed41d88e8c9833084410b82ba8be317c42f58c189b670adc14681ec9b2703bca0e4d3b805a03348b84c8b81b2507a5a9c13f09a62d4c03148d3860e234a38fd46307621c7a5c0cb3d170202ac5444c638a8219f4330477d841a0ada37cc28d1081153e3e9877d0cee0434480939108f90a6e29d82a50536551c2a7425d86a20974aca84aa840b169c37c41ef840a07ba62fc5dd0c55306e86294548d6b0e5423146678cce4eac35a45678ace43b25fec11d004a075a5e6c2c312a52ece338914e9763172497295f896ef1a7c3604b0d9d1a3b3c2438eca96071fdc32a44898be2122257bc12522c24372503c0e104fd280e07e953293c30a0c8c249918cfa136435186c10afe160417689e1009626444bb49e18d4613648d34991932248123c1c26b06550aae35f832a84830aac3c18240935f0b0c96c416b81f605aa4d6c2a126bd003e00793a282e3003c0b8491f801e247a4d5c00f255126a6007923a934b003c70143a7801e0e9a1b4c00f06d1268600795b6933b003ca78499b801e46824cbc00f132d265600794bc9327003c94d4275801e09d24c8c00f2401262600791b0867f003c19f4983801e3d624aac00f12a925fe0078b7692fb003c8c64977801e43c2015c00f005501de007807692cf1b3c0b74965864a259c07d816d064a25924b8cb6d17220c344eb49658042259415b828b02dd25be38e904092cf42fc15a828d12cb15e442042339d8a08cc81243a981220ea2415c53b0cea0a0c41549618cb6194432b864927a11b4e2cc859f0de21b4a093c13d024d2576b2b92d091cf010c473487982ba21e24adc0cb26a1254e07b93fa8e1308743844951808653424a7c30718c525262e89584928f171cab04943a702322a4a0c66f244924362df890c927f195c3aa4939807a5a1249bc14f036d24d60a7942c8f9f19943e749018cee2402087c139021d22ae07888aa92670de4b39493181b659d2496c5eb17f924ae06193ae924f06f492a4925837a492215bc1bd056d0af60de82bc857306f415c4687837a1a1a491c03f1f7524760de930a92371b146d94919811e05b21d0c5df0741245618495ec92231a54914490d8b5e485a44ac5e91129242e0de951492134fb487d49078d524ed2482c3092141240e363954c92030a14b1248fd8cee4b3247cc67129d923de335950691eb06f49d248f3837a4e12478c5cb2add23be0078397042a2dda3bdc2030ef5043e077810e91db03ec8bc42bf837a0afa473c0d328c1238618a8311140d234e37f90b5050a4dec2cc82f285ef059417b48cf9f723c7c0cb900e91973ee40cc8f1e9193065477348c783263ee2462c05b002e0282461c6430c9212c2460cf2121de3eea45ed5f50e0657e245dc43d073e18042a285431c9a51cc1a0841726d2397a45cc00f117e085421e8601073e36fc20994b501b60e2c87886470cb6193c60384df1d5612ba45ac57921fd22c60ac8e1911621a8c27348b182b24cd2456c4110816170a455c17f28390aee0de82ba9153126c930489f913e12346c784b91619227e57d8af7097e2c0a0a8c151025e) (q (ReplayFast.packedGroup 6 0x139a478c71d041636ca401cc9d05a2369a400c1951f1d1fe603896168ecb073c899876522d5117e25c845f2bf11f9e25c953d2bf11f06a7f90b722911e6634a87bc8ef72ae456c8a8f2a462c7a3a0c123128a064c0cb8eec8e1305dc7c046f98a263f9235bc7411ee23b9a2e2c5c51fd919d62898f7a8c7b036c03b45c59622339c0b28a5a8a9f3fec836851320d511c62ab9394852b05940d48e1c84530e7c303841683930724114801f05290ebe6ae8b932c5a32221aac4ff13210d0e024820b00ed0b1e7c0817720210a760d48165280a1ada14dd0772b3241fa0cdc1470ef5062e33d90e1215e4ee4163829d0336062c14d8d8b1b2e10b452e830f012a380a14dc19b053a1be431e819b053a19ec85785c5075e2884239831913da28443f391628317066c14e82c703161be433d90af0b8a16bc2d490e123b21b2c1aa86a309b24e4cab893950a9e19d40e783432a4629145088a21069211cc80f8f55204e386c34b84710535153e52e8d59061e56921aac67b03360a7416386f9215e16bc87091d927720d5452e8d751ab2365c187809508ce19dc086870919d21b24142938f0f3e433caae854f0d423652384c3190c8a302c1378f5e86ab19ec0cd829d058e062c37c90af0b5e43848ec853b0cea073c1a18a4514a245ac23387f90e1e433c9c78a21142211cc141869d0d8e205a1a1c7090e023334148864503ba0d520cdc29d058e062c37c867b215e16bc2d490e123b21b949dc86cb174a19d40cd8ba3172627741a4810d0686194c344869f0d461a841808baf17362e9c5dd87410d8e580c3754343a72655c43cc851f1ee5066e14e90e1174a4ee45d482c70cf642bc2e2842d0f8211cc5d78b73063a1b2459f8a8d043e17bc0cd8b9b06720d0c5c6419b833627723ccd3932ae23d9c79b817b1e9118f618781cf21c24e54812429d8df22d3c163818b0df219ec85785c521c24ee46288c550a76310c14e847305220c6436385eb183e2f24137821b112a314c72c87f9214657748a48c3d2b7a312214ec29d0df230ac10e82c721c2314462183490ce614ec0c5867b23b2307c55b89fb012a0c240b289152d423f6423895951fb50a7637c93b90cf6476462d831d053a27ea1aac30f039e57bc7e493c702ee4b847f742c783161be433d90af0b5e43848ec8c391a3a2e14a918cb51a2228c414886452be5062e37c867b0dca43848ec951f03165654a2582c706aa14a461c8b4f18a2310c4fd8349012a3a7c75f4355858e062c25b86f90cf647649dc8c4f18723154216863d08be597a163c67b0dca062ca2591d92a3e42bc2d685a727721e6416385290a4e146c4018a89146227743ba91c3083228f42118a60858f0d5433d91d92a3e1be48708801058d1e6637c90e10f3120065d18d8b14b6073c3cc8eac8e830a1477343558cf6476428884f50dc9062e1aa86f90cf647640c58c4f0e8230e20c5c35521c21be40c582eb03be19ec8ec951f058e1d045d18d8b1f82296a3a0c7410cf61b9485785c5277205bc59e880108e5201633d92d50dc9200621687c1acbe253442e463d88e605ba1aac16f100a19ec372874121c21be40c591d92772147c17581df21f20d522f8c42312910d568a683552a3e2cf42f88bf70c7a30e451890c11a3918f63e08c510c7a29723e0c3491cb220043e08bef11e21c0451e48058cf61b943a0851f21c21be40c582eb03be43e48ec951f215e16a49dc86cb09fe20140b7914d08e60d542f88b3d170e2fde6218a451ab23f046884b87970e270c55b8ae70e022c4a5c3cbf7170e30e48608a3097ef314452e8d751932043418781251e512e1e5c38a510e0231225c3c5eb1806452259ec22d162d17c65d289dd169e2e145c985f106923ff23a0c7410cf6438437c818b05d6077c87c91d92a3e0c944ee8b4f15132e1c5448eaf054a3a0a544c189030e3d3a3a0c67b21c21be40c582eb03be4764a8f8740888f0c640b74441888e110403b480585da4e9a3a0c3230ee917c659e8b9306922a2214ecc2b169e30e460f8bc9053a31522c5d3492131062e9dc867b0d821a8c34f90af0b5a4764372858b07160e5427a818b0a3e0cac8e188b329a6143a0c5d3b90cf61b9485785a70b5a1b04350858b07160e548ec86f921c24f9c08c839109ea4e543448163082614dc0d1816f08e60c640c5458b8df24ee4870867b0d821a849f38119272a1a8c3448163215e16b42d386e523b2162c8e5806d0656068ca1681b7229a05bc295947306aa11cc18c8413031717c4375885d10b21efc3b8874117de200c0c58c891ab62e4c6ae880517fd062e5af818b13da270c4ee8a61257628f20c5c10d03162cf41d88f7297df2d3c4fd8c3918aa451461e4bdb83023b4a409c81305bd2e2e339854c8df30b9433d90af0b52438437293b90d962e2437c82b917164a2442082110b160094a654b8b971250843aa8159004a1a8c0ec8e1900ea14a42734b8985ca4e2c15a875524f518f604a863c970f3b0c7b6818320012d7e83a8f6d08ea420a59ecb85061e30e2544c10d1cf6061c7a448b78a3e422a459c06f00ea09fa3bad051066346f482f42c78eea216485a82c7271e2e12163c77510ba0b1c1418b5f0e1e438471e8c76858f1dd442e918310b62f6c5c38b6b08e61b1c8708b5f174a1a5c33a919d058e1a8445942c788ca11cc5af86970cf6) (ReplayFast.packedGroup 6 0x1834400853508ba0374464460d874647ac4dd84e30b62183486c869f0d9a4b6c75048c98d9a4db44644ea1a6da3a4c46589c29d273fac7bf817d1da126ee1d191eb0b4e183486c861121aa116485784fd137539f673e8f391d263efa73ecea11d2605e473e4ea19d423d2a4ddd26125ce02f44dd4f3d9e7a3fda872c92502dd2046408900295b32b642e150df8d7654b2863cc632a81430606280cb1ce13cde0c18eb8874746ec1d1459b9e6e402a1eecc8101562f4a1d1c59b07ba148428d83a30dea1b3475287549e4f3fec7c882c31fe526fe4e589bf136e0f5c4dc43a3a4c20f74291851b074641f4281931520110e8e93083dd0b36148428d83e5071e140c29183a3063a02fc79350099de2270a1eec59b0d9a184486a83dd07264bf4273860b20120f4405093e9287d41d60e281eca0130f741c984e702b2184486a92fd080a12cc48a943d031613dc793ce8111910f76a3883dc9dd305dc0c28fe087bb0c7486a8f590c2209fc97384b3063a0f746fc8f5924c2062c34f90d50d9a40247788ee90eaa3c9c28483e709ee403c05080791e3e3dfc83a80aea17b2af4541830b15690f76259818b063a166c86a850909ee182c1cf839707ba0e8cacf5063824a1e3a6e5c7f9065537266e48dca9f0b530c1954f55846626c277ac17d02fe3b12776c13b028e3e9a1f1c5a707c53ba677a8eec9bfb0b9415b49bd81c23ba22cdcdfd0b36146c28190c7137a3f444e1831d24c202f43a049bda18e166c28185210a3637f44de86cd1eaa231a4dec9bd212d37f62cd851b2179166e25990c10c22435481590c71bfa418c2cd4dfd8a1212cc34f861121aa40ac86386cd1d2e49dc0518ab9003e1d54a978f851bf9431e29192e6a18b0c7413f50c1831613e285ec5232159232e4658feaa17742247f581811da126ee74b89baa15b403c854d08902f63faa853c0a710014286070803a93771d042cdc9bb0b362712841c2591e853f8e10191729eab39849b94ef19eaa3f8c77881971f0d418e93088c69f0b41f47c2502b8726118a804c6110a8615049874fe3832a064c7754f85a056231e463900e9ef33de47e94f778ade43b2463c8c71fd537f67f18f7702ee40226f1cdfd1bc525168318ff89193270c3a0cf850e8223244a24e819d02403a83ecf7f20eb403c0bb8feaa0db15dc03b50639ec205dc7e95061a47e4d82828c66f104900462d780109d4b48ac81e43a387ca008c1d1924c9d2f3a9474b8ec102f23f7274bc17b1d2d3ec601f8fb0937b26f421189ba9d2705dc0c18e92a07b16a42dc83da9d670ae475982b495e7265415c4ae995ca2ba42118af286e3182c8a8837080e301d40384fd180de01ac2754fa1872e163c038c07109d53e163a08f849e7b3e840c98fd09df74bf41ef4e819df63cf40bc8e809fff057c177480190023a427e1c2150c793a5e0c38e969d4b3ffc75281811f8540e66dc8e0c957321b455c502b937610b44e25027828e445a7a2d2f50c313c9e7938f4486e70e241b94ea182fa3a8280fc08d017d3ff6653842519093d9e543830715290b760a382dc9e8b3d9c791813d1e892ba65728ae886e30dc4a9043a5882a0e241d24ff58712474a7f7c39f082d3f6e24b856a9fb301fc0574ee1807e3b821d2c60b083210541d283709f4b00cc0698fa49deb034477a4eed9dda3bd2793c1411e4d3bb606a8eec9dd308547744fc9811e00aa7d2c37f1bdd1cc6150873090d321a439080b09dc3010401e8ee09f1f4d643c84f899e163f4c0cc8fa29ef73fe478581971f453de67fc81931f453dc6017940e9e13034c7844f678286050409c8f889ebf1cbc38d94768c7b011431e4ef785860b6a736c7290e5e1c8438d945508465252735ce6d1cd63bda572c42d084a2b92735c0cf019239aa77bcea101863bda736c0cb01a603147364f559f8e3bfc0cc8f909e9346cc20b4f379e36065c7da4f27828e04ec7934f35808a035c03b4f09818a3c6a77acff51dea3c22797c14128a13cae2e4866522793ca61619426933b1b34302808f133905160a081448e63050c39882de9ddb031c77b4ee98b1e465403b4ee7879650ea1c2c04b070a01da761c14103553afe077812a9d5f065c7974145828a04e47c540af815e1c84a704ead827605247954e9f84ca1c72439c72b10e539ee25381369c5305040bb8e2903264442727c82325ae4c9a70dc0332435380e0ae94648e3f0dfc197871e9b0f16a42dc83de9a67033c37e864d0e421c64a2a8421013134be0de82af0cc134b630783209a3740ec0fd904c9a3306fc8894d1785420c5a687d331014502b60d591970159343625189609a17051ca274d098a3a0f347004c2f840e07b257bd45b05ad20a634a8af6900320040c388289003393c79a400b801620040c98ee880173f144008efc800730bc23a800300161c7a65cd0971da20ec48484cb39e160fb482b48998402080c80c4233913246f4119424d83ce0d841264c7983ce1f3a639c28b1441300e2c3838b222a4f225fbc695141d2fbe26c876a977719dc9604ba782b62206073888092eb433c851828712e92e1e2eb8d868f4b087418587a48f1b452c8b145a381f64b2a126c0ab0bf645f4126878d0b464d0a0b8c04502e12c7e09e80ef0542044a56cc1c103ad2ae62dc85b1082d2a2601793249323155c87f4949890e03bc8d2491582ba)))) (q (q (ReplayFast.packedGroup 6 0x8841eb81e8a55b0e641f95199821a4662954c313061a3092953c3130d070c34615453f9cbe38ec3414485aaee0b0424244698a7e11a4416529b9b1e4e046ab526d8ca61b0292cc69d123525d64ba8846a4ab1994b0d93e0a2a7119c99543db814e028451c93610786177c04383da8c7718ec8a951a5a34a18aa928c69d050e20b26f2cde51c1949366eb8e08a4973dbc80181771fc149260ac95648dbb0c342e486dca3af4b4c85b912c9fab461c4299388858f0b1c7f64f63a3ae4222434c03d10d13aee75d8f6302fa3f52104c2092ad9491e49f81451e9948f60179251115548ee0fe8203206d361e86080c31dfd36169c492af160135be72683411b0d332e66584c31b09332ea938d6e95eb01cc035846095e7335425f8cca95cb2b9457a4aad924e554c5794a9b95362ab237cc6f91f8d46b610193a88b17162c808457d8422077a2bdc57d0af601da0e0c1c129e900260048feca17b46b431386212965002682f8ed31f02422c83888ab258600227a4c6010ae23d2262ecc5d217948b684494b720b93d9e12c83208d6b03a431486b49d5f553c010911e9adb06546b64c5d9ece0c0c1888ae096a33abc76e49fd98ba2d444fe4a8f86162a3a5dac7b92a252d4662e8313062a2d42511ca23176a0c541868b74976b2ed41848cf6a45719c4b024a6d8d8219f49c94a2394da288c4ef49fd93fa0c444ef4c5d976a29b41878c5ca34748b49158311234548b662e8c2d06162d42915cbb5060633da52bc4b914ad290e52584bf148528e60718a38a45303141509654a437142c84f4a39a9be48fc9984a33a1363ee42439092945b121c8a449f5947228b44fa95511465485e5128a7906162792902c7032be9480603982eea3f742248f5d00f030e3b428ebd00f030a3dfa680cd011b4d474e18a830d16f1283e34a8697141d47462e485cd13d1473e53f88e113d534a61828cc698c301bc63048d38dfe4dd46948b4b11a62dba057c0c5015d47160719318988b19bc3368671188946f693d8653217d25a64b489d89a530c2c1888c2694f7175c69449d38616274a4b5ca2912d629ea8ddc665257127be4f7962b17d90e761ce8d55097e12e46b8517388ce1d1a7ecc2e922e51136229844d00ed35b60628fd89a0334046b651b396662b8c56783d7160d46868d08a7c95372a8454d83d7153916d62d685b50c55465e300843d232e22fa20cd369014a537c0438418a3630edc50851afa66218aa4b5c96b14fd08ae354822a98bf180462f51a58bfa4692878d2b521e146868d08a4ea34b0e5c2c651a194560f5c50e488b81ba222a687c0e31a1d3f269aa955302023f22847c37b06fe423a28ccdad0a3236c28cec68b0cd61fd4168926ca2f3177c8bc5197a966105a540c8d905e608745404fef8c023fba8c6c5df0c5545f61de862aa2f34d8c315517385ce01da8b5d2c7231e2e928b0d54b1a5224f2792c2872a9534a62e78ba491fb4b847684745850623f239fc6971e4a53e20c6c285031a1cfc3a290cf10a634a257acaed08422bd28afc5f70bb208749c78563230e18d48e2514b8b9e54027b2d14b1ec945768ae8252a2a345448084e9184b609542b547098e123a428a8cf8103063b4a8a7c67b09dd08a61b582288e131c247f6514b83063af279bcf371ec1452641180070e7544fe09d81aaa27b062c27b47af81ee1eba89dc10125952bee6c7938115f544ce4e589cf13720edc4db47cb86f61f2a789cf13200105ce04881728f5f04ec3d7495b8306256a877c13926c93a8606f8ea095732ae48774ebf82723afa756c1552b2d24fe0a08eac8d07180434146518ca224fa432c0c310c9445e2f7937e8d8717cc36147cb819e1f2a1b4c6a906d1444e78f900f032a3faa888cff31f3a065c78350fbac5246fa000c0011d853ec60218fb08b6716cc2de841c93a7279c4e983b713a1306e7688f7f1e3e3ee460d8822a1e3105449d90ef8b7216c420c50ed8e6a1d3476144eb872e1ae42754f5f819e3d7a873d13522765aca86fcb8504de2fca86cca11076e2882863c20d03bd3fdea6695a28f3700bc3cd4fbf957e2a0c55e8ab5170e2a620efceb303bd3e8601080a09e73473c8084efb81ba483a464d1cf201d04ce09988c89d434fdc9ad42058dca1b9c321820482d7020c0b543a385ca0caa099c3a323d604cc2d8869f0d9a1d52099d261026623261d192370c223e821b9c67b215d04ce1d190d902661a7c8f585b10d9a184477d88c906e6020c86f48c9879e23221b9c3a321b204cc98a8ea1246e0dcc778909515e13bee1d190d902664c54750831b02de41f477d4ea18c223ce41d18ea09e733efc1d191eb0b6a169c308813321b23ce406f815d036e14a427083db0142512401185812a813efe97081329e9703c47c34f39872614b49a24133874618440998ea1a46e3e82701cecf107d117606680cf20b1070e0e1900287c708040fe901682670e8c86c8ea121060c6c30891eb08ba0f8c0998e0302de200477dc00b13853a8630883a321b247ac22e8e0305550f8e2da85a707c60f7c29390d525f904ce34f86cd02a604cc01381050206431a701c5b50b4e3a8486a8e031df53a86294852d267926ee0c381851d092326293845888bb46ec22e460d8282051c7b2445d8d76062c22e400b80163fb222ec4fb1376138c27083a323d616c486c869f0c22) (ReplayFast.packedGroup 6 0xc9c5c88e5f1d45317e30090e118be1b8c1fe86432cc53cee5c88b4a9d1f18042e183f90c55397e28688bf09f138265c888009b6f36dc6dd8e0903123762048c09102d937066e08e0c97233cec726834104520c6c747850d23c2397c27a4b4997220c4c5a44f3b9e76497c8b48e8f2a1208a418c948d063607b428691591e66163a79dc2291d1e3ccc18c901b1e7626ea80dd27306553cce79984f49e9b43841a94f338d9e0c6c17f94bb0a193ba607390f29d2b0c4c18a8a829d1f41948fd4e778c3e189448c46f98df23fa26dad24b1dd23ccc7a84d51879e116249dcda71aa224ea05fc0bf254a02f2603d34f0c552d5e3f995ce964717f42c64b1f8e562c7a574c20303fe406a258cae916450f6607296788453301c258816f064e2d5c72190ad01c2029c9b4875707b208a436686f71d1e191c6da924c845305bc286850b04523d34724d0e10b0d2d5e258832716ad36d68578682980f12c40b78c071b6a390e19388009b6b301c258816f04fa48fc46a8327215a36d41ed86cb09ed36d632386e3258134b672f839f1c76465a603c4b104fa59e45abce7f16ad12c660384b11a5a05bc92e8800980f12c40ab925b1a5a2d5e0b78b4ba042466246ac5ff0c021432258cd2d09622d5c46a816f18c2438474a48d596ae12c4696832b11aa039c5a586f723192d5e258806b02412d2e07385b501b201b4037850d0a162124b1a85db2d31235670b816f16ad12c62588e431a5a13d479544b1896236d48b4925f1c8634b40b792e70d0616468708590896336d48b4925f09621b347218d2d02de17fc2ef8c070c5639dc79592e7077a2b6411988d5169512c67218d2d1b6a497c8b489372b9e480425892a91c9112c6696850d1c92142c2f290af21c2190c32484b107fa4f64acd52019a5a390c2868e490bba22fc7dfc4f50dcd39260b78e949b6b390c6968db49c8759e41954db582de2002696ce491a5a05bc6da8ebb0d9a42b437b9629247e029c9b08647249a47643414db58d9a0cac92f92e128d21bdc18e802103da36d42f291d90c8e50fa6dad25f28d200840eb80df247e4b84ae793690d0613dc72183c31b693aee06f95a09c933ab49f98ebb065534b60b7850d2402497c75680df2b4224dc9709469247e00840eb8e490bca1b2c1cf91d90c8e34b42e14e49a6d21a0c7518e4b1c923c547f08fad21d20f64a1f81990c1e3efa900c50d02de0cac96890e1215a1d5c62f9200a5a30cac0b786832496055c9f982eea58313dc6f24ebb82ae0bba73bce771d754aa6ada859096af13e43418b5690971a8c25684af009656a44255193a58233ca269c3832326134a939d0f91375480610b92010b21491e2ee95e1215e14a46b2519198ae357c9688baa8d1b1a4434650d7805e00cc7ba50c1a7fe26ea810d0212c2a3f1a810c17b030e3a6a7b2d021299a3d92832d2ff1e553d967b28ffaa043435c7fd4fdda98e26ea774cee902fe3f1a7b5d4cd137726ec0e14f4d8d06492a4ddc9bb1d5206247a84d87a182361c7544f3b8ff20462799c17b1e813c8e9708e929d473dfc7f5817f2111060e0c18ea29e232eac1378c10849317e41244ef98d4652ac2584e958d064b9a3ffc5af0ffd3a3e0708e949cef39dc0c081891e6539de73b817f1d1d3a56830954883eb15a40fa4e7f8242047c035947c99571a8c97a4369844e0da2346c68d195524fe85195d4828b24fc0a24d29a55234a47884db59ed641948108db49acb190c32484ae96af3b049798fdc92774e046b2449d893a24ea4d3d2e518ad05160a29247027e3c8a0c1c1831cfe05e479d4183830605dc74a4683934e49cc3414b4b968e2d2c5ab83d716893b660a181471e9939be7378ed91df142361be8381211910d61c184352322134a836c4df09ba01da2bac57520d93b660c18ed896c310945b052fd9b723822600c46107bd2f5e5f48c0107ae2f5a97ac121023e4ba409644d38706134a788d2a9188136d66da8f11178d41860709060a5e705f47b552e7a5ce3f8256cd3950422178c56c52e79dea3dba7fec15f09cd32b67fe8cac9d971a4c76552e5988630ac1eb8c1e96930c545a44c6598ca1baa96ccc932d354ae695c8cec97430c3c5d649ef93de0c4c1868bc290a321445d049a7a4e6269c6195273861e0c141898b7c977f49cc5d748e1977e23841898b5aa5af30546d281e719454b4e0e78c98a5a336643808d22814b029405395c300460084037806d0bfa54ac2c64dbfa7fe568a20cc60126d236fc20c5273812a349a649c69519252d3634e8f5290a30c4c18a8b4c903317e414192732c1d16564288671243e165440c4c658d2e323a5dfcc65061e2efa5c8cc41061e2e42625c31506262d3a5d0cc4b061e2e82966cc8f1a9e0f5c6bd44eb82b213aa2afc53b0abd4b2690c8ce8a58b357c1db8c88a587062c6b192c1a9ce36ba95cc3b719394ad65d583b716c9324e345869719254abea008d228eff14ec3bf5199a0063b140bc8fe08fef06f43fb4fd99bbe2002795ced119ab42240c48f7e934f0c141848b588fef3f6436047618cde199466a463b8fee152a2afc6c9050a19dc9824429a3fa1c0c96443e9850a46621aec8070dfe463a110c30d0c7507a629e86c50b92199434689a71e56213c42691830fda1f54abd855f0c2655dc35781fb06ba10a41f4814b0e1a20543888761043e)) (q (ReplayFast.packedGroup 6 0x2c5c676915b216e4a2a4f9cef126d22d2a4c7c9fb060e28824a4cb511e9d247e00180db22b9242e50683b7143d1d869c4876126f923be9c48847214644d48b28bf690df17ac8b2886f0dd522068418ef090eb000c2c395630d4a511a3b0c30d0ec121be34a8ac490db2c2c64e8b2d1602583456e486595c6583456746bd957e2ccc1688ace8d1b4df4337866514951976345904e8cb72a64551886b1541191e40092770c8d193e325926c8b7749dc2dd800a8c8f3bc42ddc1352ae604da2dccafd231e2c120a8c0030d7a05420d7c13b035d0e76288839c8b6305dcb2a45a9ac3e242a17dc28705f5095e09e82568a8f1a2c346454582963b6201ec03d10c9150e01e8d32898b0dec26240ad818a02b22a0ce1903b9123e34c848e87bf3fdc85642ef830a345a12bc1fd1ded000e0018e6083b7111428741d399d6278c1858a74800759f4001851d1ccd000e705966b0006074a041c323056d000e0ed808301c2000c8cd8073299d076e6fb85bb0cba375c180865d0a82151c04194f5057a095c001919b00e6076a12bc65d057a000c6ed89f313ee27c41eb8a0483b7085400182ee83a735bc27d4083800616c42a085a90a8618ac2c3400f8616552a001c00303a600649ad80830cba150400790bf131e21ba0e9c1d300065994a2c800302b622040e9ce6103a6000c47781d3000614a40ae85b10b5218ac9ef81b683a7191c32786c1001f0c94001c86d04ae197461a800300ba006408e886d03b6095c001808310dd000e43682571a0a39844368257042a582c6f685a90006020c72683410b72150c2a281db10ea4f0c1ef800f20da53f40e994cd0cb521d643a86470b5242bc27e487590da095c00183971bda138c4be48738726149c9a3486d84ae0caa361c39709cd196e7268e111caa38846f38e051c7e0804439943084af1afc00141d38cb6074c71340039cc2062c00184f6842f129c09a4003a8b2000c176841f010615042d48543072a582c10b91ff1cae113c4cd888922ae21f443b88750d320d84051c3990d85000e323864f0d8236ec28880030b6215042d4854310da095ca66862b014647fa436c6ad0a2238447268d131cb5196e021803d1b9d000e7268e5b0702020c3568e4d1cb639546f380031b8912c611689c881470e2c1bb80830d5a39341a08e5b1bd639446f389491be5020e041891f014605748ea891f0146057404184b101ca06da258c5b10b5218ac051891f010615042a1925f261d028e48f8a8309622a0c051891f0eae512c6e041af832e06ba258d44b1b71028e73380a3010639341a085b90b5212c41ef837309fa463481c44b1923e05641cb86bf0b6219742a085a90a8612c493990a10c560adc108930e89634ba448f40a39b6e247c43680830cb616a4258849b06e6206c05184f71d4912c648f80830a124da455c40a3923e0e5c04185b10b52503493b90a1157218ac9ef93190146378c00f84b1285637226ecc211056d247e48f94589b8355e4706491f923e36ee17293ea923f193c32386c1150636ec037805b01ce247a6ddc0830c9e191cad086c0950736ec6e08a831bc936ee0c584f70107399c70480831b76146c95290389b77193c32386c11bb2055c6dd927b023137660418e091b6d020e041851b1cc1020e0418dbb8b76376432e8300810738246dd8083282237de2d885a9299a18ac9ef91be9bb3191c730864f0a361b04954816f1c12375e9268dd71bee05fc6ec4dbb8c9e16c42a085430c8e14e436083952c1647144fc91fe9b7336e497e8dbb030237da954d27b27d54a966e0918d8c9e191ca258f33aa521b02704c5230c8e193c19286c0878b3ccc1e285ff0d9a382407080a70bbe54e2704c3c51e66382411381bd0bfe4a948c686e309fa42b2952c3c51e6638243ab90ac9c1317fca6695311c1149ce00c805d023549760709061014d0f1611381bd0dc613dc8568f3302de168c3679369044e0a2c0de8f63298e142c28684f521ea0f14b1a4f339e662d2a92dc309062a2b82925c48d15e53cce8fd8f3302dd0aee6ef82ba980f17fc6035241804a046a2b9d4730ae625da91dd3cf100148069b3933b08350f662ff85df081649041ec4f8b8b6a58d2205c40b0c021014a59862a9f0712a4251892495cb4d8c20b44b195ca12c2743ce871f1605e47c151e18c3e57428bec40508b14236a6f8e96a0cb04f40a38f90a07b1b342ff901f8bbe45f42e1501b8bb653d279dc27d0af50a4e1c1908c8453007c09b42278526089c32e85bb04520c042a18541237e01b4037858c950739341a0951f2a6240f2113c22905262a0c79d8787044e192c8ec901a844f1b3c95983010b6e089c91f906128d258ba79dc4f71e75346e91d8d1aa0374b8405395452c5d3cee54182931d463ab48564e098c56177ca8f4a838526527c5414c5f8b463d8a5c8cf31032e3b7a541c293299a58bc8df4591804a047a149c293172208a479d925f064a0c9c14881d704662a145418a9305a23af47eb818120cd0a4e14994091e750a4e114831b1c120a4c92f8b9104520a4418c81ed22d2068c2c882291e5608b45c892e711c227f42f592eb084a2d242c788ada2b2142a1ecc5c3115a407a149c293063608a2149cb9104523cec62f83d902aa04748ea82931cbf1ffc1804c5f9e7608a45c8829124be0c640f69169064e397c62f850c9cbf) (q (ReplayFast.packedGroup 6 0x30141158cda8a331adc233960d19da30ac65f8be30b92093492c8ceb0a7615bc674446f8a6e2be466681650a0634dc2808d4f199a2be418e8bff191210a6055821f03410aa618d820885133b946ef8e6e845717244a0420984562c6c214822b0a32082427d822b0b3e10a43b58d490a6e36b434595d510b61e0442e91830ee2328414496190c6e304c2fe846f1b450a266d68d610cd2328455c8da305123164086828305a22e841544637ac32304c4fc9621175911be8a08bac8853167c35186ad04560824241851125322fbc6b08981130a2c6c62c8d49021a19dc2148d3319e20c1414294ff280e57c43cf81a5034e18dc3d98781177611f4480867f0402560a214cd490bee31646b086cf1942437442d8781175a0a0c18787450cfe0b340e794ab0c9e318c6cd422b88de0824115878d16322bc45fb842892b32c643428af890332c649f08b168f1b1dac2cf476196a2369a369caab22c63272115c46f0412167c27d822b0a6d1ac61fa884721461fd43588c9c87eb4df4941422b89fe1d84b0c83212c3213fc3fe86390f1a20642fc964d0da646ec42e85970b9e1dc43e3950d12b202ac93583f504d60d64195822b059a59ec6ad49599a8615b46a04819981a15b48dd85cf18151e368ad88590dfe332459f878d16c91d863fe881912b217242f58761244e211cad78cee92b3369c6a28ced061a10a23c1c78316a225d240cc22d2c0a4df442390a30d634f8464f46399abe327c34b8ae488df08242cf84fb22324a645f7846f0c721ac4b0c8571156e2b5c5528ecb162918e631c9619064118e695386b70c7219bc3c18a0519391e0e2e48aa28c733574621922b191111be94c86390d6215e4b0c8571272a3114afe8ac715f22adc5468b13154a2c5434b81cf2356079c40c846f20291ac658b8ac715f22adc2e485eb0d2e19bc64346398a6e2fbc94c8639045a15e4b0c857118961ac48b5884d108e1e04851878325021bbc3498c9a8f07350461e8c7f171a14ec0e796ad23551ac669b8bff1ab632248a08b928c73373c42390a322ca44d48ad8c89183e326c31c810d176615bc9698b648a97079c888428980061aa436781bd06320a2c492950d13420a2487a846d27964b2c0299362841336c42a587830b3e14dc27f8d631b5e08246d5937d109a1e043ea86b11316316a358cdaf1ac61e0c8c98003163a352c18c8f8305163054651950d2a322564055869122223bac16186b0841314dc27d859f0a9636bc6b1820918b6261c5f2c84d0f02262e5f28ca2930f1e0c3e0ccc9175d082600184ff1a962c74b0c8c150156358c0de8baf062a175c4a08cf30d9e0a2ca86820921ea5464782822b25ad152e2cf92990d46152c2e485cf1b5615e46ce454b9ac6316c08683130cde2c744c589870d5a487c427884d108e1c3c3c090cf0f8252ac32786c118ca19f46798d9d2b122404945818d0a96051c5fd81a72351319662d86cf18c6367471e8bae8f830b343a28ca28b3f13ec2cf87c097371ff45cd8b1716322be49db8b08973728bc6d38d5d2c7635e2517c7fd25b11f063e08a2f1ac235f458d8dad08ce12ec5cd8da92c32304c2fc882919412e6e9f095cd10b528be3fe92d9145e35ec6bc96191736301418a95da945f1ff434a8a2f15ca48d442b4ae597564a749634a2f8ffa574c5c9494f897628ba3e0cdb1000614dc287839f0f06358c6bf8b1d1b5e12ec34787c11b56177cb0c8baf182a4b1c2eb8941109a33cc3ed86cf22420d648cb47c19b5e4df442687db24fa328a3c1c6650cde35c22cfc00309f614dc287859f0bbe072c45f86010ae24184696459f89f6167c3c1894f1b6235f46d48c59163633c42f587c0929f49ec3448db11b522c6c67885eb0f7a2eb23c1c5370a1e44643c1894f1b6235846be8c59194217ac233867705064374946885b1b462d342b78d9a929f08b459647838f062b922cfc5370b3e37246eb8783a51249ec17283a327160e4410a928e8b3f1e0c6328dab18aa35e458b8ced0f82167c2c9894e8f074a2493d82e50d12376c3c189f719391e0e2e485eb226a21743f687830c29376e6b18d7f194658346794dd798ca2cf26e4c4fb0a6e2cf429b850f15ca31962e48dc90bd6373c42390a32bf231926e7d37d26f219bc6214dc99ac6316c6bf8ca32262487c1419259109a562c29d8da50ade3672572c39f237a4a2418c83a3042a37248a691c30b4651cc5724dc985160c043fc88b32a3600426e2d1b114c5370648683009b771a2c34b8a18882f000c30085af0b82105a6dccb09158e2c5458b8485163125d66d38975193d0d3e08f8121004e0d3a6dbd5451c85105e20584169adf04940f38f98869f01cc1a7448f8bea0d84126812503ce123a699d55719e1123e31f848e9a4f35f46a48da31942304c6788287049930d618a8c349a2f087c10d8a8697ef0c545464b3597ee2cd2689c4bb2ab6042c0c14c35861a2a1a355c003124a0a2c14886ab060215b461a4d05862a0c345b94c358a82020c3ff4bf7862a2a5a5a8d2b91b552b16531925514cd25d66778ac5061a25d2562d389062a0c345bd47cfac0a2842242c66526fa21343ea86c50bd212143e746f18bd61bc49c44ab9901242aa551c5eb244e58146364647a79e191a541cd270846352a50fcc61014d02fe6ef80bf1de1281634b8b1719da57c46a249f79b3e) (ReplayFast.packedGroup 6 0x451427f8cbe8897062c63e818b1a0214dc22885cb1ac633cc3649589089613fc5d78a831a9608746fd91430bda0e648694451831636ba225c6c91afe44c425d91e51bfe36741f4933288471e645d5429986324384278829909fe11cc4ae818b089611442118485045a2bb2242cc7511ee30e2211c473167a17e49f0885d0e1e1f1c3f684852ad23504589842301564ab2242cd37128e3562228c45127c221743f6848517e22f14aa88bf4890b2fe44a38c0a8897369c69196610bd61bac6cc885d0f7e351c2f88d5e85334384278847312ba062c649844b090a184c2fc86eb10b61ecc2cf8c491a9e0a646ba4613889612142fc8c930c8e1bac42d878b0fb631d43098ae68c8f324c3238c9d1912378464c46478bf21bac42d87b30f161f6c2cf861315f237845894613824a49f495e8c428b3f08b443544858bf2324c375885b193e35ec3638d9918ae357c237c4671699112e6498c1108a2112c6024451845a2aaa225d13510b61ecc3c5865b17a2571409292bd178d00de10486130b3e1e0c110803704121474242844b0a3a0c7491b8a63103227b2225c51d246e1b3434f93970c8e13ec228844b111a11bc4174485863a48dc379848523b6002c4e689c7136e27244e58c791365121691b83391e7227344e389b71392270424289ca8de74e5c93f91db001627344e489b913661bcc4da481994be29845088c7914c911be1b7846f004e481a3c1c59f02dd0ea68a683a88b3f0c6c01b42218442167a323c961026a587c63193e68443191c104851d006e0c748ed87831032115cb21831b089e029c49f8b190cca2bc45738ad704422a9249fc16f2476002a40cc51d063a476c27d844b079e48dc18d816f10321a9c7ec95a6903348dc91d800b1b711e0e104851d006e48dca7584fb08a2112c4468b770cfa472c19546478412147401b9237063a0c6c3238da3194233c458d8c132aae238a323c0370412147418d816f06724e5c21d8445246e191c6dc4037806e299401b859f841213ec28e843b08a20f3c58d90111da605e42cf46d996063962358d20f118100de10480370c27113c27d442982ca3f7a1b4c36902dd0fd64b3914d02de0ea417f8c6486d31b3c8a6832b07520bfc4a04267a3b6099c525412d94b2293c50e9581145500de104851d085213ec21d83bd079a0f3c096803714c2299c51e8a630d1a1a2c49f8846806f082428e842909f60ef41e683cf025a00dc1b487fd0d610da66d58c5b1b5e358c5f28dce806f112c228843b0ffa107c1b483f5108e428c3fe80370f06256201bc037063220648ed88c086d336ac6a585c90bda4ec49be412d8896114420f8369025a298453385c91b9e2534427412d88a2112c1b48cab08762004096816e8853082428e84fb08761144225842914c229445228a67147a172433791c088530f3c64d8b9b111a184c6ae8d7908523272309c41f0b9217ac309881f0dfe1b6418a9021192a2a32214d60d085233b264dcd631afe326c8ef8dae993722342148dda90d72c045858da710d62aea323c6471e7132560b7916706323bec460495b9aaa360c5878c9519ca1b748bf928a8817256c3f240038006102a643c0031ced319600193529897000c92e4c3d800647825fdc003203d2fde001903c87b3000c1ec43c580060f125f7c0031d1d2b660018ad8893b000c24e43db80060f6a5ddc00321792ece0018d2e9473000c51c4ba1800657a25c4c0031f912d460018d0e95cb000c8d74ab98006380a551c00321c92676001899c9497000c7674a0580062e22501c0032a91262e0018a029123000c44843c380060f0a445c0031115194600186509163000c458475580061d524c3c0032a710fde00183f6930b000c9d341078006041a1d3c003074d023e001808e9303000ca5842b380060aca4bac00329752496001892487f7000c1fd42538006094a4a7c0032889250600193be9233000c9b548f5800623d2485c00326dd24060019360907f000c82547cf80064cc23c6c003107d03f600180fc8ed7000c87a468580064412330c0031231170e00185c28c6f000c330459f9fda40448a891ef1bbe52b21b4c6a30fed00de6ef892705c200da096c0030d9e22343519013105e11bc2b285750b8604b4111822506d111be8c491c888530c647c2428985c20b8c4cd420989f608245328a450512299429b850114a20c6c5108a1107ae5604531830724fe27ea144c289148a2884533866f142229a44ee42898a6e299c522866f051228f42fb842914c647f442c86ff25262772214ca11148a19bcb0290dd09622174b0c8571230627b44048a5e851314dc3678a67148a19bc14487cf14c10a2627f82888553293c4858a4a8513000c2ef850f05120e7ca5d8601117e465c2b6906127b20042144c0030bbe143c696860120c222fa115c53d25424a8a104c2a9041213ec29b822b163634cc2808d7d0a0635246788b1b063a304c2148ca0845714dc237822b02de140431b8519051231b44a78c9e8a331a1458c42898006140428186cd024a58342cf8cef197e17fcb0c89f907b212ec28c925d01560a2231bd2cd19b5167e337960d19de33b493e85c924211466602960d17c508ae23785370a02140c93f831d254e167c28c8ac718da32741158bd08a334a9c28c8ad72b022c222cfc00302de1b342ff89f924ba466228cc5191af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ce428c80a480e31b4423d91b3137e04cc4364001806e09d41a280710a36149c362837109d654342b192e91ffe447c84590111cca40cc7c0907121323a5406980008ac70c6c29385632896249c0af946e8ac71aac1918651124d0dc67e8831906e113aea38832a88f705bc9308f38868b09d401b851b0a4e158c0388345236645b491b847b0bfe1b340b789bf189613ac40043458a360d147e88371a4c211f2046c0bd016e008c0468370868b0c741a245638dd20c84368961909f511f63588f3888f70e5c6034275806e13649308563025a138c270851b04ea15dc0998d630b9204cc25b86c50cde44c42ce8b0f139e1a7423d8abf021a0a0c23e87d70b2911ee4e785c90d9e1b4418c8a05166a2a5c55881cd0daa1da423d459d896e16749748a67226219bc2cf8c4d021a575c90f459f8d3a049462d810d1baa246a2cec6cf07462814a52820d264618f4005457784ea158c01b84d90266328a13ac03709b2158c25b827511ba353c2bb8af884eb3224337937d108e428c13a45778bd6581431888288ac70aac01b812d0636136464e83191b5635746bc84b708ce303c58b85f9105109d6afc8c8e825b0aac01b851b0b3e48dc26c82750b3a1b4409693f1141e44d442c86ff26fa19bc4b442758b760aac01b84d90a36167c91b827512b6172c01b851b09b215dc2b189548b9721945834563a46e0c8493086a10b9509d626c9261246e1a8427184e1064209d42bb89550b9621bc42c86ff0ac64e222e5c6091e722304aa982650166514c2b545bb8da20aac01b859f09b221b401b84d924c2146c91b86a109c61384190857712aa16ec0b7800a8b7718241328f35016615aca2980272aa65084384459f855600dc2cf84d90a361b4493085bb272e420c099859d10da474c78945bb806e138c270859f04ea0c822cec6d1193a485c2ce412d91de04b22cfc2ab006e136428d92610b3e04cc0b78a610da23ce4436459f855600dc26c85630b3e16ec64e89f71b5516ee37883448b3f158c09688ef142e16765128a552b0229222b1c3a30a831b44341898e855700dc27184e112fa0aaa242cca11b5a0f5c6784423804a150447a43e99a4e2c6a1dcc5d50b9e34721a2cd6319462ebc8288cf28533087ca884241999a2ffca808c428457469c1c394a9238e569a0d2c6912579064634e822a814b4b146664037834a02945108a450532062c01b40a5806e06942788241006e02940d28191068a2be428c9643161215c49cb8579162a2bc458988350ce617441a4863a868b00dc05281a50322108c1dc81912c8605bc0c592cd02ca1b249dd834509764b946ff83e8868b315c1a28baa877300dc05281a502de064427885dd0772108cb218cdb2776062c61586b718da2dcc677810d0cee0b4418787851a25108eb218ccd1a9e4eec0c58c431912357c182869124ae04943cf878b25790ee62ff95c2832306441a7ca21148a062c14cd55f14c506462788191048332d4688818b255d06460c8823f95f2062c28c419189e209040b7829902ca05bc11f819107ae4b945b28345860a025410e82f88323062c0b28c570962327c08692570f461d0cb338190853332240c58d5f0d2208fc97294ff0f3e1e2c95e8123024a353c28086a7067212b429b92372c7909060b78ced199a08fc615810d031633bc3348c6d0d6e0b441208cbf16e60c3c9279144848331b40b78503067216ec66d923b024a12ec743423f83161b2c0de965710ea318485341a7950e2a2c54283d703162a4a0d2c31b014b00dc14c8485014a288453384f1146217749dd818b13f6298c4ee830322be1a2c51e88e5088a5902052c1a509e22b9c54685d9012a2b5c10e830915f205bc2ee93bb03162adc0868677050a1c041208b13039a1a04ac880a5069e20020d2c4f10b3e177427893bb0316172c21181a5170a30e46918309050a1a2caf888e51a0e58fc5f941a582ca0694086830529fe1e8c3a18191012a4ad20d2c1650c2223fc5a788fb18ae430c04a85d90612087470e868b0f42069c0d287bd0f7e1d9c2ce85f9077208fc85983452445108e0c593bb0bba13c465a8b73185633bc04a85d9061e0434380868b19d21a0405284230a3a45bc2b68be319d61bbc10d853d10ba240c3b38563197d172e6668c43172634446af8165060a0a14345915f23ae34dcb1f8bfe8b3f17746798d632b122ebc5df8309043a0be49558c5a890b00dc14c84f108e612145188a4513ba062c531868b277627ec8708a5d0dda5a22242c037090a0a622b1c23f04d64f4a242c4f127761b8c32592b321822d2a225c285021a501a211c423004a047c7414423aa4a0d3c7414299806e13c414c8423089605bc24244b186122eaa242d4df1695108e14c841f031613c44ae847321c2108c228848513ea28da242c4730316298c5308a4514ba17ac1a4938288a33f746da4423a7d6048418c8dca853313c429b82990846112e5338a310316298c5308a21148a4f8442c8de1216a2974b2b89fb271e2772211c18b12ba11cc87084b114c629144fd955114b90a6629b818b09e20a640b7844b08462b9c6918d21196a1a2c1db84848847112c29b818b0ec21144211868b076e2b1c242c5eb0f7a2d92211c5eb0b96062c58c84231af62eac27f87bd061208746a386350ac511460c58cef199a4f8442e885b0f7e1f5442b8b7319b6) (ReplayFast.packedGroup 6 0xa0c3c78be286eb2f0c9488c2485b3062c836926103aa08845e18c2d18522d1c61381e70bea086c93187e10d05088611082d906222fb467d8ce303ce073c0928f9285b30a0c34d853d16762df45b88b6f25461b1423394290f1108867ca8221039e2cec6b78b70844331bc66e81251f3107565438adb156a3174405409d85960c7418d83270a96027416c8ceb03aa08821b0cddf1de1075691b86910d4a17fc91b866703aa1ac219ecf691879088618d8adf05b233ac3529237013a09ec13e85ff0a961b441658323063a0c9c366833d0b3a15ac2b6897708463acc73d81591e4e321c4df83c5044242a219ecab518ba178216cc323063a0c6c19382d9153a345c2b042d9813a09f42a582cb063a0c6c193833d2c860b645f0812506c211f4930821686c30c7418d8be10aba0b2c193850303aa2f7444083612aa60dd47d942d9867a1574875809d0bfe0b2c18e831b0d9a079c82485031e860b64677433d8aba43ac2a5831d06360cf45f58b7b144e079c18a9040867b0cf42ae90eb06460c7418d832717c6079c2fa903b05a20e2c10d869887172dc45a381250b523e7219ec09d0bfe0b2c18e831b064e1b3419c939b1e860f1467789ed05b315748758323064e079c81d91b51e0e444416880ab1bbe2e2461285db0025085e01b8532842b17a4986409d813a0c74459910083ab14040009167215a288204ec32706360c74191854b0ba602743528605246e199c45987f9298607543528605246e1b442b582171de208547fa88110f9a4444793859b23460b0c2898fb6842b554c28086e083ab55b4012812f26aa3bc204ec1d5056e0a3415a8ddf0d9a1a9447a859d0c0a15ac1c594e3042a06f414b92370cce281ca6182d90aa220443e691111e4e0b0c7758f971f5e3a346e88239030e01ec04e42d98ab60cd42f341d58b3a1a94302856b0716538c10a92370cce07542a98a07067a26ec16c433d837a1a943668bb301fa377c19e85e7933a3bc22e9cadf15ba19942e485d3248a207a2cec2070b39174e1358a9d0b9254fa2a5c31d063609ac2e986430d4a33ac2a58ae1153a1b8c56e8d171129152e18d85d30d4a33ac35386f50d12190c191831d064e152c13e86e316fa340c5f68ce30436079c2fa81250d061dbc3c592bd186616a423e454b8636174c3528ceb21d60c7419385e71c9209ac2a58bec8bcf174c353831d0ff204d22e9c31d063609ac3788fbd246e33ac2e990e10ded174e18d86f1246e33ac7de8327063a0b2c2e986ed1bbe09ac38482050ed246dc09a8747096e1e0c2f38adf15362b7456a921515f5179e30d85e725351e0e8a38db70b75186e5f592911989179e34d85e70c362f7490a8cc28c37186c67645e799a2334c2f38cbc8e8f00dc11587468ed3054c01b8af50e8f162c94d470999d61bde5f68ae12522331a378c5d30de21bdc6ef831b0d9a16ec0b786f3864e42b46258e428de3174c193831b063a0b2c3768ddf0de628a43788e428de71fe48db46f191661fe44de46eda2da22a437686f12c8600dc8b390ad14511bc61e28a288ddb45b42ff95e10ac61aae1e285ba8ba70c6c18e85d319e222cc87094e28ba70c9c18d831d0ba633ac91b86050cce0b2c3558ae10d6305bc77846ab8c0a48dcaf085630d230f1451046679e86036c05b840f00424f2a2e9c2cb063a0c6c193855d0d361a445f68beb21c2161c8708be70bfe4eecaf0856316762f0c2e98bdf039e0b4424686668d2317d40f3832306360c9c3488809101e1c1c68b86828d231574875832704d6152e2a580a904950b2e18e831b064e011c0228049232a0b2c67588d1113a152c48742cb86460c74193869105961ac40c586ab125d1ac68ca82cb00be0184355892f21c21632355c30b115d0b2e8ca82cb0d621aac47483d711ad1ac64cf83d712c51aae10f85608d331a0c3b7912f10110b2e1439195009201140c586991346229c475869b03ce17d410f86830ede1db43c590b5059644b49fc81991de51a6618689ed061a087c34c85618d36079c2fa86830ede44bc2b04699a32a2222348c31d064e09ac34c8045008e1a4440888968d33226c0238327008a2042348d195008a011c4388811114915062a08cf1175a0c0c62c468f8a3e146c110423d8bae47d43b4823c8d073a74195465d923204da32dd219123a22ea323c13324fd18ee8708ba48c7300dc29c4635a9de4a02309c0370a61158eb4b8036814347c4278844f13f21a041d095430bfa51d41c880230b1a01b4050434f869e25745228a110316298c0c585bb0ac629444fd847321c2451c1418a310976119c363874714b917c61eb8a448bb314f434c91531069174618d8a208b97087c34c81e7108516ee18d834e85b331cc15c4109827a042416c459f8562046c01395548b3b1c746d94595975204cc5d74577896e29849788a5c8ac7197452c868f14f9151e351927b09be26a21e4cf4f1dba065479f43bb87920eec2e1400781920fb4003451989ae136c4be447b806e000426d84d712fa12dc13a86d109f658644fc85fd0a3219942a386af246a11ea28cca630c7236ba23dc6651946299c6d28c151012201c37f87c086e305bc7f68345ab1233ca134c7ff04d101c628d8036800309d401b800100e2146c18d8371068a28bc58b4345960e36ac5879403166501c600080370a3609d4930816f00e2)) (q (ReplayFast.packedGroup 6 0xce46a480ab24d610943b987070f92209c1f985970c2d064609182290d3e1b3413581911aba17242f78241042a06f409984dd09be07247e18b93061620420c8c69f04d619bc11e81910bde04cc10a4191850e1b246bc84672cba0644943423d850e19bc007821f06722ea413595f5109e1dc49358b8c8453062c1438c1317fe19bc0e6c00f167d048e13e827b044215e40c5812318262cfc62288248247062c13e827b044215042bc86c904d621c498089db0f3e048c19c8571039908162798740839b314c6ad8d7708de3652091c5711a8502360468123039a075635382cb06360c9c3668501042e05bc3aa878282470c740468339024600ec009826b050e304c6a4821f034b49ac0ea876c811b048c009803b050e0c740d2860b011a304c6be8dad2c8e081434e955722461e7c3c592a30452368c1ac939907363642114c28724ca4a8c0f08da30d4a15aa102c03b011a048c00982870fb2075685a955722590236193831d0596069404681cd8636004c0b785bb2192059404ec2271fd902362819147013a4e6410b82051fa221cc04641a5834a498418d832702de22020d2c2cb06360c9c0e68509006e14e40b781a5228e42342dd41a5863605bc193831d024600ec009826b2aae07546098287043e069489641d58b5222020e6c32706360c740e6831d1e860c9c46091670596085c18d85c4839b3d0c288850902de002c93093e50b1506963d0879f0ee21e2c9358d3d1a9a310409281a48247004c091830b29d1048e18e831b064e073419c8f4320063c540ca8122839b0c741939003039a470c7f081931f5a036c11480b6839b400ca8b8fe122ce2042091c16f1fc100ee0098323063a09ac091803b17a2327c5b2821f0cca0c2c2eb950123ea08f460f8847039a433c15b828111b1072648c910e8077048c00982cb06460c7418d83270076072464e8c97049604b41ba41c984fa09ec2bc822103aa29ec610950117a500ee091801305960c8c18e831b064e00ec19e8c9d04fa09ec11085830af229ec1c5830b0a221a7c8b685090d9a0e9481a83dd12ea0e7c1ec86bb03923d221eec26b08450e96135843d08450cf634f826b026649fc36086631f0a0e9201dc5110d3e048c00982cb06460c7418d832706723d0c19e8c9d07ba0f8426e93e3007603845a5848106162d92240d07f1e2a419c8018fe1084a051c6b6403b864e0c74191801302461a7c288833906360b2c19e8c9d07ba137426f803a867b0ce47a1827d04f615e42a3906d14f63e1419e43e1863a0ce47a183230a221a7c0918013064e18441ee84dd266e4f8c56388110b360c2c5b043dd84d649fc360866327ca0e945648bd319020f8461043a5a06a0c1c98685ef17810cf63689395067a0e2c185903487172d14a808b38867b2b245b383dd194a30848d18f008247048c1658327067a0274650408d811a0e9204ec5ff01390cf6193812307160cf4650442397a232646448b65183e31d410f83030ec9048e091838b83163282091cc9d00260b2c18e83270716048c65090e1228e1b245e88c9f193231d46448c7f043e14ec2e395e282470ce428181228717325c64e8013063a0c9c135838b0b32164c2cb85c708460ce42408bd9159a321465680ab24d659441f94481a1c23262211cc9d064e0c74009838b0b8e04cc21190e1090232a46418bd5159632447a180ab2371108e64e8327063a004c1c585cd16d10e2e64e826b0716108c6508481867204cc8708ca91596324425f900d035216ea211cc9d084643846418bd5159617ec05584251e89108e64e8bd9159a3214656821f0bde49ac89b86188717327c64e8bd104d617bc30a8821103a1f5436d8ac704d6120410f926b191e0ce463f40138636004c636433d8dc6190c355916c844315e411042158d82198c98641238266085a04ec6e32bc2190c2b1401385960c8c18e831b064e02740c5812300261fe419e8215272e04b47a1837509b2092c09a8cdf15ba2fa45bc8c31198604941888cae86eb3e1429c4215916608547a193e306ea0e2c5438b3b16ea52745b6438b86ea339c2e4838b18ba0c44b0488d317861db495d438ba06a41fc2128ad3211622a4408437595ba2fa45bc8c31291e330a10ac33919da1a7c1358214867b02740c584d484971364099421582661b04331867d067a0854570824b15390cf61358cd704962f7a10ac21517c2338c125c5ef2619085634e812508ce085467b8c2d19ea1b142e482830a763d4c4158817109a1e2438782c92a062e2a10ad2630fba1f643f686ff2bea2fb467d85ef2d61004e04e832324fe048c18e87f906360c9c135833d0572004c140856f19d608540998add17d2418c66f421583160ce4125880917da2fa45ef866f0429092e403880f0dfe1c1c1258bed17d257d45ef424b83ce092a19ec69f0d9a253a16cd2370c0a3f6a125c5f504961a0c10d8d1701562db2091c09d05960c8c18e832704fa09ec2bc81d50246088693f8eb302b226a20eac955006e3e144c14123859602742bc91cd06360c9c18e83230ae233ac875827b04fa062c36682d90b06048c6ef81d504420ce477c833b067a0dba110c221178630b46148c2703ce049425c8f9a824709f404e82cb064626a434f86c1064e3e3404e831b063a15c467585ff0d9a048c1ba91670de628821bac26b06720e2c1ba8ab48717) (ReplayFast.packedGroup 6 0x8f682f851f20b908a61e5946c81732a8c97f4067834602e47bc8f7b00ce4da44768f3680cf41740d180b91ef60aac05c8fa303463de47bd905f11da3d8407790530482535c82c8229047a416c9d08067052e0a942389018847b057c28d86bf29c908a612081a301723dec7bc8fa320be535c82c8089047a08a407793270e561d3c0d885110a26416c0af86bf1fea56ac82b945720a9098e1d583b126124152120c0b903463dec1658263209a068c05c8f791ef60b2c7d1905f29ae41641208089047a011401f82290a26416ca258f61155a414c6c9872f265e45c480c93cd1a350b2e01682aba6d23ae2131c0b91f46417c0d18f7b1ef2022411e8229209a535c82c8241007e342c80c8def1d3e346a120c38306f60dfc82d905720aa04162078497230102e682f80b90346481c19541039ee2130c81340f9880a14741c6888a8173090482d82290346009c00f80ed01f204044a28fd3032a3c2c11e80b908221014207905920ae144c0218103276604d47b0905b1c6e01cc03580b704ca098c68d943512124e82081d05b07060f9c07c8f6101da009c71b8483095213fca12891927024e846c784350cfa59ba05cc1011fa6065478581a301f225147b08105020603b400f80270482416c0238e37017201bc03580dd20b2144c1c18135090612a4a12905d274200dc1a98c6325350906454905e847b030406980b9080a4162114c13b02823e8c6ef8f60844303bc99782a3257d086633a8f7c842b09bc88b41d594761b8a0d3c60722b2170c1059074834b06d40d9807682a318a429c40a3814600740d284d91462062c27d81511d5604cc22b81d507ea029c6ef8e8082a31114b2240a3834a3aac0d284d90c72069c27f81a50b0615c42bc964309b2072c20f84570a3a5abc88c8151111a3be41ac833b18ca086405182151b4a36c46ce8d4b0be617543bf4215842a350436c8d42842b0e642fb83f10f8a1f2489787130caa3652051cd5b1ac634dc34980a283ab069426c85830d46115c3fb8585133600742bc83570ae2075410a91032b65085677c8161041354ec1b741d5834a115c2c2899b0c3a188c00e81cb15f20bb41b48ab90e8105460d3851d034a16144cd84d90b06115c30e862309fe00742bc8357039605440a68a032b6629141b48e80834f069475581a509b2085a0d2c01d1296590c2bc898d0ae225e44bd885512bd060e2ef8601130e22fa00ec01d0306113ca5781a5118a04ca0d2c01d0366037c2c185852891060e00e85850b06138c26c8183286642842754183834e00742c2858309c63cd426c844f22ee143c4ab804b212905160238ef0803b52bc35681a5034e051475585790d5a52bc22781a5034e051400e9475064e45e20a2c44f026614dc9398885089e01147358047028a45dc1d586110a22143c46684830305069e2ff800f13f106962bc83a10ae2072c25b84d90d7214a43aa851b22da14fc8a894af223215e42b882ab034a21f44448877112618fc24441838306134c73e41a5911e21f4444888710f621dc33685d88267082429c412d892a124c235846d0922195c26e84df1f86136424183e7082616b42e0839f215e2424279909720ba424c8488fb91f62423c06a893300661edc3dd8bb9025a07dc02b8139027a3dfc83782e72a6504b626f84dd008a3cd4836922d1da20364919809e8247183c30491148077147c8b4914d1e9a13da009c501042d003e18d800f12b2048c007803b00260b2c191831d064e04b4099803706e904ce0c584e3026613844be8b0b15222c04596830b2b0104b6091800f0076004c1658323063a0c6c19381a51eb2435409690c4834b062c34f8f850d8249fc33e8c5d206a1dea096c18b050e09ac13e827b0af2088462e8a810f42461c3b388530b7204b45939601174904b68c78a952d162af2091c00f0076004c1658323063a0c6c193826b025a09f413d964312b2062c110906d18ba15c47c29035024504b6007803b00260b2c18e831b064e09ac09681d50a0248dc10b8b1b09b22a6c0d2887106162a2c1eb8a92834b2ca41eb8afe825b0c7445987f90672003c009831b064e4f8c096818b034e2bec2779035061216ea096c31d001e004c01d8287163604b4540918710a63612091c123151e2c920c8cf0705863baa096c30d061626c2091caa710e22c82007c32706360c7419182cb002600ec04681230316003c6098c09025a06441ba813309c613844be8c0e83231364114400f864e0c6c18e83230596004c01d808d0246062c1438191034a09d46ab866f001e2e8a0d2c69f1b224e5c01b969709b218141f441918026087c193831b063a0c8c165803b011a048c0c5828704d606446c89397034a35220c8c32706360c7419182cb002600ec04681230dd209ac0c88215096e04cc11e824109c613844be8d450b2a0c2c4ed42418a1253ac6c6423da72e355c6b98d8d0cde58443ef85790a76362a10ac3270596004c01d808d06360c74191812303221a7c93f86c10cfa08549cb8d571ae6313c6c596110d3a0c1c2af4215811a0c8c93f803b00260c74193826b06ea08520c8c26b0672064493f82150453140429942159a7e313c18389da832309ac26c8d3f2b92276a091c123045206440c5869f0d9236a46b082151afa04cc34e930724c649fc36087d918b219f44158d9a842b17bc10f818b04d6))) (q (q (ReplayFast.packedGroup 6 0x16dc2d780dd0f1900464ba843d03060da40084017802e0e2a1b2c01706c901c600b8070842f005c10b4133802e04ca0d2c0170349098e00b8262886b005c309442f802e1a3a009c0170025109e00b847a884b005c2a34289802e0a22211c0170a31000600b8000806f005c01b4275802e09d220ec0171e75105e00b8ba68827005c2ba4411802e41b2206c0170af50fd600b844c87e7005c5c443f1802e11021f4c0171d550f8600b910287bb005c4d543c9802e26a21d9c01713410eb600b899a874f005ca414039802e00e21d2c01722e90e8600b8992867f005c4c44215802e0cfa0f4c01712a904b600b897e81c7005c4be402b802e00aa03bc01700ed017600b888c80b73edc7c885131f69011e2e68214808b1434256401b88a23d8a00cc5ed03d1005e45188cd00ba016c00b81b701c5005e096801b0a3e006400b8045008e05b4465401b802e00640b6801a873f148c294909e873717fc2e1437387ce118219bd0410586419a134c24500cd098613780668417180c13441a78e6a1d749a0812a82e341ac1f69068828b22b4286401b808a011c00d8fbb03323fb2096c8cd01c701140a240b38d52181c8ac957d04160e5c07184db0166110403b90b10826036c2da40e381c612d40a994e50c0e456410580e3096a054c35d812d02e216cc0a1412d882616f44c240e3872e456410586a90c0e55f40d394e500ee15c42b786bf092a197c32b864907ce120c096843f02e25304071921306e643fc27988c1056e262c60d41a7892a192430381a708264a542d68260834f266432481a72472188c130d1e30f39069e32b91590c0e558c700839f0bc610742e18261034d04b6324812d082902ce1cb915904161aa4303957d09b247b426d92b7088201dc2098415066e16b405989070e3a19242ad438b837a265431b42f3843a0c2c7ea82f286eb123452b436f968a0c2c6114369a7b2105a1b2c51f00e10d5e1ea8ea086a7051c0688e748007000c778433b81b259e215fcfab03264002131c6cb0bba0e9a12fc00b1bbe0f220e4c31b044e05bc2e241438392127c9304109821a3d6a030c28b1bf9017e0a7804b9bbe04bc14782b8809314e429a868528e1006e462801b1e1e012477f8e711e2a061c1918067046a219a024c01b064a3c3a00dc01b24e63b7c0238eeb009601240c88ebf027a3c1c0fe8af68037006c02f829700c20a5c084404b80ba0064025829727b6012c14b801b00be0a8c030c1d71e05012e0238eeb00963c6479084871e3a120c0248f0700ba01840a1825f0f2e095c35684ed0a363c7a12fc04b1e323c6c1bd8049008e06444318eeb1e42121c78e8f0703fa04f49eb88e722e23bfc2918921084e10cc217891712523fbc4894143808e3bac0258f191e42121c78e848300ba018429084e68213017400c93dc81730e0c0a5870c813f1014b2c94f680cf019c7fc81431f46027c08480b91f123f4c192904d027a417c06c803f1c6e45a4b3c95cf26d209048298f6120b63ae482c845d070648f468d8e9f113102e682f905d0172019c7fc8143013e05bc27b84f50636062c8ec850b16ae230a05cd05d00ce3fe40a18fa3013e5234223925f2a12120c24b84a50942414c192905b017241340f6813f1ec240dc68d82a105862bdc75f4109a0a6027c0338ff902123d847568eb904be59e40c094bf1fa5097e04f80671ff204247b08ead1d7259e406c8f0b00f60cec82d815523aa41641c1802d02863e8c09f89c51eaa150c12f82b11a3606fc1a987231772098ca4a425f80ce3fe404f815524be2ff2084c0671ff2027c19d905b02863e8c82981091d7206244e2825f05420c94826425f821626d498b91bd097e272a084c0671ff2027c75d904d20a60a8406f810b02120ad44da91bf02fe3f4a084c0671ff2027c75d904d02863e8c19d905b20a6042416190371c6e0afc38e911b0ace0c6418e825f0d8244cc0bf905d1fa62404a364109854203bc09381090e6e123458f435380f650e44959057048607d219dc0671ff2027c71b815d036e45a406f8eb911623d8419d818920a50cee0338ff902863e8c0ae809f22d213bc0db80df1d72036478591d520b20cec82690531eaa0a846c989af1cda40dc45a89c88677019c1928ff8855744aca0d40678556019c4e142ab86760aac75c433b86763f4c0bd9052867b1594206933e8677168c7b0818520a50b9e395874f1d850b2e09d92fa8557061c8294241880a222a0a1c09f028641640738936847b1a8c36090a5105d050ea518fd31bbe3d840a781a3013e414c3fd904d028622ac39487b5025e4b7c012848320be129c24d905720b6010c1be925f036e45a406080d9047a48f41b2947f1a3508f61f38cb320be525c2539108813f4174173809f1f46011c25b8241006d027e82e809f20b2147482f409f8556027c11e905d24e600da155c2cb20b9027e11e8ff901a6417409d80670a2238d47198f6101de0aac75c8f37035a436c3a6874f0ea61c8439a8bb90e561ee49fa941b021e119c34e8283285219dc38a8817103e1f4c19d8f0b008a00dc25b847906fe0ec404f850708721734aba433ba92a24aca2a807b075a0ecc76a80968557417415582e7a0b60b2e28d905e85573d8411e8ff901a6019c82e84b707064da401b8f0b0096415c6598a2c854b01d40fb836d065a386a120c51f20bd) (ReplayFast.packedGroup 6 0x25c1d582331c02592487f444580f6024c033814701a206ac056874f048609145dc9041012e1c741194441a1c213f2214c0d3018a422483f94131e290ffe0859067052e43a40868243028e4f3482082c303fa1d7c3a8913f01a2031482991c31e290ece83381fd132241021d7c04327ae38e483d438b9c96033c061907f0713090478a43698712148c24b8914851f0a3c15b43678aa621021a7c37d070241ec19a907683f340940fc904086933d7c98e434185c2362415b432f865e0de41a542a787564c22151c04306fa0d4a096c20d02590a06292824084bb139c35184ee84971d4cb3841c5866a0ffc9ab947b0ad207142d585c2848f081c0964215977645f4a7b8405079a247a0f1c56f14e5013e62584031aa1001601f820105462a24087804f0e5e0014b1b41dd9d1a39c40cb8ea88313294453186650dae211c8678189142649bc4ef4189909a1f5433281e282ff14ac01b401d803a2c8c4fc4133a5d2502409940bf83aa0d94af0404786d2257405f818b008e4a5c8a390e12322298a05fc473017e43842f586110632092c9f083af16263264605885d04de086c41e86352b8a1dc41238d951a82391c6ba40478a2205fc023848d0632438405f847304960e2c8ce8c50808f0c640c58473017e17ac0c486eb10ba30440238baa8313062cb30847282ff0c6405f818b02fe06241918f1100cd06260c5817f21c2366405f831908e6597c42e91831822327c4048da110b61f6c58c92631af61aa44928465037a0a2c1d9867310be1c143d985110c22249c15b810b0b464c8c38e847f2a1a10a4039806b22b20d0410a85e5180105fe23980bf27c2596c42d40bf831607748a3929b04ba0774239818b017e369c18c8369098619a43458c0f0bf24eb437540bfa28e062c36586e32776190c113831911720624113817f054e50249ff80be83134bd40bfd08b1f0205fc0c281891fda4044a4f8ed284bb0da4239818b03ba451c523831913da17e4531868b2ca61baa0eec281069e11041b281dd016600dc2958a6103661b8c923864b064e46dc72f41dd869e11041b2895d087e4384a8681dd05021134371864b25660da418c86e30c96438432483672a32190c12e8461021a11445d28f731dba0d245c043678bba062c36593d30c021114483827b13020d9c2c644618dc6190c3248b4f22a21dd429481b3036a09ec4bb84aa889b11347298c5488a30c3c7b6444d972a311c6b3830f039e408a220c95d2bc21e1c9ff951f1e5629821a7d50d09ea196c0c58e1714c2089c84f4281850257849dd86e31c2e10fc1b2864b069e4acc21ed08b1f020624769428183160a0427a893b2d010a060c590e112ba11042d786452a1a0774239834f05021e1ca8f8f2a8503369c34586c706ca10f41408d791b2e348404684bb22e510f62d7831925660c048a881632782068c295832724ce10f2220d0e12a1a25740ee8fbf215e1b9c1b2834f0c964acc21f9151064e1dd45d4443fa5d2502401b443d8eea2e3c54894a1168110a66c78b1914c630dc691424b849611ca1d7c18b17562e945d4824ba7c22174387938725e2092c24683688497451c125956921bd0e2e9f0885d0e1e438460f8c991c7a2d921bad29b06ea290a153c4b3113e427213acd6507fa230a130c50b0a1a129cb1a424d81fa0472052cb6f16c60edc5cb408d86d202946b08ccd2a1e0234844424b814a3584644824b0ffa2e4c2eb83692b823332125c369014a0ebc666828704c2358c18e9397253249fc5ff8af91a6e353c125824d1aba15c46ad426186d202941c58ccc814b023490c8d5906d233342d08c432a462e4a046c36904ea062c04680a51ac5023613a818b1abe0da466690e11ab232245c9808d27760a9c621408d972609d46ae818b063a2be4046826117fd09d627b8369085210f46b180a5087a358c6b08369199a09d41f48c89148a357457c8697050e0c345e5443d9ac20da421e8d5f04ea1a7c294927b075e322221ec369199a19946448825172510a60c58a4509e20da46668365087a4eec621830515f205bc214443da1c234445228369199a2e4c1848095143e3b121b4c369148910e620b87fe86d30c645ff83690636062c6448d630d2e17e421c8b9286d30da44ae831b1ac60c645ff8d5f1ac21ff4b26885917261bfc664436986d20c6c6b1436998860c645ff85f906d2062c6b083130ce22e4c2eb843d24610da618c8bff0bf2310c6af843f1ac20da45c9443f9abe310c21f8d5d11ee322221fd0e118861b8caf0864b087e089c845830f172510fe6ac950d188613c40ee8d1117264acc7e0443d8d2e322221ccd6109ca29121d7cccd1ac2310c33883071e4a2e4a1c5c2f11ac232240528b93061629a41d7866d0af23562059c38b01660dae18d8a6681670dac05984390d16291433484b70d5e20ec41c86ff2146487451896192c9a27b2059c0b314c910e626c80b306d61a2c5228669096e1abc5328a6110761bfc34640b389b2438421c95e10b0e10e41c5895d21c21b9ca8681dd08e613646dd831913da270c2d386e50c86451c3c3951f02c6578426b80b32796125c21e81a3064e52843ba89d6887b538c996832a88730e2c870847309b6135c26c85270a52298c2bb80e30bba51348d240b389fe02ca1c5c36b2ad629121b5c4d914c50da6335868b199d02ce1b580b28307)) (q (ReplayFast.packedGroup 6 0x547d6819321121d5c762807d002e3dbc09c83af09064354259871701320eac27e93b92055010e7f080171ede010c751409fabd6027a07fc0ff1d89027e04f8483002a3eb400b8f6f01de04e407281290e6a1d3480180ff25c63b1207fd4c72111039600a881129ae422a04fc01701ca01bc07f809f211503fe1c9818b26710396af5801a813f400c22294d7002a20441c98fad002e3dbc07781391ffa44fc739809ba0ce00547d680171ede03bca35913f21d20ffc3a6873528360b0c4b7406f89ee4222014c2e70221005e08f801720fe039c07f9088802f005c08f80151f5a027c7f081210182039406c80df00ce3c547628199005a0cbc842813f070607e41f383ed20f6460483b80290e6e1cec5dc872727fa026c1368dbc8053005c04f8fe10242030408f80e500ce036478a80df1d8a00b41979085070607e41f3806f07da41ec1b68029002a3eb40cc806d01ee018c1298dbd22f6090c0f6904084a7047c09080df1d8a005c04f8fe10182039403380d91e2a00b41979085070607e41f383ed20f6460483b83b100de0db4196908b002a3eb40cc87250f5601a419b84b9162107e600a8fad033203dc97c87250e72536c98f81fb20f607c687b90408243422408f80ffacee422a04fd089023e005ca46908a802f047ca79908b023e0cdc7f080ff20f6129425080151f5a03dc00b907704ba42141c08483023e05547258121013e06f45d980630ed6409439d82ad20ce4cbc060967881ff005412e835911860dca02bc0e72c0d005e08f8e4b002e0e3c844802782aa14a41294017a116047c19b802705663b146ab80172b1a047a00bd08520fe0e0c00b402785663b1401680151f5a421409f8483023e055401f8e4b29e63f8407b80570a22130400b80e7071a01dc1c581f70dfa1cd403181990711005e28880151f5a047ca798fe101ee00b4842813f090600fc725907f019e4d6c0138025003e03fca0480170d52027c031873b22e207dc04981f1056207e204fc11f002a3eb40cc967901b23c5202bc11f29e63f841598ec5002a3eb4842848306ae066478a8337023e0a0401680151f5a04fc01f8347064e0c943f5809f08ba024c02b42819c960ddc1c1828120fd0d5e08f8b11066f147c84442b3823e0d5c844411fa116047c0cdc3652111047e19b8fe103360cbc842908b200600547d68e4b2112296c81a87571d8a0ebc241848706ea41eca6e83fd070e1a841b682b30d82009c0de811e875f1ebc39b8bb90fa20eac27a4337866e0eba1d9c353037a4ffa19bc32f006e0054845832f0a72535c40889c303370cbc842908b200600547d6803f066e54a483383b30a2201c429c91fb29ae471440883cb20ee00cc1c094cd0336019a1d9c337075f4ffc0de8373a1120d4e96a84f6866f0cbc7f08b4b21121d5c8019089006e00547d68193206a2c42197d08b065e146c844432f82b21b0c12ed08b1c9612643aa425384ba1d52119c34100ed053e00a8fad28e243dc19b40bb81a602ec83f40f9819610a476240d18a4e422205dc0cb018a02ec7628f15087649da05dce4b01a2032c06290531d8a3c5493b80bb077e0f441294015802a422a028cef51fc1010e3ab8ef4807314a484440159152014400a80391d8a03341939052802b0054762803980a203e4844401586a6419c842814b06e60cbc7f08051029e005483d84a70466525c9e7802701da3dbc98d907f00720d241d89077075e024ca0b4039805a419c842814b2b5a0ebc71c809328ce3c5438583ab299100561b98fe100fa00b41a99067210a052c197804306fa00e44a891710e321cbc04c83ab0766377c7b795ad002a4c2481243b386a6419c842814b06fa00b4021803922e21cbc1b98fe1263a377c7b7403986e63f8403e832f06a6419c028814f0406377c049905301e200e483f4373a94601421a9c32500a10cbe0288ddf1ede3f847518ef501f3037c49a40f1a0ee56b438f405180a24ecc07c805122ce400c0788511115240d48448e4b1fc2065478a8215065503e61b989c281e322a41b9844c8127419c100832e80a3400c22283730906126c25384a9210a41ec0a4804306fa377c7b7802f08a2419c0788ec501260d4c829908901f20ecc028871087671184ad6432f8766409207ccf6f210a0df472583ab01f256b41e383d3078241fc3e58f1504a6224207cc1490816133a049d08506fa010c7258511206a422404982150d6a3c541d583c7292a41dcad687190f560cba049d003210a422481a90671ede052472580670126080c69d80f929ae1cbcad6931d1fc103c622890671bbe3dbc017849b210a129c83d837d0086400c0a484a9088a0dcc0788511206a4fbc8448f15079e531c7f081951fc61ad482940f19ede42141be8483211203c4ad683d508c329b401b929a81e3509407680f125963f82228c49b06e6400c228903524123f844e18195240e3c5400f948688a30dcc24d844da11200dc52d444581a6032c062907f1d8a4fbc78a43739bbe36d489d89ba85471ab414b822684670e0c1a7931b20fd024e78a900320ce019c22281951022422c7f0809320820914080942b210a00b478a93d70406400c0a380d1236e39ec039806b20f60df415191f710d2144481a861106e5024e080942b210a400c033807b012600b410180d1236e39ec83d895105461c642889035292a) (q (ReplayFast.packedGroup 6 0x568483382030c52414a021c03d004601bc2888039210a00547d680171ede03bc09c803f06fa121c845805100e201a4073804320ee026c02b83ab083648043d682970fca089c35684d0813700547d680171ede03bc09c935d0756581a034c0171ede00547d688110036393a028c41f0072421400b8f6f2b5a11d484483c708820a6a01ec0231e2a01bc2888039210a00547d680171ede04e41f3806900a241ec24391491022066484580e71fc2026cad6838d008608a48448ec5023e00f204dc023002a00e48428fad00a241ec24383e71e2a005c7b7806922922044073908b00de14440778139007e01c4021907712661edc3da872b0fc6044408982a309a101c60178d6b0d5a026a034c039210a0df483d805187fa422a011c0232115010e1c680ba804701bc2888039210a392c01183770706090483f402380de00e4021907b00a241fc81a8023088e4f02011c0d91fc2008c1f393691d8a01a41c8806900de00e484280171ede00547d680bb01de04e4017803f02fa01f4a0b8071065a1312011c0d90072421400a8fad002e3dbcae39315004601e47628ef501e20e4403880bb83ee024c0ad807680e300bca6d948480a3144472583950481010e03785110072005c7b780151f5a103c021805100e2400c81a94d701ba0e1c22d90891fc20f1c0c995ad1c9d01c6037840f0a22392c06c94911916571ca118ec525b63f840458071070e0902038ce4b20fe422403481230b860f4c2a8835080d300e400a8fad002e3dbc09c90772b5a0ec41a440518086103c2888039210a00547d680171ede03bc09c8483097238e483b81110e5e1c6c3d8805120fe40d4a4895c71d8a01e4a31405181ba0e1c200845b065a0eac03440438072010c028903480df00e48428017002a3eb405d806f2116121c83d807101aa014600b8f6f2922322c0284043a9ae010a038c0bb00de120c00a908b00e23c547d68017021e06647f0948d01c9043e00b80bb211601c4588810586ca3a8c072d49f1e5501c600b801510223d8c0388b1080df02ec01c9085002a3eb400b8f6f01de034403780e51ad204141928810820b005c094936921160364795851f2b41039605d80d10072421400a8fad002e3dbc077908901ca2d4c082848c81cb0054072812910210396844908b0a3e047a037c0bb01a200e484280151f5a005c7b78139005e00fc07287110fd201bc24640e5a0ce00e484280151f5a005c7b78139012641dcad684cf0fc61f9439a872b1d7e0b3c9b340d18072421400a8fad002e3dbc077813900aa0e0c1c0837d069e41fc83b907b0036105c83380d102561cf439b87630e56039487490ef098e0b6a072d43b1dce0f1c79540d1802a3eb472582c3038a410205dd089017622dc52d40bb80721132037c19b211500e600a8fad002e3dbc09c806f0a2200e480180bb01ca034409081ad0e9a1d3c39a872b1046506c0878483059e51c4833412180de00e400b8f63020b0d9484540d180de00e480180bb0a2200547d680171ede04e4017803f020a3c54068801b20fe04843268751035d0346072806f0072400c05d8511002a3eb400b8f6f027200bc01f80d129110416037810501a30484068907e824303940378039200602ec28880151f5a005c7b7813906f60dfc83d9077066a04840d6874d0e6a208ca0d8483029d048601c80170386510c7b1410581ca01bc01c90030176144400a8fad002e3dbc09c802f007e04a4a4440e580de00e480180bb0a2200547d680171ede04e4017803f1022064c0948fe12386019c0908def0072400c00a8fad03263f84072907f211620441bd837f20f6041483b412183f607fc8208e9f204900e601c806f80de422a04fc2c303e101be037908902de011c27b406f80de027c83f80151f5a005c7b78fe10242400c0698e2882433f84090806f013e41fc00b8f6f02ba04b44e195971de904b600a8fad002e3dbc0778139007e066478a8df925b60c9c1928ec51dea103c0339067019e41ec10194d4824300547d6812d02ba04842238fe1033205da090c121138505de3208f14824304b400b8f6f02423f847518ef501be59fa090c12d02ba027c83f81b701b205dc0908f14825b01bc04f907f002a3eb400b8f6f2006034c7148fe1025a3c54408812102ef05bc18f850a825b00547d680171ede400c069824301de04e401f812902221cbc39587790e9e06c412c826500ce41040fd8bb7086209ca094c01701ab4da40e1409b805e505c8b882270e5e5202037c0151f5a026c037900303263f84408809f26d2422427b835321c213d4402914d0dbe1fccaa0959b23dd01be5ab818b00dd026e1cb809f20fe00547d680171ede03bc09c809b02ba245427784830d5a04a439e873b0ec61afc83380d504ae4104123806704060b7a06ac297002a3eb400b8f6f027200fc83390e9025a019c06a8203292611c483b4121802a3eb400b8f6f01de04e42418497025241ec39d800786f6001a04dc01701363d8c845811f86a613dc0de867b044d026e08f8fe1013e41fc80180d321120d4c27b914f02be026a08fd003002e3dbc0bb809f20fe034c00a8fad01de04e408f848321da04a208fd003002e3dbc0bb809f20fe034c00a8fad1ffa254c00a8fad2006005c7b7907f01a6419c16190410b620a5c9e690e8813f027caf59002813f027c02180f91fc2) (ReplayFast.packedGroup 6 0x308c0adc305089505460b2830d23ba4bbc2e78c82821304e410f80bb07d217fc2bc869f0022062c0848acd15862b2c33685df0b9e18ac07395cf138649ec26682851565042609c821f0af2062c143810915de2bac33685cf099a270a084c0bb07d2087c192869f0bfe15e418e80110316177c31585712bfa039cae789c32cf249ec5bb866302a22c145958abd03ce0c140844151850e13342e78b1282730c74552831d17e604e414380bb07d20c940d1869f0bfe0c6c2bc831d0022062c30885df0c5615c42c285832bfa039c4cb95cf13da49ec0b289ef05ea3e7c3d187430e92063c0ce80cd00f64e547ca8ae9285e1ddc1394139863a2f4205dc0bb027215e418d8ce918da062c678831d17c60d740a7c57120e502ee18d8011031602ec1d1854082730c6c00883a30316150205dc0bb0d3e45b42bc831d031604e40a78d25182635f46cd8ca12602141428087a11a92364404687bf173d053e04680bb0af20ee409c869f22da0c7433786d5109e211c3df90cf029e301460585050a022fe460483b517e5053e05d857907720044a8093010746307a09cc13902a2056c1438633063a02ec09c814f0baa1b544238bd1219e0bdc508415b827202ec34f8579063a05441dc815b181619b40e6415b843e236449e879f0cda122c64c4151863a062c6098ca10316172c2b88da2829f31d45f985cb0ae2347a09cc0bb063615e418e818b02722b1c56b8287029e2bbc54f8aeb0cda29aa0a7c18b16360c742bc831b02722b1c56b8287029e19b4589414f8baa24f410f8aa482730c6c008818b0746317201ac13915422bf456a8035160904e609c8b2715de33c45578e592bbe4c0209cc66f02722bac5548adb0baa0a6209cc66f1a6a173c54f829915a102ee00885ff0bbe18ac229858300bb0174195403d863600f2008c00f0021024e07789ac80230044193827d04f6024c89e40b5816a02ea096c51d042904ae3649250825323848e740438086485a091c9671741048635382d882270d9427b411186ca13e2087c5bf030503fe0c982ca81f3149c0bf40f1860a063206ec68521e103660c88f0e81ab15e47594011864e09f413d80930022486a049c1e9006e0542008c32304fa09ec2088629084a028c0c583270022162c809823d1aae432c4fe8b5e802309f431283c90c3e072c00888310cc209f413d8411079252ac008881b2a6a18940e5861f04f21e34314864f01460c042e08260802309ec13e8411039609e41e485710b0615e421280a303160c9c25381610412129c312861f0f1a10241908c3d05fe024c00884f7040a3a5c4e140c381aa1b440618311060e2d7206acb6918e20c0c61140d1a40a597a067cacd15820c2c54240c386de307205dca0914360c2c4e840b5816a0c344b640b596ba0c54638409f97b63fb204dcf7721fd024e91f83da80e305bc751406f8a820052034c96b13a64fc2028d25b1529010e021830d06122ef2021cb79062a33fa01ec6d118ba005201dcd331635005e9b48feb002e3a5a011c4071496060c1fd40179d26005cae3801f26b5005e06c83251d2605546ef80172cf200ec021802300a2149427f8503081e00f42439409056e01a418c8dc080d30c8410880b5074a526465c8d1480a303647498155064a59e429783f104220adca044043807603640aa9679064a148c296940900860ada027d63319d9010e1cb8211134900ee01d864b0ca6242a01ed07903023b2201dcdc30302391201cd62716e500a626c884a80473b340c09080802f005c744401b872e0d0a00bc1811f51005600a801701f2400a00bc0151c96005c78a80c90186031c83f8ec520a6422c2929089189618840274017a6d2005476280cf20fe392c84584050a4a45a4445401580de00e400d903525ba005c01c80292b5a01bc84284b9003641fc8458383211240d40118f15002a3eb47b780ef027200bc01f82cd01261bf439a8063033200ec7f0402980724214037801b20fe422c1c18511002a3eb400b8f6f01de04e401f80290906121c25f907b007a04440898297044e01448338043013e1e6a028c06f0072006c1929034808700e400b82cd03fa43a43278837208100f601c9085002a3eb4014848720f6120c00d907f21160e0c00b8f6f027200bc01f8e4b0e5e45c401e9067044207f410190252082414c0df856903ea0cf41b38589049e170a01ec0151f5a00fc00b8f6f005e04e401c9085003641fc1c1872f22e200a4243907b090601bc81a832900ce07ec0f8402980724214037801b20fe422c1c190350a2200547d680171ede03bc09c803f00e200a439487330e6a1fac75f84d105a64b72014c0151f5a00fc00b8f6f027203bc01c908500de144400d907f0706422c03890350222044c14b82270d5a13443f187351d7e0b3c96e401ba116008c0378511002a3eb400b8f6f01de04e4028803d2006204400d8028807b01bc288803d00a2010c83d83870072421400a8fad002e3dbc0778139007e392c0738ee908b60eac0348483097a46041b694dd21fa41dc19685fd054a0d2c03b87a902b61ccc089829715b243a2034c04320f60e1c01e806f0a22039c22d83ab00a2008c78a80151f5a005c7b780ef027201a4727811103321cbc7f0871b292a03fa034c06f0a22010c83d8ee901ce014401c9085002a3eb400b8f6f01de04e401f80d100e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3762024cf2d032e3b6a00ec003072e00ec14580310ffe0c042da93bb037a1b3ca2582b902be51c4a728685093a01246a98c192412055c18c91f9084e13ec00e88c1027102463288f328107162c0414003821e4eec01886cf0116377c048815902fa296c4e181170b1613f41d988810bbe000a048c323021e0a2c15b809126460c0208bd27114b5043e14583230571024620e81c0810723045884033830e4042018c03300620c6c0de8353243500ce018831b008a00cc14584550512085c15b8211034901160ed850a80630c6c01884570892114c9dd850d0f3900c6145803106020114170834129e6249a022c091051600c418091b700660eb403b838708860112018c091051608940878031083a0764041410f851602441ca810f01ce0c946ec8076821f0a2c048810f06820eb2087c28b012206f419f83950d52043c0368116821f16dc3678a39051616bc1ca81bd04461b8c17f810f033a0fd419594410246167c15e4123856220044e184fd2225045e145823301230244111810f00660bfc1718927029a055419581232011024614583010d9e0b8c4938155065625041718927022e02420cec19d05d2249c0aa803a833b0f24073803a80670a2c01990bf051600cc15c815f057a083c1ee403382b200cc1ee828b26e20d020abd64309dd00ce9b8803a8063084c3be4027805a00bc0138e8521ae00cc0178031004e3d5c98490d680670f547bf402782ae009c0ce8033037a0d4c52d832723f500ce018802d033a3ac401984711d8d06760df8157004e00c4019819d205255141ea9030833b06f407094cd055e48fcaa280150602476451141578062055c0ce81c3056200549918fcb14b605ec7568ff08387067487c90cb064a2c449b48ef0833b00b40188eb105624faa013c02d0066070c763819d004e11c20e1c027037f2c449b48ead2196168c778419d804e00b40188eb121963e5c5888ead26d23fc40cb8f02804f067401680331d8e0cac013929b250a4a244b993cf1c762c320cecead065505e646a8bfa82e71b341cd408b8246022c19383df01c705641cb80e28247022c13d8011064e048c1e285390c4e113ca6f8621075a06740b9811702f1067619383de82f33a5c4b3866082e70c9c0088123078a022c29c844f29be4ffc74b4123a13e022e091808b064e00440ce915082470c9c008819d299a0b1c045c08b02e60c9c9748037162200440ce858b064e00440ce81230eae3b4c7f68179202105ce9dd808b09ee0c9c01b842300022c6a091c96701160c9ca2580371622512c07d8327002206742c586270c4200dc091894102e60ef4a8683a904c613e2091c2ff0245022e1938011033a09e413e808b1bbe11f2045c08b035f0c9c7b5408b864e00440ce808b0016377c1938db4811706bc13c827d016e3d0c010801f0116098c27b41af864e00440ce827904fa00dc21181af037e002c6fc80b7249220020dfc27d1bbe54bca3e8e42835f0c9c01b8011033a5334a259150833b0d941e241738b1605cc4a0419ba4d20c5a0c8c927031f0a844fd418d8a46427a0c1c047011a14bcad992192b320f2c0b78e9281470fa405182ed05d60eb4a38817d806e14e2013c38f1b8e009c7684161801e22fa0a8c0b30a6504e62a48138829f06cc0da840c82732c6c8708b1280730eac01c81a3021316840848dbf1d2d0426a8f90ac817b16849748538807302f408480951fd6011c01c4109a01e168497f8cd5017b0eac47e900e817702f4300878c807b0b94008832b12ca0fa401a82430642249c1458155060247543ff403b80220e8a01ac18b063a15e418d80bb03460fa42b8803d006a00ec510831b0ae2062c18e85790176068c1f4803d006a00ec67883ab25c22dcc18a809509f23b0201dc03b021227b40b2830d1c3a2ce45d284c9251504260848f47142205dc412866d14dd042653d8ba50cda48944e8817713c500ee084814f007604e45b4414f943605dc53a413980760a54653410993da305c14a8b42807705dc6d140358ae20c6c18e818b021200d45668aaf165600ec4714035958e04244e1830d007a0eac18e831b0af2062c01a4109807a270c18d8579063a062c5f18cf115822b6c2ea814f0cda201c37f8c350da900f605d83e90bfe0c6c34f801103160424678813915a2177c31580e72b9e49ec01e4139817604e418d818b021233c418e8be307d21a7c8b685ff0022072c0a88c67117e0f642ef8c690c5602ac07395cf2cf249ec6358c1d021a0c4c76b41518636062c0848cf1063a2f8c2bc8571029e33ac403880d101e17d40f386ff0f921c1c09c8151196e19b46648b6a82a30c6c0c5810919e20c745f180bb07d21a7c2ff8579002222fc2ef862b083e039cae7927b02a233042a0918e82a302ac89241398ba2042605d83e903461a7c2ff831b0af200440c58139021205440b088bf0bbe18ac2b880e72b9e49ec0bb817d02ca448c3d1874921c634a469c844b187d05de143821f02ed05f65378a75229628020b0c151050e042409c821f0af2062c2b88161146a05de2fa81e71012238c3c7880f0332592a0b0c287043e05944718d31281634aa0a8c109027215e40c5815118f631dc33685cf244a282a0a8c0bb07d20c940d1869f0bfe15e4008818b117e177c31580e72b9e49ec5bb866302a2285450d914b13e105460b28151191a) (ReplayFast.packedGroup 6 0x462c42c90b50dfe49bc2bc8ba5207e2762102c205138502760fe809c84c3001c113425d837a050a12bc28705e5094e0078066807300e46d3422384460232127d5312b4509266bc8c0f1a8a123c6cf401380e2004a08cc0030231091e00a80e5014d090609c909e83c700f4b36412b943a0a1c5278467034a19bc095958b0a76078c53b418d831a06d486a41999fda3eec0cc8f20847f08d403e91ac831b59fc0c695ce847b3c8c83e405580aa0a8439884cb1e5d014661a805080df0afc7ef401d803a01ba119c01d2ab101a600e8068816b007405a40c3803a030a067c01d019d014600e8050845700744b54229803a10ba112c01d0a81088e00e848483a700740e94129803a04a2110c01d1691085600e8850842700746654043803a010a108c01d23a1044e00e811282230074088420f803a25c2104c01d0d65081600e955683ff00745e741fb803a2b320fcc01d166107de00e8d9083eb007453241f1803a27a20f4c01d1435076e00e8a4c83b3007453a41d5803a29020e6c01d14f1072600e8dac838b007467841a5803a29fa0cec01d17b1062e00e8cb0830700746d4417f803a2d620b2c01d1685057e00e8bac82b70074538413f803a335a09dc01d09f104ce00e868681fb3a9c74581931d3103360668e3080e301c452985a70a0248dc19c96430d4e06cc19291a701fa04cc6b28c02826700742808339246e01c435381b3234e4454529822b2cd24d8c0da947d24a503f6809920324a501c6294852d0d4e1b3418d80b301fa01c2042c0850ffd045e00e8b1a82130c3400a4017802e1d02003c01d085e001c031949f29e63caa053cc5f23d5018e7b185a323f5001e00e80bf014e10bc00b8f1f1f724f5c08480631142001a031c01d090602fc21780a71f723fac07b80171e3e144480780c527ea04eca3c40079fd603dc73184830a22149429180df212e426c064838300c604fc6b4873b23e6001c0fb9093094a03f4ad981b3070903f600e813326b606f407e4109803a10bc85d40bf803a029c21780bd802e232a053c01d085e377c75140a18afe069204ec03f027a3ca200ec01d0139025688e82488047008c133408f8806023a00ec01d0dd2057a023c62b269a05fa01cc1c51939007604a801d0316045c0c190e1008e00e40538ce9014205f467684b725e102860238b732776022c050808d18561c0465a40a7822e00e4345809521c2029c5d28b132186461c43093e12baa365c6a085dd0116395a053c039012a007408b818302b6029c08480bd017e10fc18493bb17510426023816f1d020d948a840a78306045c00e803902b602548a380a70211056e0e492f0814f011c0c5818321c213c401b80a72a8a01b43b085dd234902fe023816f017a0d9421f93bb017d007608b90e1012a011c01c815b02ca451c046801d162606745738de12776013a0add0e102b6059604a804719d22dcc8a3808d196a37843808ced277630aa0adc09521c2059400ed147011a056c9dd801d174a2e146f08ba882b7068c00e815b169d06760468ab71706270a0c1c1830a4a03e40238095228e05bc846418381f2011c0b780950b42067483e852d0305072625b817c834b16040d241c595ba0f5c58041c39f9a39e477741c1a9464cdc10b41bf83b249040ef40e7872a039c03b41a985160aea0ced2e9087e502429941798706536a0a0c141055504e604e84f6817f013c7ef409d812a011c05f81170072250c0d4808d091a027428b40bf808e08fa04ec039022e1fbc8518d80812b045c01c804721b100e60af8a6702be04e404a80bf03164a6c1b28038812b11cc04a93bb031614440b7815f068a027204ac09502be2eba04ac0bf0072057c239809502f210b41a2816f1fca1d5c74d41799b56057e2dd847302be31b400e8b6482bf057c05f8039075611cc08b84f5011a0d941eb9237063a2f8caff8cea82bf11cc0af85bb0c76595c00e8ce882bf16ec0af80bf08e6062c0e4817918da2b1c14a8b6482f343840af818b039202fc2398ce9162624145d2415f817e11cc08b818b02be02341eb85bb063a307c5e88179060a087c17c809516c9057e2398117063a33a46158be324320d9463686b7246e0b448c28cea817f11cc05f815f033a06fc0e08c6d0382070c27892c8838707042dd818b044e48dc18e8ceb18562f8c08b82d113c1070608b81c107ae02320e0c5bb0316326434091f102de05e404e41bf8b7632d40ce90e118760c1400a419dacae4e3431d8cb7003a16ea0afc473031631f405f815f08e6062c8d0819d0d0236720cec08d031647c494d938d173a2ebc10e8c5b050a043414e8b1c82bf02fc2398cfd19761a048f8965708e628ac0b78ae3068a045c0c58cf9044e06a47e28b5719b212347f340bf88e602fc6798cb50a92062c9c6815f0b76451c0ce415795ba02ac66140bf88e6062c96185bb017e055c0df84f102de05e47f541bf8b764e342a4818b033b089c91b858682f305944ac41578b7600541848b84817f16ec0c593bb017e055a0afc5bb2776062c8a38157844e075209cc47306e1048e2588cee822f011c08b818b19dd045e08b818b1755045e0c5801d14c5043e0b2844a8077136410b401d86120052001c01d007600c40be800324e24a6a001c031003a000c3ff803b02fa4eec367929b0b1605e4279407580ea01b460c807707c2)) (q (ReplayFast.packedGroup 6 0x3c193808f0a1600540538ddf2896020ca6380331da5023e0b783270646003c8e185a3023e00548f5944b01f61b3c6ef808f2026526c256408f822205b428683cd011d047e00a91eb2896377c08f8082814b005419183271ff602947b2906f02f6061c7eb8ebd1bbe531ca2581710a9e05f458840a593860c8c0528ebd064e3fec0408f0f032a3f5c191832702e2029489d8ebc814b0c8c72083271ff6003c0528511138605c483888a90a9e41bc0968f0f032a3f5c28683f90806067c17f91b7128234242e1419f864e0c8c2a79071001e14447fd906f1c8204b478781951fae1434201817107e6189c68491b6814b0c8c19380a5138605c67d38ffb0f9a064c8e18fd6814b0c8c00a83271ff6032c0cf81b10e9e2ee40528239203a08343a68721001e377c0ef8171124e447c9178025052207640e08a5a83b304dc72084a30952155431b4171833e0c847b3953504863c3c058949506c60f9c1d58fd720e204048db8e7b07de05c20cfc60d1bbe3bb2052d415012e3f5c03d91c31e1d01a61068a0680cb2e447a8404383b6010c115832700d204e40ed804304560c9c052819f006e076403295671b6907660ec9420814b08ac034cf6323f605ac856404383b6010c00a830d00d1010e0ed8a21002a0c545bf81db002a28840528043002a0c5446e8b64814b076c66c8015062a02920cfc9bb169600546ef95292896044cace82b7006e4bdc0cf893b25360c341ce924b19c222f457941db91e60766191828e83a70eec1fb41318262019a095c12b1dfd073609c8e9283974da40378801013f23b49b4809e82d304ec0b4816e837f007c05b41ad8786553a0afc30902bd06960348a20834306cc2b94149829206b45da8752833f084c94d418d82723a8a0c4c5c12c39045e08b8a8d13860c5400a416985fe25d20b3c3670c55058649389fa81a7034c0d5874f177201ec057815b88425252095cf1d0a263c6a03fc1fd1731017e10483b70185017601a8a5080b301fc056403d806a294402c8a67006a2944351803d1442017402f8b65043a07a464e85c90bd627fa02fc03514a21a8c01e80b500bb28843fa805d10b2010c37f805f061607d202fc21103e24dd44ec405d8fea58c442c405994420b9493f831d138600544f688f1024202d40bb81d2807b078c0364035801a00d40e6812b0bd628840f8821d03d208148664035801a04ac510803513b229242f587a5141900d6006812b0d2a28843378a6113ba17ac2e4830b24610036095803514420034b0c89ed03ea2e1c4ee400d807a00340fa403d80ba00d2006c12b001a288401e82a9061619bcae59593108e428c6c08a18807b27644f3920d13a900d60068a67007a017c01a8a2102b60c2c02c86651762369a0adc00d045600f60fa8035001a288402f803d00b2087418591f5108e433c8938a1c80b30c2c8fa88472146564cafc8a16807b017c0068a2100b207d4185866d00790166510805f043a00d4006815b034a07342f5816114b600340ad81a5006a0734afc821114421b24317805f043a17ac42e881500b20894b1681e880b357e442d87db0c5a016427481da80b30a5cafc885d2306152431886ad00b219e43a78167090e15bc32a81d882cf57e442f870510b61f6c28b8515122210cc89f405981ee57e442f870510b61f6c3d9862d0c621f9c25c90d108be145c19984330862244489f946b0e9e0d3402c4161a19a07a20adca2100be00d4185812b2c722ec450b412b801a299a02fc035001a07c44f289eb117a276201ac161006a017c0f889e70cda15e45d2405f806a05840068483144204ac1198069016a089403680110fea0b9403383a30ca61a8411a90bf03a6017c0c691e91d5a0d64586412b801a28840958579007a19b40d2963903d104ae50c963914f900f65399639193100d60b0800d1442056c4f6803d006a04ac0b385d704da29f201ac9ed007a00345108069061600d201ec161001a28840f88b6513ce06fc01e822482b70584006815b03e22d944f389eb0d2e15e453d929e82b709e40068a2102d208cc03480b5061615e48c5806702b6217411b82310e1e15320b4ca21043a05840068167034a29f450e8579050e45820b3d63903d2099438191f482c3003451091b114cd01761f4801102c2115422b805c82c301b41f486b902f904c61378b64801b2844510831d13da00340fa85c9090604c41318a62826317c4510400d83ea003418e89ec801b04c45308a111386003c0e58a2102c205a40b3887f1106298c3328253001a49bc4ee400d824a1a7414386c90f3e1e8c3c584690e92499416481e5048a0b54006824b033d05864e1821f05f606843cf878b04d24992098c9c314421444241813102de29840e5818904ce058409d820f213e231c20788791465099e18385a913f5083e09d88ca826304c45108511090628fc0e581890616083a098c9c301560f9c2888243090605bc2848f2102624b6c79c42638c8e099a009c4d90025072e34f806c837f4c048c3885310c2463c8b1857914e504ae0d281f10e7e07a2036c06d03e900d601a81a503d21a5c51089ed007a27ec11288e480db04ac52881cb0af20074172927b084a137c03681bf140904ae01a82630af229cc5109243006a04ac426426d807a099ea8089fa84c72884131826510b21bfc92185791931099634a86ee84c7) (q (ReplayFast.packedGroup 6 0x54049805f1b0e01e416b8b990f2a1d440d5819700ca038ca61812a80f301640138015001e09ac034cb65062207ec0ce818b032e4ac410d809480bf09f402180a5002a470c02f82d7052e447c14880c280bf1e4439a80ff1c0e02ea02cc02700220c9c0529065008608341918e1500be016406d827f00d201e42ed80ba80f3036c19391cd21fe53d414b8ff3004206e47c782d680d307f405490ff1fe501661938043014a01640fe871d1fe501661938ea91b0e530c8058eff00f600fc0218033014a01641bd837f200e401419a932880b300b4385942717720a5ca3184712009009e0088327014a41940218033002a0c8c121827704f20c6412d825104aa09646c3805900d2009c7078e1300be3aa47f98eff193a030c5b2802d03fa0a5c11782d7013a1e443c98721034e2ee4058949506b62112013cd8720ca009c73880d91e0e00b406180cf03fa0a5c46082d7173202743c885110eba069c87981eb06be3c62034cd8727ae41947c88eeb1d1a37d47ce802d00f607f405688c100d201e4288852103623edc3a8875312a237747d98faf03a60cd42ac407986ee37d487984631f660eec1bc8fae80d300b43858def10d22ee428883e7292a0eac22c4059864e004412c8d8727ae095413b8243014a4194021820d00660c8c02c8f911dd63a347ce8fb5005a07f402d870b1bde21a45dc815a80b70ddc1c1837f00ee3edc7d781590aae15f202cc327002209646c38255063209e412180a520ca010c01980150646016402f80b480b34f5c0138e7101b23c1c78d802d193a030c0fe8297284e10c45cc4027832e033c05682c300f63ad2008c327014a4194019832301c20344008824304b6094412a8259015e0364013805b0586065c02c94cd1f9d016e9eb832720ca3e747da81fd011637d406281ab015a1d4c03c9493035a3eba013d065004e37d43e78b51263201e477880ac804f0b0c0cb8e2f015a01e45a8401181a2010c01980a5002a0c8c034808101da01fc38e80d929860314008832700b60b0c0cb9045227e1d3c3a8872b1b263d74071817d208e144c0138d8f05a605e202dd3d7064e41947ce81fd01de016c0718f31299a0a847c38ef10b6103be7da8fa50aae3eba03fc04300d2020407680d1014a00cc00a807f1dd60314a61856d03de3e740fe80ef17320a5c150911f0b223cc2077c32700b6038c79894cd05423d2c9af407f8086034401980a501da533403483271de2530c784895300fe05040718f4080ff3c244a98fe500d21844193807f052e3fa437c8eaf0756052203fcf090ada254c0f78fcf0df201fa076c0e11f4253d2068c327014a419402183231f22017c057806901023bfca668fc71de203dc093873d0ec603448e690ff052e3fcc0fe82d681a30294093873b00860c9c05485572986401449c900a815f005418c80b4815307f47f9856d03dd017e68c8f268087010c052832700be3fc400a829f006627ea02fc033014a005402f829f13f6010e0198015001e0c8c15b828b008600440d240a785160ada047c0331385022ea668ef08107374c190825b1471017e02f8033014a00540078323064e09ac04583e3202e02bc13c8259011e3c0c05380a91f2e01cc0a680830202459c81984a91cf63a448c49100815f022c80b80a507c6017c0198015001e0c9c190808f015e09f400180d11e0603b47cb82c3032e07ec1888ab281db0c9c00180a5006600546ef81108107020c78140d18c22010471291c31e8602045dd80b71f960f9c758902d003e2f340168f97086e443c81740af84d61fe40548f0301b6470c05b8fcb003e2f340978f96815302a40538f971bbe46dc041cfcb032a020a053c2c3032e07ec64e8acf05ba175c34590e68117017c70f8e23014a051c019801504d607841038255185e0094053829123863c0c0458a0704fe1fe475880e9025e01ec11d822f205a3e5c0cb80af015a17ec1f591548117095461780a70522470c78181c7004a081c0f983230b3a078402f80a5002a003c008808b18ae0a841888f5703f2377c0cb8f9681173894135808b032e3e5c81981371a1a12a431b856d0265022e35e808b05a20c440fd408b953259342fc808a814f0954028408b843644a202fc00f01160bc402f82550641023e062808f01023c0a02fd017014a0f8c04582f1001e2d941618f970642022c1788033014a0054007832304f2377c15a8f570412017c150873102fe03445aa408b8066029400a800f0646022c80b8b6505863e5c05383191bbe0ad47ab82a1168d029e5b282c31f2e0b041628e1f1c46051c00a83210352377c7ab82a103360bbc5ad80ed01ea1e9c377910f0e5a216c817811508ee20b2045c323040e09546d981e1014a051c0198015001e0c9c5b28c2f004a03bc7ab80f3023a0a448e180a7011504766e68b4681e700443fc811c81df0a840cd8b3716b603bc07991630d2e467a088c18f1ead029e6ef8f97032e270a045c0151e060a7c18b87a70eb2022c0dd81b92ada3c1a047cff101963ac2045c29f04020742021c323056e196402140839f963c0c9148f5680a3003c1904033864e00cc6da8b4b00a2020c73f4051864e00cc5a580811b6a022c00a806906320d84028408386460adc32c808b0087003c5028042806700cc00a8327010608a4053408380660c9c10b944b035d00ce1938f6b2386) (ReplayFast.packedGroup 6 0x23e0b980128117103400940038006004a022c0450025020e0a7801281030354009407f9f16004a03dc20b002501e65fb801280ef23540094075aa6a004a039c3c5002501ae5f7801280d31ffc00940658832004a010c0210025017eafb801280b718449de405987d2004a02bc9f900250156b21801280a75864009405192ea004a027c61100a501363089188809721240094043917e004a020d107002500fe308858e8077180c00940398c02004a01ac5df002500ce2ed8012805f04d409b806b037d009e2928056800b04f400240218bbe2b92009c08d193a004c6d581830cde49d49764013993a0c6c18e8b170306004c3378021181e33b447c8d7918aa597409285a91be100860108da7193a2c5c3ad831d0306009c60788f918a9009e18e82e524fe23c40908c0f02ee367a010c6fb0eb5004e0098021193a00e401780331b55004e64e8039030600d40098c55004e00f2009cd8d004232740098c5505ca0a2c18c94a500c200941cf81b5036653cc94491390602092403a80e7121900d601c8c9d005e36ac23381830cde0a0c9468d9f14c215bc01a8d968073004c6bc40358a76173c92c4033ab8a369a017c0131af20c6c01a8183193a009eb068cec804b003419540139b1a0084009818314c2001c012876119da00ec94c830d0346043c62a402594c200945d48d8d002636ac0c192c7108e428c0138c5525320c646d3964d181d009e0c192c7109a1e0418a8d8d193a0a0c33f8745039e200c1aa8d96804b298464e80131b56060c3378d452502216437f9282802736340098da7193a0f5c64e80131b4e14040388217246e0ce48f3831b01662f5c0ab8ceb02de013c0f381c2804329846c68021007232740138abb021a060c56e830d004a2c2c26c8007042e013c0d180f0804f4a64585818315ba0c3464e8025ab02060a010c31b030619bc597818306321b4c42c86ff19922a42008c07501cd003e4938320801b023c0068043001e0c8c008893100423d9c6ef8927223d0046021800d0646009c1938015014a00cc0068025001e0c8c0088ddf064206447a84011802a0294012801102160a84019800f064605841904011801a00bc0088ddf1ef900be052800d008634640fe8ddf1eb900460088195018a02940a383270066003402193d7005e0094191803f1e823e040288927236e012c02081b0809701ac03982ff04323dfc41989410ff101063a98ddd08e23dd201fcddf001900be70a819512ce381a012c01127ae010c0068d190066029400a8323064e377c0138545004a38547178de91cba03140fe802e804f054c887804b28bd0096021820d064600346ef827900220c9c0128f51032a3d0401f8f80804b0c9c0068ddf014a004413c825b004a010c106832303be0c6468c8033004e40340ca8fe9213a00fe8db9167094e12a40398e912312163a013c0150542377c2a293d7004e00bc0fe91b52092459c25485530aaa041a017c2a1005e015426384c1102500be01781031bdd009e2a28ff303fa155c802931307023dc2012c0c50192361c51c900a8023010c0068d19041a00cc0528015001e0c8c1938eff1ba63c1c0a381fd004a0c646ef81df1dbe0a840138f1d0022361c0418f08804f054c0a1804b0cfa269a012c0a50086003468c8f0703fa0c9c77f8147041a00cc00a800f0646009c6ef832103be3b7c49382a1223e0044012910f1e39009ea618f0880234f5c2ab8f17070211d47b8400d80860834013800d1bea0134052800d007e3e740fe8041064e3e440088e8d019600b483280331dd601643858def177252541d5851109ea3ee202cc027001e0c841938117118200347c880111d1a032c01380a520ca010c10680330646017c5dc874f0362530c2cd805b086209f402c405f822e003477580111d1a009c021820d00660c8ca4a805f00b6530c7da405f864e2304074827d0b3610ac02cc22d1f71013606d827f016e02ec010901a807f009c38e8042801b009c021871d014a00340fe804d00b2009c008804300660c9c75a94c3208a00fc8888f07227e01ec3a78bb928c602641539042807f029400681fd004e38bc021820d01b609fca6c861f0f19003602c802700220c9c052804300ca43fca7a803f05863ad400681932222470c7e7400d819638b47158043041a00cc00a8323064e44fc3a6874f0e421cd45dc800d1e0e01ec4959455292a025c77185fb073208bc2d287070d05003606d91c304fe0a447e7800d0f5d00fe0218065239a0a5c02c8011064e0294832803305ae1e443ca87350ea203fc01f913f221a361c8e18e9a807f0c9c0529065008601948e6829705ae1d8ca7a80210646431c02c803f004e00441068033032e01a413f80b701c6017c6c381dd1e3a189c01680b90b3501a619380c101b603a45cc80811de1019602c803f004e004419380a520ca010c1068033002a003c13580770ff222cc13f863d018203a403c809300d2065c778859b00ca01fc0d88081a89604aa03fd0650ea6524c2ab8f1680d344fc3a8879500d20b5a03cc03f20ca0b0c38e8eb5208a444478380d31f4a155c821407780b200fc0138011064e02948328043041a00cc00a827d0bb6017c161871d1d6a00b40658079227e55fc3a783770e5601dc6c98f5d02b2411c1c194c3208901e671780bb2221017e02c802700220c9c05290650066)))) (q (q (ReplayFast.packedGroup 6 0x3c85d8009000e4b8401c850e801f045c6ef8016800b003c0158365000a3d8c01685a3001e0014015836523f500160168117000a05ba016c00f005602fc08b402b806200b408b802300124534a8480fb0056022400288c08063377c016c023001e00a408b800906320704460847d01ae26ea00aca391d01003e00a800f063600b40af81c4805b003c18d8d04802704ec11e400f822e00b4002800f002a004c0918233016a49542f58eb7076e04fa016c02d0226045c0048015004a482404f88c0805b018c856400f80620094018802d05ca432c87c800e806300b40aa8325022e001400e803f0062046c04d828e807f055488586cd0d3e242a018c117000a0074016815523aa0cec1938321031205bc004850b014a4a141b494d2805b045c016800524be0c9400e816f0572193c1d381cc805b045c00a802d0272568c89d93690092403a016d13d215900a60028116802707dc0848ce6802336d46ef800f803227cc08b4005801a0c641928013001e029c033801129464f04a4f92ff0eea3c848388ed31f7610f47c09033018e0012008c0130011003e009800f001254240da81b30022022c4204011864a003418c871d1a3600540338013001e0024a5193c11dc200a4a4f82fd003206d41cf81b31e4241248388ed31f7610f484e80c7048a04f40168235016244e40278011052609c2007c00f02aa004c9918008801f0c64192831b001e004c004925f2a12075a009c0290086527ca51832506320c6c0098031124e029cb2781550e3a012c92f9169007d012e00c839f036a0d940039139009e0f9465c8a331a2900c600c92ff020a089a009c0190052010c1928031014e004c11340318032010c014800d0096089c018950900ee0262025c08300ad010e00c8043000e4b7c025404380320c64021871d00520c94006831b044e497c8b4828b124e0c040aa91d500d200fe0a2803e808700a419280a700860c94053802925be0064113804b845202f2021c261003100a6014800900860c6c28580550636010c28586a300521b3c025815d0d7609340c6801880970c6c021850b0d4614340148325001a0c6432786c1060216bc0268069009624dc13a404d8d9e142c351864f2956318c1489221028a013402d81b6808700a414880a1003200241b2884100c250247514029808600a405080a300320d9497f82468053010c0da81b30826006402c80a106324f04a5181630346003418d8029229a5424a4f884128e6018497f805101f2105400a892d066204a410a874b16c90146123801880871b3c19282fd06324f04a86925f03da017403092ff00da01bc03886a329460144a5584af0226010a028c6cf107e12440288139210d01c6351916924be456402691d52bf619f406e86c080df1b3c02e806125fe0c6400c8325063601bc04e824680df4bfc9e0850d015d01b602e806125fe0064a45949f0879017692f950d064a0c6418d94f3001e075a028c0ad0031010e0728018807b00646fc91f92b46010c09d4019803207d2017c05100490066508802f007a288402e89fb18e627ec00c86e900620c64006800300d20c04a798325001d017601787f510b21bfc85c89dc807b00bc00c82f1076e01b4531402f80320dac0368a2114c62844332956b104a276200cc01900ba0c644f6800d00ce09bc4ee4019803200f418c8019007a0dac006801903ea01544fd867113da00bc0fa40558d4606f4145892507420244a52401980320c6c56281f48033288400c8dc514cd006651081f506720062028d4710a7101162928365049e535c1b28ddf0a4a233c08b4013801a007c052801d0d9e0bfc0288007008a0d948a6951f063202c4ad181b52782004c03f402fac0a04c2000c16f0001006600c802f011a0c6c96695cd109a1b7402e4019822e0c6c111802f011a0f5c63f802f011a19a400c848d0fe24a6a00cc4830d9a144418e8a5300e21404302821700aa09740378bc9181a237c46d8307003101be2e4831b2a024b9202ac8c123f23ce2017cbab03920c6c6778257193d008e0b78008803f0c6c08b80550d9a05bc00e805d001206f41b286f50cba02f2005c32901290026000800b1bbe0c9c1929253003e51a4004400b802a045c0cc8001064a41c4000832700ce002c0a5800112463fb41018023005a01f40c08235047e0334121838306fa4b6c905909880474da4769400b800209041cf909c800339a41208217022e000412f810b001609049308db5016500060008ddf016d00069b48241004603e47408001048203e40a8402380024da41208435100202ca000d3690482045c01180fd00de072c0068f3d046a07c400088c88047008c12092610869008e011801d005e090407c88c9022d008e12080b9017614c49b48e8100ba0a2c9678022805f0c6401740bb817206f408b8143119102e608b8f390482097401b40b79e72045a058d0f925fe0caa01ec03d003902be00e831b022e005409480ad13f627b405780ab03aa542c4eb40af9e1a0a8476e40ad84421f0c054c0a906260c3c0b240a9966e0c540ff4049830a012204fd369013e26ea052c50d000e143a036c05d0d4601b2051c06100af54344204039801a00e402b40138342004a04ec169002502660b38012812f0464009406d80da004a042c0850025011e0238012812b10e400940938146004a018c0310025) (ReplayFast.packedGroup 3 0x8c0228007005d0026007801110020024005801524f20014006832505720ad432c828d0026005c190803b01321494013925f00d600cc7594013800a0034005800f003e004c03c8e9280230024005801524f2001400892e128d200d4043808f002f0014190805300be143200ac00f003a00a46da400b8b6e16fc002800b14720212005cb4b002a003c00580290039002e005800500b1002e002925f0016020200ac00f002a005c0e68015000a00342db85af0082002200ac005001a16dc2df85af001e00ac023801500d100ae00280730011005e06f923e801f003c00b82290011005e09c800fa176003c7568005003e)) (q (ReplayFast.packedGroup 2 0x2ac1104007800a00240018001238602c418c803c8003001c1b28001006e001400193210049001e004800701f6003c0058174801f001c0048005001e05ac011832100ea011403d80eb02fa056400d400f800e002e0048005012e056410b804502f9001e0038009000a003419580032b46024c87d40078012) (q (ReplayFast.packedGroup 1 0xe0b780088003001c002800900060bfc4b381170002009400680b10632482400581132b46547c03b8020801700147898949015206148a88efd00ca) (ReplayFast.packedGroup 0 0xc8003000a0c6c00040058052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31748 : (runProg 6 (evenMask 217) (s31748,get4 s31748 0) p31748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h94 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31748 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R (R Z7450 u47 47) u94 94),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4794 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2010,(R Z5273 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2835 117),(R Z6278 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7759 u46 46) u94 94),(R u65 Z202 65)⟩,⟨Z1235,(R (R Z4904 u79 79) u86 86),Z1235,Z1235⟩,⟨(R Z2162 u46 46),(R Z5457 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2977 121),(R Z6744 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),(R (R Z5017 u79 79) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2433,Z5583,Z2433,Z2433⟩,⟨Z3333,(R Z6949 u94 94),Z3333,Z3333⟩⟩,⟨⟨Z660,(R (R Z4641 u45 45) u109 109),Z660,Z660⟩,⟨(R u4 Z1833 4),(R Z5127 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2707 116),Z5811,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3566,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R (R Z7527 u46 46) u94 94),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2032,(R Z5320 u91 91),Z2032,Z2032⟩,⟨Z2895,(R (R Z6398 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4089 u45 45) u79 79) u109 109),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1300,(R (R Z4927 u79 79) u106 106),Z1300,Z1300⟩,⟨Z2226,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2226,Z2226⟩,⟨(R u121 Z3027 121),Z6787,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4344 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z5037 u79 79),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2485,(R (R Z5683 u45 45) u109 109),Z2485,Z2485⟩,⟨Z3382,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),Z4702,(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R u117 Z1903 117),(R Z5163 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R (R Z5829 u45 45) u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3594,(R Z7235 u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3864,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R Z4857 u78 78),Z1101,Z1101⟩,⟨Z2061,Z5371,Z2061,Z2061⟩,⟨(R u57 Z2929 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R Z4174 u86 86),Z334,Z334⟩,⟨Z1343,(R (R Z4952 u79 79) u91 91),Z1343,Z1343⟩,⟨Z2253,Z5536,Z2253,Z2253⟩,⟨(R Z3101 u128 128),(R (R Z6844 u46 46) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4410,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,(R Z5069 u86 86),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5726 u45 45) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R (R Z7067 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4742 u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,(R Z5193 u91 91),Z1955,Z1955⟩,⟨(R u117 Z2751 117),(R Z6014 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3677,Z7302,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R Z7689 u94 94),(R u68 Z163 68)⟩,⟨Z1167,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1167,Z1167⟩,⟨Z2081,Z5407,Z2081,Z2081⟩,⟨(R u121 Z2945 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4230,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),(R Z4977 u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2285,Z5556,Z2285,Z2285⟩,⟨(R Z3205 u128 128),Z6904,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z595,(R Z4566 u106 106),Z595,Z595⟩,⟨Z1782,(R (R Z5091 u86 86) u91 91),Z1782,Z1782⟩,⟨(R Z2635 u52 52),(R (R (R Z5766 u45 45) u106 106) u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3505,(R (R Z7117 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z917,(R (R Z4762 u78 78) u86 86),Z917,Z917⟩,⟨Z1974,Z5226,Z1974,Z1974⟩,⟨(R u117 Z2784 117),Z6140,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3724,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z7475 u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2014,(R (R Z5285 u45 45) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2845 117),(R Z6310 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4032 u78 78),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u65 Z212 65)⟩,⟨(R u57 Z1251 57),(R (R Z4909 u79 79) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2210 u47 47),(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2999,(R Z6760 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1508,(R (R (R Z5021 u45 45) u79 79) u109 109),Z1508,Z1508⟩,⟨(R (R Z2449 u79 79) u109 109),Z5657,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨Z669,(R (R Z4646 u45 45) u109 109),Z669,Z669⟩,⟨(R u68 Z1853 68),(R Z5133 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2714 116),Z5816,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3574,Z7191,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R (R Z7545 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),(R Z4824 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,Z5331,Z2040,Z2040⟩,⟨(R u116 Z2904 116),(R Z6440 u47 47),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z281,(R Z4122 u86 86),Z281,Z281⟩,⟨Z1311,(R Z4931 u79 79),Z1311,Z1311⟩,⟨Z2234,(R Z5496 u91 91),Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z515,(R Z4356 u91 91),Z515,Z515⟩,⟨(R u96 Z1649 96),(R Z5048 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z5689,Z2493,Z2493⟩,⟨Z3412,(R Z7043 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z762,Z4714,Z762,Z762⟩,⟨(R Z1919 u109 109),(R (R (R Z5168 u45 45) u86 86) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2738 117),(R (R Z5833 u45 45) u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3613,(R (R Z7253 u46 46) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z4864 u78 78) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2066,(R (R Z5382 u45 45) u109 109),Z2066,Z2066⟩,⟨(R u121 Z2933 121),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4190,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1364 u31 31),(R (R Z4959 u79 79) u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2258,Z5541,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4482 u45 45) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1729,(R Z5077 u86 86),Z1729,Z1729⟩,⟨Z2560,(R (R Z5730 u45 45) u109 109),Z2560,Z2560⟩,⟨Z3465,Z7074,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4747 u78 78) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,(R (R Z5200 u45 45) u109 109),Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z6034,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3686,(R Z7310 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3982 u78 78),(R (R Z7717 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1178,(R Z4883 u78 78),Z1178,Z1178⟩,⟨(R u57 Z2097 57),(R Z5420 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2949 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4244,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,(R Z4995 u79 79),Z1436,Z1436⟩,⟨(R Z2291 u106 106),(R (R Z5560 u45 45) u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3211,(R Z6914 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z613,(R Z4581 u106 106),Z613,Z613⟩,⟨Z1805,(R (R Z5100 u86 86) u91 91),Z1805,Z1805⟩,⟨(R u116 Z2649 116),(R Z5781 u106 106),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3534,(R Z7132 u94 94),Z3534,Z3534⟩⟩,⟨⟨Z938,(R (R Z4766 u78 78) u86 86),Z938,Z938⟩,⟨Z1978,Z5231,Z1978,Z1978⟩,⟨(R u53 Z2807 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3729,(R (R Z7391 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2023,(R (R Z5289 u45 45) u109 109),Z2023,Z2023⟩,⟨Z2859,(R (R Z6346 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z219 65),(R Z4046 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R (R Z4917 u79 79) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,(R Z5475 u91 91),Z2216,Z2216⟩,⟨(R u57 Z3003 57),(R Z6769 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z462,(R Z4322 u91 91),Z462,Z462⟩,⟨Z1518,(R (R (R Z5029 u45 45) u79 79) u109 109),Z1518,Z1518⟩,⟨Z2454,(R (R (R Z5664 u45 45) u106 106) u109 109),Z2454,Z2454⟩,⟨Z3355,(R (R Z6997 u46 46) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z677 u46 46),Z4678,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5146 u86 86),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2718 116),(R (R Z5821 u45 45) u109 109),(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3581,(R (R Z7201 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R (R (R Z4841 u45 45) u78 78) u109 109),Z1087,Z1087⟩,⟨Z2047,Z5336,Z2047,Z2047⟩,⟨(R u57 Z2917 57),(R Z6484 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,(R Z4134 u86 86),Z304,Z304⟩,⟨Z1328,(R Z4936 u79 79),Z1328,Z1328⟩,⟨Z2239,(R Z5508 u91 91),Z2239,Z2239⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4366 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1668 1),(R Z5054 u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2502,Z5700,Z2502,Z2502⟩,⟨Z3418,(R (R Z7052 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4733 u78 78) u79 79) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1937,(R Z5172 u86 86),Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R (R Z5837 u45 45) u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3637,(R Z7274 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3878,(R (R Z7649 u47 47) u94 94),(R u4 Z155 4)⟩,⟨(R u95 Z1157 95),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2071,(R (R Z5391 u45 45) u109 109),Z2071,Z2071⟩,⟨(R u121 Z2937 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4200,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1398,(R Z4967 u79 79),Z1398,Z1398⟩,⟨Z2266,(R Z5545 u106 106),Z2266,Z2266⟩,⟨Z3158,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),Z4506,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1761,(R Z5081 u86 86),Z1761,Z1761⟩,⟨(R u116 Z2598 116),(R Z5757 u106 106),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3471,(R (R Z7081 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z885,(R (R (R Z4753 u78 78) u86 86) u91 91),Z885,Z885⟩,⟨Z1966,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R Z6092 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3696,(R Z7340 u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3990 u78 78) u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z4892 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2140,(R Z5429 u91 91),Z2140,Z2140⟩,⟨(R u57 Z2953 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4258,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R (R (R Z5004 u45 45) u79 79) u109 109),Z1447,Z1447⟩,⟨Z2388,(R (R Z5564 u45 45) u109 109),Z2388,Z2388⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z6931 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4590 u45 45) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1815,(R Z5106 u86 86),Z1815,Z1815⟩,⟨(R u116 Z2697 116),(R Z5787 u106 106),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3540,Z7147,Z3540,Z3540⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4784 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u47 47),(R Z5248 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),(R (R Z6229 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3759,(R (R Z7410 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R (R Z7511 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4810 u78 78) u91 91),Z1023,Z1023⟩,⟨Z2027,Z5303,Z2027,Z2027⟩,⟨(R Z2883 u64 64),(R Z6362 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z250,(R Z4058 u79 79),(R (R (R Z7841 u47 47) u64 64) u128 128),Z250⟩,⟨Z1290,(R Z4921 u79 79),Z1290,Z1290⟩,⟨Z2221,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z6776 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4330 u91 91) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R (R Z5033 u45 45) u79 79) u109 109),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5676,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R (R Z7021 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z716,Z4690,Z716,Z716⟩,⟨(R u53 Z1874 53),(R (R Z5155 u86 86) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R (R Z5825 u45 45) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3586,(R Z7217 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R Z7578 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z4846 u78 78),Z1093,Z1093⟩,⟨Z2056,(R (R Z5355 u45 45) u109 109),Z2056,Z2056⟩,⟨(R u57 Z2922 57),(R Z6494 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4150 u86 86) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1337 u94 94),(R Z4945 u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,Z5528,Z2243,Z2243⟩,⟨(R u116 Z3086 116),(R (R Z6828 u64 64) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u4 Z548 4),Z4398,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),(R (R Z5058 u86 86) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u128 128),(R Z5712 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3425,Z7062,Z3425,Z3425⟩⟩,⟨⟨Z811,(R (R Z4737 u78 78) u79 79),Z811,Z811⟩,⟨(R Z1949 u46 46),(R Z5181 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2747 117),Z5966,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3647,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R (R Z7677 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u95 Z1163 95),(R Z4875 u78 78),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2077,(R (R Z5395 u45 45) u109 109),Z2077,Z2077⟩,⟨(R u121 Z2941 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4220,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1417 u32 32),(R Z4972 u79 79),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2274,(R Z5550 u106 106),Z2274,Z2274⟩,⟨(R (R Z3182 u46 46) u64 64),Z6896,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4551,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1765,(R Z5086 u86 86),Z1765,Z1765⟩,⟨Z2605,(R (R (R Z5762 u45 45) u106 106) u109 109),Z2605,Z2605⟩,⟨Z3491,Z7096,Z3491,Z3491⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4758 u78 78) u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1970,(R Z5220 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z6110,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3718,(R Z7354 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4010 u78 78) u106 106),(R (R Z7750 u46 46) u94 94),Z175⟩,⟨(R u96 Z1217 96),(R Z4899 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2157 u46 46),(R Z5450 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2972,(R Z6738 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z415 65),Z4278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,(R (R (R (R Z5013 u45 45) u79 79) u106 106) u109 109),Z1472,Z1472⟩,⟨(R (R Z2398 u78 78) u109 109),Z5571,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3258 u128 128),Z6941,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z654,(R (R Z4628 u45 45) u109 109),Z654,Z654⟩,⟨(R u4 Z1822 4),(R Z5111 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2703 116),(R (R Z5792 u45 45) u109 109),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3548,(R Z7160 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z973 4),(R Z4790 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2005,(R (R Z5260 u45 45) u109 109),Z2005,Z2005⟩,⟨(R u53 Z2821 53),(R Z6254 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3775,(R (R Z7433 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4795 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2011,(R Z5275 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2836 117),(R (R Z6289 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4019 u45 45) u78 78) u109 109),(R (R Z7760 u47 47) u94 94),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R (R Z4905 u79 79) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5458 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z6745 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1505,(R (R Z5018 u79 79) u106 106),Z1505,Z1505⟩,⟨Z2435,Z5584,Z2435,Z2435⟩,⟨Z3335,(R (R Z6958 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z663,(R (R Z4642 u45 45) u109 109),Z663,Z663⟩,⟨(R u4 Z1836 4),(R Z5129 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2709 116),Z5813,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3568,Z7183,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R (R Z7528 u47 47) u94 94),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z4819 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2033,(R Z5325 u91 91),Z2033,Z2033⟩,⟨(R u116 Z2897 116),(R (R Z6399 u64 64) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4092 u45 45) u79 79) u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1302,(R Z4928 u79 79),Z1302,Z1302⟩,⟨Z2228,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z6788,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4346 u91 91),Z493,Z493⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5038 u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2487,(R (R Z5684 u45 45) u109 109),Z2487,Z2487⟩,⟨Z3384,Z7038,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u117 Z1907 117),(R (R (R Z5165 u45 45) u86 86) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R (R Z5830 u45 45) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,(R (R Z7237 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R (R Z7611 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z4859 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2062,(R (R (R Z5374 u45 45) u106 106) u109 109),Z2062,Z2062⟩,⟨(R u121 Z2930 121),(R (R Z6554 u46 46) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,(R (R Z4954 u79 79) u91 91),Z1349,Z1349⟩,⟨Z2254,Z5538,Z2254,Z2254⟩,⟨Z3105,(R (R Z6845 u47 47) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1720,(R Z5071 u86 86),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5727 u45 45) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z7069,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z5194,Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z6016 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3682,(R Z7303 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3914 u91 91),(R Z7692 u94 94),(R u68 Z164 68)⟩,⟨(R u95 Z1169 95),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2082,Z5410,Z2082,Z2082⟩,⟨Z2946,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),Z4234,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1432 96),(R Z4978 u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2287,Z5557,Z2287,Z2287⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6907 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z599,(R Z4572 u106 106),Z599,Z599⟩,⟨Z1787,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1787,Z1787⟩,⟨Z2639,(R (R (R Z5767 u45 45) u106 106) u109 109),Z2639,Z2639⟩,⟨Z3527,(R Z7118 u94 94),Z3527,Z3527⟩⟩,⟨⟨Z922,(R (R Z4763 u78 78) u86 86),Z922,Z922⟩,⟨Z1975,(R (R Z5227 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2785 117),Z6146,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3725,(R Z7384 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R (R Z7478 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z4801 u78 78) u91 91),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2018,(R (R Z5286 u45 45) u109 109),Z2018,Z2018⟩,⟨(R u117 Z2846 117),Z6326,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4038 u78 78),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4911 u79 79) u86 86) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),(R (R Z5466 u91 91) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3000 57),(R Z6761 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z440,Z4310,Z440,Z440⟩,⟨Z1509,(R Z5025 u79 79),Z1509,Z1509⟩,⟨(R (R Z2450 u79 79) u109 109),Z5658,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3351,(R (R Z6981 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4647 u45 45) u109 109),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5134 u86 86),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2715 116),(R (R Z5817 u45 45) u109 109),(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3575,Z7197,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z7554 u47 47),(R u65 Z34 65)⟩,⟨Z1077,(R Z4825 u78 78),Z1077,Z1077⟩,⟨Z2042,(R (R Z5332 u45 45) u109 109),Z2042,Z2042⟩,⟨(R Z2909 u128 128),(R (R Z6445 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z301,(R Z4126 u86 86),Z301,Z301⟩,⟨Z1313,(R Z4933 u79 79),Z1313,Z1313⟩,⟨Z2236,(R Z5502 u91 91),Z2236,Z2236⟩,⟨(R Z3050 u91 91),Z6793,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z517,(R Z4358 u91 91),Z517,Z517⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5049 u79 79),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2495,Z5693,Z2495,Z2495⟩,⟨Z3413,Z7048,Z3413,Z3413⟩⟩,⟨⟨(R Z779 u32 32),Z4718,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1924,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R (R Z5834 u45 45) u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3620,(R (R Z7254 u47 47) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R Z7633 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1154 u31 31),(R (R Z4865 u78 78) u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2067,Z5388,Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4194 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1367 u31 31),(R (R Z4960 u79 79) u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2259,(R Z5542 u106 106),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4484 u45 45) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1734,(R (R Z5078 u86 86) u106 106),Z1734,Z1734⟩,⟨(R Z2581 u52 52),(R (R Z5731 u45 45) u109 109),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3467,Z7076,Z3467,Z3467⟩⟩,⟨⟨Z859,(R (R Z4748 u78 78) u79 79),Z859,Z859⟩,⟨Z1963,Z5201,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z6038,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3690,(R (R Z7319 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3984 u78 78),(R (R Z7722 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1182,(R Z4885 u78 78),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5421 u91 91) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z6716,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z384,Z4248,Z384,Z384⟩,⟨(R u96 Z1438 96),(R Z4996 u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2292 u106 106),(R (R Z5561 u45 45) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4582 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1808,(R Z5103 u86 86),Z1808,Z1808⟩,⟨Z2665,(R Z5783 u106 106),Z2665,Z2665⟩,⟨Z3536,(R (R Z7133 u46 46) u94 94),Z3536,Z3536⟩⟩,⟨⟨Z942,(R (R Z4767 u78 78) u86 86),Z942,Z942⟩,⟨Z1981,Z5232,Z1981,Z1981⟩,⟨(R u53 Z2808 53),Z6170,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3732,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R Z7491 u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2024,(R (R Z5290 u45 45) u109 109),Z2024,Z2024⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z6347 u64 64) u128 128),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z228,(R Z4048 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),Z228⟩,⟨(R u121 Z1280 121),(R (R Z4918 u79 79) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z5478 u91 91),Z2217,Z2217⟩,⟨(R u57 Z3010 57),Z6773,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z464,(R Z4324 u91 91),Z464,Z464⟩,⟨Z1519,(R (R (R Z5030 u45 45) u79 79) u109 109),Z1519,Z1519⟩,⟨Z2472,(R Z5671 u106 106),Z2472,Z2472⟩,⟨Z3357,(R (R Z6998 u47 47) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z706,Z4682,Z706,Z706⟩,⟨(R u68 Z1862 68),(R (R (R (R Z5149 u45 45) u86 86) u106 106) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R (R Z5822 u45 45) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3582,Z7202,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R Z4843 u78 78),Z1088,Z1088⟩,⟨Z2050,Z5338,Z2050,Z2050⟩,⟨(R u57 Z2918 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z317,(R Z4141 u86 86),Z317,Z317⟩,⟨Z1330,(R (R Z4937 u79 79) u91 91),Z1330,Z1330⟩,⟨Z2240,Z5521,Z2240,Z2240⟩,⟨(R Z3075 u64 64),Z6806,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4374,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1672 1),(R Z5055 u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u128 128),Z5704,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3420,Z7057,Z3420,Z3420⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4734 u78 78) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1940,(R Z5174 u86 86),Z1940,Z1940⟩,⟨(R u117 Z2743 117),Z5839,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3641,(R (R Z7277 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 Z156 4)⟩,⟨Z1158,(R Z4870 u78 78),Z1158,Z1158⟩,⟨Z2072,(R (R Z5392 u45 45) u109 109),Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4206,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1403,(R Z4968 u79 79),Z1403,Z1403⟩,⟨Z2267,(R Z5547 u106 106),Z2267,Z2267⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4510,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1762 u106 106),(R Z5082 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2599 116),(R Z5759 u106 106),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3472,(R Z7085 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z888,(R (R Z4754 u78 78) u86 86),Z888,Z888⟩,⟨Z1967,(R Z5215 u91 91),Z1967,Z1967⟩,⟨(R u53 Z2760 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3707,(R (R Z7342 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3994 u78 78),(R (R Z7744 u46 46) u94 94),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R Z4893 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,(R Z5443 u91 91),Z2145,Z2145⟩,⟨(R u57 Z2954 57),Z6732,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4266,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1469 u31 31),(R Z5005 u79 79),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5565 u45 45) u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3237 u31 31) u47 47),Z6933,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4593,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1816,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1816,Z1816⟩,⟨(R u116 Z2699 116),(R (R Z5789 u45 45) u109 109),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3542,(R Z7149 u47 47),Z3542,Z3542⟩⟩,⟨⟨(R Z968 u91 91),(R Z4785 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2001 u47 47),(R (R Z5250 u45 45) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3760,(R (R Z7422 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7512 u94 94),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R Z4811 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2028,Z5306,Z2028,Z2028⟩,⟨(R (R Z2884 u52 52) u64 64),Z6371,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z251,(R (R Z4064 u79 79) u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),Z251⟩,⟨Z1294,(R (R Z4922 u79 79) u91 91),Z1294,Z1294⟩,⟨Z2222,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4334 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R (R Z5034 u45 45) u79 79) u109 109),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2481,(R (R Z5680 u45 45) u109 109),Z2481,Z2481⟩,⟨Z3376,(R (R Z7026 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4692,(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R u53 Z1883 53),(R (R (R Z5157 u45 45) u86 86) u109 109),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2726 53),(R (R Z5826 u45 45) u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3589,Z7222,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1096,(R Z4848 u78 78),Z1096,Z1096⟩,⟨Z2058,Z5357,Z2058,Z2058⟩,⟨(R u57 Z2926 57),(R Z6524 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z330,(R (R (R Z4158 u45 45) u86 86) u109 109),Z330,Z330⟩,⟨Z1338,(R Z4948 u79 79),Z1338,Z1338⟩,⟨Z2245,Z5531,Z2245,Z2245⟩,⟨(R u116 Z3092 116),(R Z6829 u94 94),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u4 Z551 4),Z4400,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1698 65),(R Z5059 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5715 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7063,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4739 u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,(R Z5183 u86 86),Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z5970,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3651,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R (R Z7681 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u95 Z1164 95),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2078,(R (R Z5396 u45 45) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2942 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4221 u45 45) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1418,(R Z4973 u79 79),Z1418,Z1418⟩,⟨Z2275,(R (R Z5551 u45 45) u109 109),Z2275,Z2275⟩,⟨(R Z3183 u46 46),(R Z6897 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4554 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1770,(R Z5087 u86 86),Z1770,Z1770⟩,⟨Z2611,(R (R (R Z5763 u45 45) u106 106) u109 109),Z2611,Z2611⟩,⟨Z3495,(R Z7097 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z914,(R (R Z4759 u78 78) u86 86),Z914,Z914⟩,⟨Z1971,Z5223,Z1971,Z1971⟩,⟨(R u117 Z2780 117),Z6114,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3719,(R Z7357 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4012 u78 78) u106 106),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R Z4901 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2158 u46 46),(R Z5452 u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2973 121),Z6740,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4281 u45 45) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1473 u31 31),(R (R Z5014 u79 79) u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5575,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3317,(R Z6942 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z655,(R (R Z4632 u45 45) u109 109),Z655,Z655⟩,⟨(R u4 Z1825 4),(R Z5112 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2704 116),(R (R Z5793 u45 45) u109 109),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3550,(R (R Z7162 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2007,Z5266,Z2007,Z2007⟩,⟨(R u53 Z2822 53),Z6269,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3776,(R (R Z7443 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R (R Z7467 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z4796 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2012,(R (R Z5277 u45 45) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2843 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4906 u79 79) u86 86) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R Z5462 u91 91),Z2191,Z2191⟩,⟨(R u121 Z2981 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1506,(R (R Z5019 u79 79) u106 106),Z1506,Z1506⟩,⟨Z2444,Z5586,Z2444,Z2444⟩,⟨Z3337,(R Z6961 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z664,(R (R Z4643 u45 45) u109 109),Z664,Z664⟩,⟨(R u68 Z1848 68),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2710 116),Z5814,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3569,(R Z7184 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4822 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2038,Z5329,Z2038,Z2038⟩,⟨(R u116 Z2898 116),(R (R Z6400 u64 64) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4104 u79 79),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1305,(R (R (R Z4929 u45 45) u79 79) u109 109),Z1305,Z1305⟩,⟨Z2232,(R Z5488 u91 91),Z2232,Z2232⟩,⟨(R u121 Z3036 121),(R Z6789 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z512,(R Z4350 u91 91),Z512,Z512⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5040 u79 79),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2489,(R (R Z5685 u45 45) u109 109),Z2489,Z2489⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩,⟨⟨Z759,Z4706,Z759,Z759⟩,⟨(R u117 Z1909 117),(R (R (R Z5166 u45 45) u86 86) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),(R (R Z5831 u45 45) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,(R Z7238 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),Z1135,Z1135⟩,⟨Z2064,(R Z5376 u106 106),Z2064,Z2064⟩,⟨(R u121 Z2931 121),(R (R Z6556 u46 46) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4182 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1350,(R (R Z4957 u79 79) u91 91),Z1350,Z1350⟩,⟨Z2255,Z5539,Z2255,Z2255⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4418,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1723,(R (R Z5073 u86 86) u91 91),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5728 u45 45) u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z7071,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4744 u78 78) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1959,Z5196,Z1959,Z1959⟩,⟨Z2753,(R (R Z6026 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3683,(R Z7304 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3978 u78 78) u86 86),(R (R Z7693 u46 46) u94 94),(R u68 Z165 68)⟩,⟨(R u95 Z1172 95),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2083,Z5417,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4238,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1433 96),(R Z4991 u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2289 u106 106),Z5558,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6912,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z602,(R Z4574 u106 106),Z602,Z602⟩,⟨Z1790,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1790,Z1790⟩,⟨(R u116 Z2645 116),(R Z5770 u106 106),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3530,(R (R Z7127 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z928,(R (R Z4764 u78 78) u86 86),Z928,Z928⟩,⟨Z1976,Z5228,Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R Z6154 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3726,(R (R Z7387 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R (R Z7482 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2020,(R (R Z5287 u45 45) u109 109),Z2020,Z2020⟩,⟨(R u117 Z2847 117),(R Z6334 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4042 u78 78),Z7797,(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),(R (R Z5471 u91 91) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3001 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z459,(R Z4314 u91 91),Z459,Z459⟩,⟨Z1510,(R Z5026 u79 79),Z1510,Z1510⟩,⟨(R (R Z2451 u79 79) u109 109),Z5659,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3352,(R Z6989 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4648 u45 45) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u68 Z1857 68),(R (R (R Z5140 u45 45) u86 86) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2716 116),(R (R Z5819 u45 45) u109 109),(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3577,(R Z7198 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R (R Z4839 u78 78) u106 106),Z1082,Z1082⟩,⟨Z2044,Z5333,Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R (R Z6447 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z302,(R (R Z4130 u86 86) u91 91),Z302,Z302⟩,⟨Z1317,(R Z4934 u79 79),Z1317,Z1317⟩,⟨Z2237,(R Z5504 u91 91),Z2237,Z2237⟩,⟨Z3052,(R Z6796 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z523,(R Z4362 u91 91),Z523,Z523⟩,⟨Z1659,(R Z5052 u79 79),Z1659,Z1659⟩,⟨Z2498,Z5694,Z2498,Z2498⟩,⟨Z3415,(R Z7049 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z780,Z4722,Z780,Z780⟩,⟨Z1928,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R (R Z5835 u45 45) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3633,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,(R (R Z7642 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R Z1155 u31 31),(R (R Z4866 u78 78) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2068,Z5389,Z2068,Z2068⟩,⟨(R u121 Z2935 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4196 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R (R Z4964 u79 79) u91 91),Z1394,Z1394⟩,⟨Z2261,(R (R (R Z5543 u45 45) u106 106) u109 109),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4498,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1735,(R Z5079 u86 86),Z1735,Z1735⟩,⟨(R Z2582 u52 52),Z5750,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3469,Z7077,Z3469,Z3469⟩⟩,⟨⟨Z864,(R (R Z4749 u78 78) u79 79),Z864,Z864⟩,⟨Z1964,Z5202,Z1964,Z1964⟩,⟨(R u53 Z2757 53),Z6042,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3691,(R Z7329 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3986 u78 78),(R (R Z7726 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1183,(R Z4887 u78 78),Z1183,Z1183⟩,⟨(R u121 Z2125 121),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z6725,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4250,Z387,Z387⟩,⟨(R u96 Z1439 96),(R Z4998 u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,(R (R Z5562 u45 45) u109 109),Z2293,Z2293⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6928 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4583 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1813,(R Z5104 u86 86),Z1813,Z1813⟩,⟨(R u116 Z2693 116),(R Z5785 u106 106),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3538,(R (R Z7134 u47 47) u94 94),Z3538,Z3538⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,Z5233,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z6174,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3756,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z7496,(R u65 Z23 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z4807 u78 78) u91 91),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2025,(R (R Z5291 u45 45) u109 109),Z2025,Z2025⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z248,(R (R Z4050 u79 79) u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),Z248⟩,⟨(R Z1282 u91 91),(R (R Z4919 u79 79) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2219,(R Z5480 u91 91),Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6774,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z466,(R Z4326 u91 91),Z466,Z466⟩,⟨Z1520,(R (R (R Z5031 u45 45) u79 79) u109 109),Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5672 u45 45) u109 109),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z707,Z4686,Z707,Z707⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5153 u86 86) u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2722 53),(R (R Z5823 u45 45) u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3583,(R Z7205 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3843,(R Z7568 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z4844 u78 78),Z1090,Z1090⟩,⟨Z2052,Z5339,Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R (R Z6491 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z323,(R Z4142 u86 86),Z323,Z323⟩,⟨(R Z1335 u94 94),(R Z4938 u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2241,(R (R Z5524 u45 45) u109 109),Z2241,Z2241⟩,⟨(R Z3076 u52 52),(R (R Z6817 u64 64) u128 128),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4382 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5056 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),Z5706,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3422,(R Z7058 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4735 u78 78) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1945 u46 46),(R Z5176 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),Z5851,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3642,(R (R Z7282 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R (R Z7666 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u95 Z1160 95),(R Z4872 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2073,(R (R Z5393 u45 45) u109 109),Z2073,Z2073⟩,⟨(R u121 Z2939 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4214 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1404,(R (R Z4969 u79 79) u106 106),Z1404,Z1404⟩,⟨Z2268,(R Z5548 u106 106),Z2268,Z2268⟩,⟨(R Z3180 u64 64),Z6888,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4520,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1763 u106 106),(R Z5084 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2601 116),(R Z5760 u106 106),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3475,Z7087,Z3475,Z3475⟩⟩,⟨⟨Z899,(R (R Z4756 u78 78) u86 86),Z899,Z899⟩,⟨Z1968,(R Z5216 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z6101,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3710,(R Z7343 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4004 u78 78),(R (R Z7745 u47 47) u94 94),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R Z4896 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2151,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z6736,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4270,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1470 u31 31),(R Z5008 u79 79),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5566,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u95 Z3256 95),Z6934,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4619,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1817,(R Z5108 u86 86),Z1817,Z1817⟩,⟨(R u116 Z2700 116),(R (R Z5790 u45 45) u109 109),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3543,(R (R Z7151 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R Z969 u91 91),(R Z4787 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2003 u47 47),Z5252,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2819 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R (R Z7521 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z4812 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2029,(R Z5313 u91 91),Z2029,Z2029⟩,⟨(R u116 Z2891 116),Z6372,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z253,(R Z4068 u79 79),(R (R (R Z7847 u47 47) u64 64) u128 128),Z253⟩,⟨Z1296,(R Z4923 u79 79),Z1296,Z1296⟩,⟨Z2223,(R (R (R Z5484 u45 45) u91 91) u109 109),Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z6783 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4338 u45 45) u91 91) u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R (R Z5035 u45 45) u79 79) u109 109),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2482,(R (R Z5681 u45 45) u109 109),Z2482,Z2482⟩,⟨Z3378,(R (R Z7030 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4698,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u53 Z1887 53),(R Z5159 u86 86),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2728 53),(R (R Z5827 u45 45) u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3591,(R (R Z7226 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R Z7589 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1098,Z1098⟩,⟨Z2059,(R (R Z5365 u45 45) u109 109),Z2059,Z2059⟩,⟨(R u57 Z2927 57),(R (R Z6529 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4166 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1339 u94 94),(R Z4950 u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2247,(R Z5532 u106 106),Z2247,Z2247⟩,⟨(R u116 Z3093 116),(R (R Z6838 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u4 Z554 4),Z4402,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1700 65),(R Z5061 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5723,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R Z7064 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4740 u78 78) u79 79),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1952,(R Z5188 u86 86),Z1952,Z1952⟩,⟨(R u117 Z2749 117),(R Z5990 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3674,(R Z7297 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1165,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1165,Z1165⟩,⟨Z2079,Z5401,Z2079,Z2079⟩,⟨(R u121 Z2943 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4222 u45 45) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1419 u32 32),(R Z4975 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z5553,Z2276,Z2276⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6898 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4558 u45 45) u106 106) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1771,(R (R Z5088 u86 86) u91 91),Z1771,Z1771⟩,⟨Z2613,(R (R (R Z5764 u45 45) u106 106) u109 109),Z2613,Z2613⟩,⟨Z3498,(R (R Z7106 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1972,Z5224,Z1972,Z1972⟩,⟨(R u117 Z2781 117),Z6126,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3721,(R (R Z7358 u46 46) u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4016 u78 78),(R (R Z7756 u47 47) u94 94),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),(R Z4902 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2159 u46 46),(R Z5453 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2974 121),Z6742,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4282 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1485 95),(R (R Z5015 u79 79) u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5576,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3323,(R Z6943 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z657,(R (R Z4634 u45 45) u109 109),Z657,Z657⟩,⟨(R u4 Z1827 4),(R Z5113 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2705 116),(R (R Z5794 u45 45) u109 109),(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3563,(R (R Z7166 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z978 4),(R Z4792 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2008,Z5267,Z2008,Z2008⟩,⟨(R u117 Z2833 117),Z6270,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3778,(R Z7445 u94 94),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R (R Z7473 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z4798 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2013,Z5284,Z2013,Z2013⟩,⟨(R u117 Z2844 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4028 u78 78),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R (R Z4907 u79 79) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z5463 u91 91),Z2198,Z2198⟩,⟨(R Z2998 u106 106),Z6759,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z430 65),Z4302,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1507,(R (R Z5020 u79 79) u106 106),Z1507,Z1507⟩,⟨(R Z2448 u109 109),(R (R Z5655 u45 45) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3339,(R (R Z6970 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z666,(R (R Z4645 u45 45) u109 109),Z666,Z666⟩,⟨(R u68 Z1851 68),(R Z5131 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2713 116),Z5815,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3570,(R (R Z7187 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,Z7541,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4823 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2039,(R Z5330 u106 106),Z2039,Z2039⟩,⟨Z2901,Z6422,Z2901,Z2901⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4116 u79 79),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1310,(R Z4930 u79 79),Z1310,Z1310⟩,⟨Z2233,(R Z5492 u91 91),Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z6790 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z514,(R Z4354 u91 91),Z514,Z514⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5045 u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2491,(R (R Z5686 u45 45) u109 109),Z2491,Z2491⟩,⟨Z3386,Z7042,Z3386,Z3386⟩⟩,⟨⟨Z760,Z4707,Z760,Z760⟩,⟨(R u117 Z1913 117),(R (R (R Z5167 u45 45) u86 86) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R (R Z5832 u45 45) u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3601,(R (R Z7247 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R (R Z7626 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z4861 u78 78) u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2065,(R Z5378 u106 106),Z2065,Z2065⟩,⟨(R u121 Z2932 121),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4186 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1363 u31 31),(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2256,Z5540,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4474 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1726,(R Z5074 u86 86),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5729 u45 45) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R Z7072 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4746 u78 78) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1961,(R Z5198 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2754 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3684,(R (R Z7306 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3980 u78 78) u86 86),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 Z166 68)⟩,⟨(R u95 Z1175 95),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u57 Z2086 57),(R Z5419 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4242,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1435,(R (R (R Z4994 u45 45) u79 79) u109 109),Z1435,Z1435⟩,⟨(R Z2290 u106 106),(R (R Z5559 u45 45) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6913 u46 46),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z611,(R Z4578 u106 106),Z611,Z611⟩,⟨Z1796,(R (R Z5095 u86 86) u91 91),Z1796,Z1796⟩,⟨(R u116 Z2648 116),(R Z5775 u106 106),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3531,(R Z7129 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z935,(R (R Z4765 u78 78) u86 86),Z935,Z935⟩,⟨Z1977,Z5229,Z1977,Z1977⟩,⟨Z2806,(R (R Z6166 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3727,(R Z7389 u47 47),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2021,(R (R Z5288 u45 45) u109 109),Z2021,Z2021⟩,⟨(R u117 Z2848 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4044 u78 78),(R Z7799 u46 46),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),(R (R Z4914 u79 79) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),(R (R (R Z5473 u45 45) u91 91) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),Z6768,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z461,(R Z4316 u91 91),Z461,Z461⟩,⟨Z1517,(R Z5028 u79 79),Z1517,Z1517⟩,⟨(R (R Z2453 u79 79) u109 109),Z5662,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3353,(R (R Z6991 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z676 u46 46),Z4674,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u68 Z1859 68),(R Z5144 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2717 116),(R (R Z5820 u45 45) u109 109),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3579,(R Z7199 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,(R Z4840 u78 78),Z1084,Z1084⟩,⟨Z2045,Z5334,Z2045,Z2045⟩,⟨(R u57 Z2916 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z303,(R (R Z4132 u86 86) u91 91),Z303,Z303⟩,⟨Z1322,(R Z4935 u79 79),Z1322,Z1322⟩,⟨Z2238,(R Z5505 u91 91),Z2238,Z2238⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6803 u47 47),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4364 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R Z5053 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u128 128),Z5698,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3417,(R Z7050 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R Z783 u32 32),Z4730,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1931,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1931,Z1931⟩,⟨(R u117 Z2741 117),(R (R Z5836 u45 45) u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3635,(R (R Z7271 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R (R Z7648 u46 46) u94 94),(R u4 Z154 4)⟩,⟨Z1156,(R (R Z4867 u78 78) u106 106),Z1156,Z1156⟩,⟨Z2070,(R (R Z5390 u45 45) u109 109),Z2070,Z2070⟩,⟨(R u121 Z2936 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1396,(R (R Z4965 u79 79) u91 91),Z1396,Z1396⟩,⟨Z2264,(R Z5544 u106 106),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4502,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1760 u106 106),(R (R (R Z5080 u45 45) u86 86) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,(R (R (R Z5753 u45 45) u106 106) u109 109),Z2585,Z2585⟩,⟨Z3470,(R Z7079 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z882,(R (R Z4750 u78 78) u79 79),Z882,Z882⟩,⟨Z1965,Z5206,Z1965,Z1965⟩,⟨(R u53 Z2758 53),Z6074,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3692,(R (R Z7331 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3988 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1186,(R Z4889 u78 78),Z1186,Z1186⟩,⟨Z2138,(R Z5425 u91 91),Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z6726,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1444 u91 91),(R Z5000 u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2294 u106 106),(R (R Z5563 u45 45) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z6929 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4586 u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1814,(R (R Z5105 u86 86) u106 106),Z1814,Z1814⟩,⟨(R u116 Z2694 116),(R Z5786 u106 106),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3539,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z966,(R Z4782 u78 78),Z966,Z966⟩,⟨Z1990,Z5247,Z1990,Z1990⟩,⟨(R u53 Z2810 53),(R Z6224 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3758,(R Z7401 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,(R (R Z7500 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4809 u78 78) u91 91),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2026,Z5296,Z2026,Z2026⟩,⟨(R Z2882 u52 52),Z6358,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z249,(R Z4056 u79 79),(R (R (R Z7839 u46 46) u64 64) u128 128),Z249⟩,⟨Z1288,(R (R Z4920 u79 79) u86 86),Z1288,Z1288⟩,⟨Z2220,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z6775 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z469,(R Z4328 u91 91),Z469,Z469⟩,⟨(R Z1521 u32 32),(R (R (R Z5032 u45 45) u79 79) u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5674,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3373,(R (R Z7015 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z710,Z4688,Z710,Z710⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5154 u86 86) u106 106),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2724 53),(R (R Z5824 u45 45) u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3585,(R (R Z7214 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1091,(R Z4845 u78 78),Z1091,Z1091⟩,⟨Z2055,(R Z5353 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2921 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4143 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1336 u94 94),(R (R (R Z4944 u45 45) u79 79) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,Z5526,Z2242,Z2242⟩,⟨(R (R Z3078 u52 52) u64 64),Z6821,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4390 u45 45) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),(R Z5057 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u128 128),(R (R (R Z5709 u45 45) u106 106) u109 109),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3424,Z7060,Z3424,Z3424⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4736 u78 78) u79 79) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1948 u46 46),(R Z5178 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2745 117),Z5958,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3644,(R (R Z7286 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R (R Z7672 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1161,(R Z4873 u78 78),Z1161,Z1161⟩,⟨Z2076,(R (R Z5394 u45 45) u109 109),Z2076,Z2076⟩,⟨(R u121 Z2940 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4216 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z4971 u45 45) u79 79) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,(R Z5549 u106 106),Z2273,Z2273⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6891 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4524 u45 45) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1764 u106 106),(R Z5085 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2602 116),(R (R (R Z5761 u45 45) u106 106) u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3489,(R (R Z7094 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4757 u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1969,(R Z5218 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2762 53),Z6106,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3713,(R (R Z7352 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),(R Z4897 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2152,(R Z5448 u91 91),Z2152,Z2152⟩,⟨(R u57 Z2956 57),Z6737,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u31 31),(R (R Z5012 u79 79) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5570,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u95 Z3257 95),Z6940,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z653,(R (R Z4626 u45 45) u109 109),Z653,Z653⟩,⟨Z1818,(R Z5109 u86 86),Z1818,Z1818⟩,⟨(R u116 Z2701 116),(R (R Z5791 u45 45) u109 109),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3546,(R Z7159 u46 46),Z3546,Z3546⟩⟩,⟨⟨Z970,(R (R Z4789 u78 78) u106 106),Z970,Z970⟩,⟨Z2004,Z5254,Z2004,Z2004⟩,⟨(R u53 Z2820 53),Z6234,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3763,(R Z7431 u47 47),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7523 u94 94),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z4816 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R (R (R Z5319 u45 45) u91 91) u109 109),Z2030,Z2030⟩,⟨(R u116 Z2892 116),(R (R Z6397 u64 64) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z254,(R (R Z4082 u79 79) u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z254⟩,⟨Z1299,(R Z4925 u79 79),Z1299,Z1299⟩,⟨Z2225,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2225,Z2225⟩,⟨(R u121 Z3026 121),Z6785,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4340 u45 45) u91 91) u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u95 Z1594 95),(R Z5036 u79 79),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2484,(R (R Z5682 u45 45) u109 109),Z2484,Z2484⟩,⟨Z3380,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4700,(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨(R u117 Z1900 117),(R Z5161 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R (R Z5828 u45 45) u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3593,(R Z7228 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R (R Z7593 u46 46) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R Z4855 u78 78),Z1100,Z1100⟩,⟨Z2060,Z5368,Z2060,Z2060⟩,⟨(R u57 Z2928 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4170 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1340 u94 94),(R Z4951 u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2248,(R (R Z5534 u45 45) u109 109),Z2248,Z2248⟩,⟨(R u116 Z3098 116),(R Z6840 u94 94),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5725 u45 45) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3451,(R Z7065 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z5192 u86 86),Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6000,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3675,Z7301,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u95 Z1166 95),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2080,Z5406,Z2080,Z2080⟩,⟨(R u121 Z2944 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4223 u45 45) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),(R Z4976 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z5555,Z2278,Z2278⟩,⟨Z3201,(R (R Z6900 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4560 u45 45) u106 106) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1773,(R (R Z5090 u86 86) u91 91),Z1773,Z1773⟩,⟨(R Z2634 u52 52),(R (R (R Z5765 u45 45) u106 106) u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3501,(R Z7108 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4761 u78 78) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1973,(R Z5225 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2782 117),(R Z6130 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3722,(R (R Z7359 u47 47) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R Z4903 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2161 u46 46),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2976 121),Z6743,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4283 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1487 95),(R (R Z5016 u79 79) u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2432,Z5582,Z2432,Z2432⟩,⟨Z3331,(R (R Z6945 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z658,(R (R Z4638 u45 45) u109 109),Z658,Z658⟩,⟨(R u4 Z1831 4),(R Z5114 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2706 116),(R (R Z5795 u45 45) u109 109),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3564,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z982 4),(R Z4793 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2009,(R (R (R Z5269 u45 45) u106 106) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2834 117),Z6273,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3780,(R (R Z7449 u46 46) u94 94),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31748 ok31748)
