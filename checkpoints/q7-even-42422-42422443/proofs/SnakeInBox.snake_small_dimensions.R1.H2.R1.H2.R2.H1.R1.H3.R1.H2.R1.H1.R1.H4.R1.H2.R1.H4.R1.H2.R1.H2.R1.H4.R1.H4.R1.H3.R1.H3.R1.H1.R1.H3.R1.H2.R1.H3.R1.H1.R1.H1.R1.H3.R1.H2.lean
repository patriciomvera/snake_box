import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 3959791659) (lf 119854821228572) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 124803965763596) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 140750106165284) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5033385995) (lf 963864887183458348) (lf 5033385995) (lf 5033385995)) (node (lf 1466531) (lf 963869282746941492) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1022418282294476848) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 140751448539216) (lf 1007675) (lf 1007675))) (node (node (lf 83418980732527781374738436) (lf 117656670568534) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 112157703012428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 6493893502061884063756) (lf 69825364451407) (lf 69825364451407)) (lf 3260687)) (node (node (lf 12751945870) (lf 1144008871808172060) (lf 12751945870) (lf 12751945870)) (node (lf 8486430125394151096454) (lf 9298194958719975735382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108407095464) (lf 990882087907393556) (lf 128108407095464) (lf 128108407095464)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 1144040757645852700) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416656582) (lf 1022418280415428628) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 891816092124102704) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136398098436) (lf 98962489376773) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702859493557) (lf 98964100481076) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 140754334122032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664395965) (lf 140752253861950) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237139) (lf 8926396512) (lf 1237139) (lf 1237139)) (node (lf 1040447) (lf 963883578008715342) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069)) (lf 3244315)) (node (node (lf 1351717) (lf 102260219002908) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 119854821408858) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 7674701299961603538964) (lf 1941707) (lf 1941707)) (lf 3424597))) (node (node (node (lf 581639) (lf 98959536390149) (lf 581639) (lf 581639)) (node (lf 4228259883) (lf 981879282807242796) (lf 4228259883) (lf 4228259883)) (node (lf 101553901350691461298454544) (lf 124804636852246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566549) (lf 990906279042613296) (lf 8389566549) (lf 8389566549))) (node (node (lf 139277) (lf 102263641997370) (lf 139277) (lf 139277)) (node (lf 12819308695) (lf 963872582892437562) (lf 12819308695) (lf 12819308695)) (node (lf 14564376728) (lf 936853182742134846) (lf 14564376728) (lf 14564376728)) (node (lf 1153061709118619838) (lf 120960238469200) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12416393367) (lf 125351842578439) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 117655797940308) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 990910674673270796) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 8412526040113556504708) (lf 112158239719452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 138546787582048) (lf 5302214667) (lf 5302214667)) (node (lf 7315693645) (lf 846773497035620374) (lf 7315693645) (lf 7315693645)) (lf 3490139))) (node (node (node (lf 1253509) (lf 6442680327) (lf 1253509) (lf 1253509)) (node (lf 7583703081) (lf 1135001672419639340) (lf 7583703081) (lf 7583703081)) (node (lf 14698569923) (lf 1022418281489170468) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 1153035866164822072) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 113258624122958) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119913) (lf 102262635364410) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 1044959922079203408) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 12550627467) (lf 139646433427461) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 126451891093588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 7674701296663068655630) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)) (node (node (lf 3825606697) (lf 7516880924) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1022395190134030348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1153018271965249562) (lf 8523735143) (lf 8523735143)) (lf 3539301)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 126450683084828) (lf 11611234443) (lf 11611234443)) (node (lf 61029271347279) (lf 1022408384407977998) (lf 61029271347279) (lf 61029271347279)) (node (lf 958547) (lf 846773498109362214) (lf 958547) (lf 958547))) (node (node (lf 13624254603) (lf 1026915281966759980) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9371927873127721943092) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 138001327194160) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 14765490270) (lf 2056379) (lf 2056379))) (node (node (lf 810731505810817156) (lf 1144031962022789206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399665325) (lf 9371972922318135263308) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690018385) (lf 6051198665889813790732) (lf 53332690018385) (lf 53332690018385)) (lf 3227925)) (node (node (lf 794653) (lf 98961684070428) (lf 794653) (lf 794653)) (node (lf 4899528773) (lf 1135024762164019286) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 7231916391796985692180) (lf 892971) (lf 892971)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 138546787581980) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074416623758) (lf 1022431474555158548) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056419) (lf 103365904941104) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 98964972896308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 918836586081779770) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1022431476971077688) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345000124) (lf 891820484667686980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 8926462048) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 113257751511118) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 972880883000999948) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 55528894341157) (lf 1035930175722176540) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 1144034160576233562) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 1153029266679037972) (lf 1958059) (lf 1958059)) (lf 3359063))) (node (node (node (lf 1630343) (lf 113258623778844) (lf 1630343) (lf 1630343)) (node (lf 4228210703) (lf 94566053740588) (lf 4228210703) (lf 4228210703)) (node (lf 941365585509941392) (lf 1022413882771505178) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 8560262124484747264048) (lf 7852433461) (lf 7852433461))) (node (node (lf 663569) (lf 927853682350473292) (lf 663569) (lf 663569)) (node (lf 16577405079) (lf 981886981401952314) (lf 16577405079) (lf 16577405079)) (node (lf 1794139) (lf 124809335308356) (lf 1794139) (lf 1794139)) (node (lf 17249059068) (lf 1153049061915164752) (lf 17249059068) (lf 17249059068))) (node (node (lf 14564139161) (lf 1144039658604183652) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 1135026961187029076) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1153049057351761932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327)) (node (node (lf 11342766243) (lf 981897974504865820) (lf 11342766243) (lf 11342766243)) (node (lf 14698520779) (lf 9371981942711529554020) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 103364160110614) (lf 7315497005) (lf 7315497005)) (lf 3318163))) (node (node (node (lf 1384593) (lf 8926396444) (lf 1384593) (lf 1384593)) (node (lf 11879645328) (lf 1035922480349102124) (lf 11879645328) (lf 11879645328)) (node (lf 48933972254741) (lf 936838889090973732) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 140749837156408) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 9060483156) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 9372080998813587701818) (lf 12416622761) (lf 12416622761)) (node (lf 16913244378) (lf 124809335472216) (lf 16913244378) (lf 16913244378)) (lf 3260681)) (node (node (lf 981886983751221386) (lf 1144052852743716988) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 138546787582036) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 882783598598979598) (lf 66527500754985) (lf 66527500754985)) (lf 3408193)) (node (node (lf 11879653543) (lf 981902372551442460) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040495) (lf 140750106083354) (lf 1040495) (lf 1040495)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 139646433230876) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 1022424877082640398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 140752253665318) (lf 974899) (lf 974899))) (node (node (lf 7453250302387237781643) (lf 1135001673023848492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716797751741530148) (lf 98964100350004) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 208915598884980) (lf 882809986878046270) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1252013892092182534) (lf 119855827910746) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916332548268) (lf 963883575726997582) (lf 103916332548268) (lf 103916332548268)) (node (lf 1585320401457315920) (lf 1153002877862707212) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162391)) (node (node (lf 1335331) (lf 1026919677798285340) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 119854284406874) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 846777894947979284) (lf 811083) (lf 811083)) (lf 3490125))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (node (lf 130304812884133) (lf 7600896322462261133356) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434573) (lf 1044959918052671508) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 990896383437815856) (lf 1728691) (lf 1728691))) (node (node (lf 9961593089371192508422) (lf 918836587491065914) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6936804533563976614036) (lf 927843785873408058) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426865737) (lf 140752723574840) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 140752253911108) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893719) (lf 138546787385351) (lf 5972893719) (lf 5972893719)) (node (lf 516145) (lf 113257751642190) (lf 516145) (lf 516145)) (node (lf 134705812644005) (lf 990896381021896716) (lf 134705812644005) (lf 134705812644005)) (lf 3195173)) (node (node (lf 125905424130211) (lf 1144016568389681180) (lf 125905424130211) (lf 125905424130211)) (node (lf 8560262142083443769540) (lf 1135032458745249888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1663147) (lf 1153040261795479572) (lf 1663147) (lf 1663147)) (lf 3211609))) (node (node (node (lf 335897) (lf 117653515763717) (lf 335897) (lf 335897)) (node (lf 11142328850567259275278) (lf 963864886311043116) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1728595) (lf 1022425977399590938) (lf 1728595) (lf 1728595)) (node (lf 138554908639412) (lf 140749300285488) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14026940559) (lf 112159112429644) (lf 14026940559) (lf 14026940559)) (node (lf 855785096216887446) (lf 102262098362426) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 1022435875957178438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105596) (lf 127558113624158) (lf 2105596) (lf 2105596))) (node (node (lf 32437539397643) (lf 1135033558256893957) (lf 32437539397643) (lf 32437539397643)) (node (lf 55531042086981) (lf 8053850196) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 7674584203072756809742) (lf 135805324288199) (lf 135805324288199)) (lf 3424565)) (node (node (lf 1384489) (lf 113257751363612) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1135033558256975974) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 990910675344359446) (lf 16980484301) (lf 16980484301)) (lf 3473761))) (node (node (node (lf 1646761) (lf 9060679708) (lf 1646761) (lf 1646761)) (node (lf 3557187619) (lf 837768493180338228) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623764) (lf 1044959919126413348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66527500640313) (lf 140750240579646) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 8926462036) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1135019264605585484) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 140752723837016) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 1946329101) (lf 927836086473162780) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 981902374564741206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 990910674807488526) (lf 66527500738601) (lf 66527500738601)) (lf 3522881)) (node (node (lf 12416524453) (lf 117655261069340) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 792710508485935116) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 990910675612794906) (lf 17114718415) (lf 17114718415)) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 1135032458745249820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858267791) (lf 1022435872199081998) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 8560118009296671146032) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42333143965709) (lf 927840488210939956) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916265447603) (lf 1026919678603984948) (lf 103916265447603) (lf 103916265447603)) (node (lf 972895731106496662) (lf 1044959919931719728) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719069) (lf 990910678028714046) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118207768879251) (lf 125353251864672) (lf 118207768879251) (lf 118207768879251)) (node (lf 138551150149804) (lf 113257751412814) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 7010555458514021908492) (lf 1876195) (lf 1876195)) (lf 3293463)) (node (node (lf 11476967587) (lf 1135006070465789980) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 8486529214475047567450) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 855787293226024980) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260753))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 918828888426643500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 1022425977131155478) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 990899681972748336) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 102261024309253) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1135009369000935482) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 15235514556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 115457101795695841518534718) (lf 1153049061244076102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 466969) (lf 139647037456480) (lf 466969) (lf 466969)) (node (lf 5033730115) (lf 1144027563506466894) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1153029266142167052) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863)) (node (node (lf 125906229502117) (lf 981896874993221660) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107537483) (lf 1144040757645852768) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 1153049057888632852) (lf 8389533805) (lf 8389533805)) (lf 3359067))) (node (node (node (lf 1253511) (lf 119855693643804) (lf 1253511) (lf 1253511)) (node (lf 401449) (lf 981879284820557868) (lf 401449) (lf 401449)) (node (lf 6107586579) (lf 1044959918455324698) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 140750106329144) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1144026464464650316) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 1026922977138868282) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126020867820241098) (lf 140752723689542) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 10404224881745549475850) (lf 138547391594608) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97926681115943860034904068) (lf 125351842578516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 1153018271159943182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)) (node (node (lf 7046766631) (lf 119852807913500) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 138546787582064) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 1153049058022850582) (lf 7584211047) (lf 7584211047)) (lf 3391845))) (node (node (node (lf 1812045835) (lf 139647037456412) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 927840486801653812) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 140750777450566) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 46732801122323) (lf 117656804655190) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 981896875395989580) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701911) (lf 17181925596) (lf 69825498701911) (lf 69825498701911)) (lf 3326221)) (node (node (lf 12819062927) (lf 94564442800156) (lf 12819062927) (lf 12819062927)) (node (lf 127007486173379) (lf 1135024762163822678) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541542568) (lf 6789077440436839301140) (lf 128108541542568) (lf 128108541542568)) (lf 3195205)) (node (node (lf 15637881001) (lf 119853210615836) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1022424876948422668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 1153049058291286042) (lf 62129454063665) (lf 62129454063665)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 90119) (lf 90119)) (node (lf 483371) (lf 1135026961187029020) (lf 483371) (lf 483371)) (node (lf 44535523139599) (lf 1044959917515800588) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312604388730732592) (lf 7674701308757696561188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9597722763) (lf 94564442800133) (lf 9597722763) (lf 9597722763)) (node (lf 1466515) (lf 963869284357554228) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 103365904982064) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072827) (lf 120960776110168) (lf 2072827) (lf 2072827))) (node (node (lf 83418980840614172431630340) (lf 117656804786262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 112158239883340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 7010402336126691033100) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)) (node (node (lf 12751913102) (lf 837768490630152220) (lf 12751913102) (lf 12751913102)) (node (lf 8486466154191170060422) (lf 117655798153302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 6494001592850987663380) (lf 909421) (lf 909421)) (lf 3211591))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 8053981212) (lf 103915460059301) (lf 103915460059301)) (node (lf 936862535504150670) (lf 124807187431444) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023651) (lf 936852088397889584) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835723) (lf 98964972765236) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 124807187726392) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 140750239809598) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642899) (lf 7516979207) (lf 14429642899) (lf 14429642899)) (node (lf 8523341883) (lf 981897976518230094) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 8560117989505461846028) (lf 59930430971941) (lf 59930430971941)) (lf 3277083)) (node (node (lf 29140078338083) (lf 963872580610506780) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012103) (lf 1135026961187209306) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 990896381558767636) (lf 1941675) (lf 1941675)) (lf 3473749))) (node (node (node (lf 1171591) (lf 98959536390151) (lf 1171591) (lf 1171591)) (node (lf 3288686607) (lf 94564443127852) (lf 3288686607) (lf 3288686607)) (node (lf 101553901350691461164236816) (lf 1044959918186889238) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566517) (lf 1153035865627951152) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 102263507845178) (lf 3288473613) (lf 3288473613)) (node (lf 16577454265) (lf 9298122885732774887482) (lf 16577454265) (lf 16577454265)) (node (lf 119311374549144) (lf 1022425980218163268) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118554302) (lf 1044956073788506192) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14563877015) (lf 125353252028516) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 119853210615892) (lf 14161600707) (lf 14161600707)) (node (lf 65428391796839) (lf 1153040261258608652) (lf 65428391796839) (lf 65428391796839)) (lf 3522861)) (node (node (lf 8412526040113757855876) (lf 1144026463994478620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521091) (lf 139646433427552) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 990888685111476246) (lf 7315693613) (lf 7315693613)) (lf 3539291))) (node (node (node (lf 1384581) (lf 9060483100) (lf 1384581) (lf 1384581)) (node (lf 97318323159184) (lf 1144008871808598060) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569875) (lf 124807187562532) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 990910677626060856) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 1135020364721520718) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1135009369001164858) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766861) (lf 140751447810128) (lf 139103053766861) (lf 139103053766861)) (lf 3178761)) (node (node (lf 14698111115) (lf 139646903238776) (lf 14698111115) (lf 14698111115)) (node (lf 1026930679425286276) (lf 8053981268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 1153025967741452302) (lf 66527500755045) (lf 66527500755045)) (lf 3522875)) (node (node (lf 7046832169) (lf 8053751836) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1022398488668962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 990893083426488346) (lf 7449927759) (lf 7449927759)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 7516979228) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 1022413881966198798) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 1153018272770555942) (lf 958515) (lf 958515))) (node (node (lf 10403045515) (lf 1035922481221517356) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579221) (lf 1026919677798645812) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038389123694614) (lf 855780692867924016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 17181671612) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 119853210615813) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100906021045) (lf 1135019264605814860) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338137) (lf 7231790286609372577804) (lf 6510338137) (lf 6510338137)) (lf 3277077)) (node (node (lf 794649) (lf 963869282075574300) (lf 794649) (lf 794649)) (node (lf 5436416071) (lf 1144031961552978006) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 7674638249566820237332) (lf 909411) (lf 909411)) (lf 3375437))) (node (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 139646433427484) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 1022435872601735188) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056403) (lf 1044938479454978096) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 98964972961844) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 9298077849736501100602) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445872513899808129212) (lf 1153030369411907652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910037) (lf 8053850119) (lf 1677910037) (lf 1677910037)) (node (lf 2089151) (lf 1135020364117311566) (lf 2089151) (lf 2089151)) (node (lf 107598678076771388835266596) (lf 120958896668684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 88253503491431971867082756) (lf 102262098051100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 1035953265466703968) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 1153030366190682132) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 204817) (lf 5637373957) (lf 204817) (lf 204817)) (node (lf 4228177935) (lf 1135001672419541036) (lf 4228177935) (lf 4228177935)) (node (lf 114912791199888) (lf 1022418280818081818) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980549861) (lf 1153040263674527792) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436219409) (lf 112156629106693) (lf 5436219409) (lf 5436219409)) (node (lf 12819259559) (lf 9298140900131284402234) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844703002698) (lf 124807723860036) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249059068) (lf 120960775340120) (lf 17249059068) (lf 17249059068))) (node (node (lf 1269787) (lf 1144039658134208519) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 125351037239380) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 6493920524759159963662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506479)) (node (node (lf 15503532199) (lf 113256140750876) (lf 15503532199) (lf 15503532199)) (node (lf 13758980235) (lf 1144039658134306916) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 140750106050582) (lf 16980484325) (lf 16980484325)) (lf 3375457))) (node (node (node (lf 1646737) (lf 8053293061) (lf 1646737) (lf 1646737)) (node (lf 97318323159184) (lf 94566053969964) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327403610133) (lf 1022431475628900388) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023639) (lf 972881985733853246) (lf 2023639) (lf 2023639))) (node (node (lf 10403111059) (lf 125353251864660) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 927853679867445324) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944780) (lf 124809066037336) (lf 138553297944780) (lf 138553297944780)) (lf 3293449)) (node (node (lf 1946378261) (lf 810742494416699420) (lf 1946378261) (lf 1946378261)) (node (lf 47834057990211) (lf 1144052852273938516) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642341) (lf 1153029266276384782) (lf 66528037642341) (lf 66528037642341)) (lf 3440961)) (node (node (lf 12416524455) (lf 117654187327516) (lf 12416524455) (lf 12416524455)) (node (lf 130306960662733) (lf 1022408384273760268) (lf 130306960662733) (lf 130306960662733)) (node (lf 909391) (lf 1153025968546758682) (lf 909391) (lf 909391)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1035953265466703900) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 1022425976594284558) (lf 114912858300615) (lf 114912858300615)) (node (lf 811091) (lf 846777896827027504) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1135001673158066220) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530132) (lf 1135006070466150452) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441649815) (lf 120958091026480) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598884972) (lf 1153029269497610302) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10256777027746147745798) (lf 1026940570734198874) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 138551150198964) (lf 113256140800078) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 1153003977374351372) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 2617548835) (lf 1035926877187244060) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 119854821277786) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 7969822183543728963604) (lf 811051) (lf 811051)) (lf 3457359))) (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 837764095133827116) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 140752723279892) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056518695862450) (lf 855780692532379696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13892722831) (lf 927843786745823290) (lf 13892722831) (lf 13892722831)) (node (lf 9002857885867424759972) (lf 102261024522298) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865689) (lf 124807724630084) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902529086) (lf 1153049061109858372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 204821) (lf 139646433230853) (lf 204821) (lf 204821)) (node (lf 466993) (lf 1135020364117442638) (lf 466993) (lf 466993)) (node (lf 128108474179749) (lf 855760901323079692) (lf 128108474179749) (lf 128108474179749)) (lf 3260709)) (node (node (lf 99517413499043) (lf 927853678659469340) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1144039658134208608) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 1044956069761974292) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3227993))) (node (node (node (lf 598041) (lf 117656670355484) (lf 598041) (lf 598041)) (node (lf 1450033) (lf 9298122878036193493036) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1022431474957811738) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1153049059767681072) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 112159112495180) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270054) (lf 102262635233338) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 124809335324742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 17181671518) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442059) (lf 1135033558256893959) (lf 50029725442059) (lf 50029725442059)) (node (lf 97926090784102505085681668) (lf 138546787385428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 1153012773601722382) (lf 128108608413863) (lf 128108608413863)) (lf 3473717)) (node (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1144040757645934694) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 120956346155030) (lf 16980484269) (lf 16980484269)) (lf 3490145))) (node (node (node (lf 7379454317793767374980) (lf 138547391594524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840803) (lf 7600977391653600460852) (lf 3959840803) (lf 3959840803)) (node (lf 102762974708232082422267924) (lf 1022418281623388198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164312) (lf 972885284268736580) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161240211) (lf 139646903238740) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1144026463994544204) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 15235514462) (lf 53332690034767) (lf 53332690034767)) (lf 3244301)) (node (node (lf 1279038238836817932) (lf 94563637493788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821732469624815622) (lf 1026938369496318038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 140752253468686) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 15637749925) (lf 117655797940252) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 1022418279878557708) (lf 130306960629901) (lf 130306960629901)) (node (lf 139654017630414) (lf 1153040262198132762) (lf 139654017630414) (lf 139654017630414)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292748) (lf 1144039658134208540) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967695) (lf 124809334865934) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 1153022671488221232) (lf 2023669) (lf 2023669))) (node (node (lf 42334217805837) (lf 98964972666932) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 1026919679140855860) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 140749300326448) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224719037) (lf 972881979425620030) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253527) (lf 125351037239303) (lf 1253527) (lf 1253527)) (node (lf 1564735) (lf 1135020364117213262) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 7674638245168773726220) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 12013838499) (lf 1144013269854748700) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 9371972930014716657754) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 972880883537870868) (lf 1958125) (lf 1958125)) (lf 3342673))) (node (node (node (lf 122887) (lf 94560953008133) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 8043708252224643252268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 1022431474689376278) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131093) (lf 1153029268558086192) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973581) (lf 102261024309255) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 8043744288718243676218) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 127558584074344) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358953151) (lf 990910679236673616) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 729113) (lf 1035953267547095140) (lf 729113) (lf 729113)) (node (lf 97322144410151951708749891) (lf 117654187327572) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 1153030365653811212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375405)) (node (node (lf 6641602578041397330052) (lf 112156629106716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996939) (lf 8053981280) (lf 5167996939) (lf 5167996939)) (node (lf 7584194637) (lf 1153006177068728342) (lf 7584194637) (lf 7584194637)) (lf 3391835))) (node (node (node (lf 1384583) (lf 119852807454727) (lf 1384583) (lf 1384583)) (node (lf 401425) (lf 1026915279752134700) (lf 401425) (lf 401425)) (node (lf 14698602707) (lf 140752723329050) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 1153025970560024632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 113258623926350) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 1026922977675739194) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020867820241050) (lf 1022435876628267088) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3449251)) (node (node (lf 10404368996933625331722) (lf 139646903238768) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125907571876035) (lf 125352379449428) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 1153022669206519822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)) (node (node (lf 3288670245) (lf 6443139100) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 139646433427568) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 846773497304055834) (lf 8523751535) (lf 8523751535)) (lf 3424613))) (node (node (node (lf 2885787659) (lf 810742499852582956) (lf 2885787659) (lf 2885787659)) (node (lf 12148170915) (lf 98962489638964) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1022435873809694758) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 972891881338503248) (lf 1024123) (lf 1024123))) (node (node (lf 46731190542357) (lf 1026938371710943318) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 8486484170782192386124) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 127558583386206) (lf 69825498701903) (lf 69825498701903)) (lf 3162383)) (node (node (lf 12819030159) (lf 1026915279751708700) (lf 12819030159) (lf 12819030159)) (node (lf 127008023044291) (lf 1144031961552781398) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 1153003977911222292) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260741)) (node (node (lf 1400875) (lf 1026940568519524380) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1022425976460066828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 1153012775078117412) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (node (lf 11611234467) (lf 1144034160575987740) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 140752723214348) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 1153025969217847332) (lf 974965) (lf 974965))) (node (node (lf 10403029131) (lf 94566926254124) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 9371909858729212428340) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 124807187660848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 118759873036376) (lf 2089211) (lf 2089211))) (node (node (lf 810731505810817156) (lf 117656670634070) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 1135019264605683788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756520526) (lf 7305550241306580729868) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178773)) (node (node (lf 104463940632718) (lf 918833285130780700) (lf 104463940632718) (lf 104463940632718)) (node (lf 8486466157489704943750) (lf 1135024762163953750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 846773496901402644) (lf 893027) (lf 893027)) (lf 3227975))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 138546787516444) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781587041621250719886) (lf 1022424877485293588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 972880885416919088) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 98962489376775) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025317) (lf 7600977394952135344186) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 1022424879901212728) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 1153049060707205182) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 9060614240) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 9298140911126400680014) (lf 1564859) (lf 1564859)) (node (lf 57731139018789) (lf 1153022669072302092) (lf 57731139018789) (lf 57731139018789)) (lf 3375389)) (node (node (lf 55528357437477) (lf 981886979388424220) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399365) (lf 1144034160576168026) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 1153025968144105492) (lf 1958115) (lf 1958115)) (lf 3490133))) (node (node (node (lf 1237127) (lf 102263641554972) (lf 1237127) (lf 1237127)) (node (lf 3288653839) (lf 1026915279752036396) (lf 3288653839) (lf 3288653839)) (node (lf 114912791199944) (lf 140752723296278) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852564565) (lf 990910677089189936) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 981886979791339578) (lf 12416508055) (lf 12416508055)) (node (lf 119311374549144) (lf 1022431477776384068) (lf 119311374549144) (lf 119311374549144)) (node (lf 1148555360443678910) (lf 140752254009424) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393365) (lf 1135032459349426276) (lf 12416393365) (lf 12416393365)) (node (lf 14161633475) (lf 1026940568519524436) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1044956069225103372) (lf 57731273252903) (lf 57731273252903)) (lf 3359023)) (node (node (lf 1368103) (lf 113255335444508) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1144052852273938528) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 1153018271696814102) (lf 8389501005) (lf 8389501005)) (lf 3162463))) (node (node (node (lf 1646725) (lf 125353251864604) (lf 1646725) (lf 1646725)) (node (lf 11879678120) (lf 1026915281094344748) (lf 11879678120) (lf 11879678120)) (node (lf 981902380672499858) (lf 1022424878559035428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089207) (lf 1153040264211398712) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 6443139077) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1144016568390123578) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944780) (lf 140752723771472) (lf 138553297944780) (lf 138553297944780)) (lf 3211529)) (node (node (lf 14698373275) (lf 139646433427463) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878448541828) (lf 138546787516500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 7305793436785970806798) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 7046897705) (lf 138546787287068) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 1022399588180606988) (lf 121509793849485) (lf 121509793849485)) (node (lf 909415) (lf 1153022670011826202) (lf 909415) (lf 909415)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 8053850140) (lf 12550758539) (lf 12550758539)) (node (lf 52232104534087) (lf 1022418280012775438) (lf 52232104534087) (lf 52232104534087)) (node (lf 974947) (lf 1153022670817132582) (lf 974947) (lf 974947))) (node (node (lf 11476885643) (lf 94566926385196) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 1035926877187604532) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 1022424879364341808) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 17181409374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 98966248267908) (lf 119855693693018) (lf 98966248267908) (lf 98966248267908)) (node (lf 139100906021037) (lf 1144026463994773580) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 990873291277369356) (lf 6510338129) (lf 6510338129)) (lf 3293461)) (node (node (lf 794641) (lf 981883680853491740) (lf 794641) (lf 794641)) (node (lf 5973286983) (lf 9372081014206750490710) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 990888684977258516) (lf 909387) (lf 909387)) (lf 3440973))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 103915728511117) (lf 1144052852273938460) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 124809334915092) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 140750106263600) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401540) (lf 1135006071070359604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460757) (lf 927843784262795322) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426882121) (lf 124809335210040) (lf 66526426882121) (lf 66526426882121)) (node (lf 9335178535360133824700) (lf 936856480941473860) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 204823) (lf 9060679776) (lf 204823) (lf 204823)) (node (lf 4228325425) (lf 1144027563506270286) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132901) (lf 140750105968652) (lf 130307766132901) (lf 130307766132901)) (lf 3277089)) (node (node (lf 88255274378863047984037892) (lf 102262634922012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 125351842578528) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 990906277163565076) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 335889) (lf 8926167068) (lf 335889) (lf 335889)) (node (lf 11142328850567661961254) (lf 963864884700430380) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912791167120) (lf 124807187480602) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549813) (lf 120958090985520) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956877) (lf 112159112298572) (lf 9731956877) (lf 9731956877)) (node (lf 12819161239) (lf 1026922976333529146) (lf 12819161239) (lf 12819161239)) (node (lf 12765696389844703002650) (lf 1044959921273897028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249059068) (lf 140752254074968) (lf 17249059068) (lf 17249059068))) (node (node (lf 32437539397651) (lf 1144039658738401380) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 126450683084884) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 1153002877996924942) (lf 131407277777095) (lf 131407277777095)) (lf 3375413)) (node (node (lf 15503515811) (lf 1026933971449659420) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 1135032458745413732) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 1153029266813255702) (lf 15906676941) (lf 15906676941)) (lf 3408225))) (node (node (node (lf 1384601) (lf 8926461980) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 1144008871808729132) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 936838890701586468) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528440295513) (lf 120959031279678) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 125353386082388) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 927853681478058060) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944780) (lf 1044959922616074328) (lf 138553297944780) (lf 138553297944780)) (lf 3326217)) (node (node (lf 1946378253) (lf 837764092583575580) (lf 1946378253) (lf 1946378253)) (node (lf 56630687948871) (lf 981902372954128470) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 1153030365788028942) (lf 62129454227529) (lf 62129454227529)) (lf 3473729)) (node (node (lf 15637749927) (lf 1026938369496236060) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 792710506875322380) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 990899680496353306) (lf 17114718439) (lf 17114718439)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 125351842578460) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 936826794463068174) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 7674674293757002055728) (lf 811059) (lf 811059))) (node (node (lf 42333143932939) (lf 1144008872278605868) (lf 42333143932939) (lf 42333143932939)) (node (lf 11363716796102272647188) (lf 1144013269855109172) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804250415255) (lf 124809335144496) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756268) (lf 7969930293024530235454) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1252047977019793414) (lf 119855693889626) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 138551150198956) (lf 1026933971449708622) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 1153006176397639692) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 2885984291) (lf 98963563118620) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 1135026961187078234) (lf 7047028805) (lf 7047028805)) (node (lf 1007659) (lf 990893083023835156) (lf 1007659) (lf 1007659)) (lf 3178833))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 918828887621337132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 1022407285433204758) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 1153025970023153712) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 102263507550266) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424759956) (lf 1026922976333430842) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 124808529936464) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 1153035867104346182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410069) (lf 139646903238752) (lf 3825410069) (lf 3825410069)) (node (lf 175926021652528) (lf 1144027563506401358) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705543946405) (lf 1153025967607234572) (lf 134705543946405) (lf 134705543946405)) (lf 3309861)) (node (node (lf 125905692565667) (lf 112155823800348) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302231115) (lf 126451354222688) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 140752253517844) (lf 1941613) (lf 1941613)) (lf 3277145))) (node (node (node (lf 598057) (lf 117653515763719) (lf 598057) (lf 598057)) (node (lf 401453) (lf 981879283209945132) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 1022435873004388378) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 936852088934760504) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 1135019265209892940) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287270038) (lf 1135009369001033786) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510733439131) (lf 124807858077766) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 140753059414120) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 8053981189) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 139646433230932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 846773496498749454) (lf 131407143297191) (lf 131407143297191)) (lf 3522869)) (node (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 1135033558257041510) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 140752253534230) (lf 15906480301) (lf 15906480301)) (lf 3514795))) (node (node (node (lf 1138699) (lf 139646903238684) (lf 1138699) (lf 1138699)) (node (lf 3959840787) (lf 918833286473154612) (lf 3959840787) (lf 3959840787)) (node (lf 12544308434414017740820) (lf 1022424878693253158) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164280) (lf 120959433932868) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7748434236364146507923) (lf 117654187327493) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 963882476886474828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 127558584336488) (lf 69825498701915) (lf 69825498701915)) (lf 3260685)) (node (node (lf 10403111055) (lf 963864884028997660) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821735768226848774) (lf 117655261151318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 140747018584078) (lf 66528037642281) (lf 66528037642281)) (lf 3490115)) (node (node (lf 12416589993) (lf 1135024762163740700) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 124807187365900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 140752253567002) (lf 62129856913489) (lf 62129856913489)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 126451354222620) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 113813078204559) (lf 1044959917650018318) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 855787295105073200) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 963869285229969460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447589) (lf 1035926877858742324) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 140752723509296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653501) (lf 1153040264614051902) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429659287) (lf 126452897726560) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 963883576398102606) (lf 516155) (lf 516155)) (node (lf 1859779) (lf 990888684440387596) (lf 1859779) (lf 1859779)) (lf 3162395)) (node (node (lf 12013887651) (lf 918836583665713180) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 1035947769116541018) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 120958896734228) (lf 1941731) (lf 1941731)) (lf 3375445))) (node (node (node (lf 188423) (lf 94566925828124) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 927836087681400876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1022435872735952918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 1153030368069730352) (lf 8121131061) (lf 8121131061))) (node (node (lf 139279) (lf 1026922978548154426) (lf 139279) (lf 139279)) (node (lf 12819308723) (lf 963872581281824826) (lf 12819308723) (lf 12819308723)) (node (lf 14564376776) (lf 17181728956) (lf 14564376776) (lf 14564376776)) (node (lf 141304358887615) (lf 972891875030270032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 1026938369496236116) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 990906276626694156) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391789)) (node (node (lf 8412490009117514285188) (lf 1035940071326973980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302214723) (lf 138546787516512) (lf 5302214723) (lf 5302214723)) (node (lf 7584194605) (lf 1153011674626949142) (lf 7584194605) (lf 7584194605)) (lf 3440987))) (node (node (node (lf 1646727) (lf 6442680325) (lf 1646727) (lf 1646727)) (node (lf 925745) (lf 94565516967980) (lf 925745) (lf 925745)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 990899682509619256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 113258758144078) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9298185936127558189114) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 124809335406672) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3514795)) (node (node (lf 12550627475) (lf 139647037456496) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 1135032458745249876) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 140750105985038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)) (node (node (lf 3825541157) (lf 125351037141020) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1144052852273938544) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 7010555466210603302938) (lf 7584211023) (lf 7584211023)) (lf 3457381))) (node (node (node (lf 5033271307) (lf 837764097616855084) (lf 5033271307) (lf 5033271307)) (node (lf 12148170899) (lf 98964100251700) (lf 12148170899) (lf 12148170899)) (node (lf 65427317923927) (lf 124809335062566) (lf 65427317923927) (lf 65427317923927)) (node (lf 1040507) (lf 120960239239248) (lf 1040507) (lf 1040507))) (node (node (lf 46732801187861) (lf 1026938371845161046) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 9371927886321861476428) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 17181728862) (lf 52232909938767) (lf 52232909938767)) (lf 3211535)) (node (node (lf 10335993998) (lf 94565516541980) (lf 10335993998) (lf 10335993998)) (node (lf 127008023109831) (lf 1026938370838528086) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 1153006176934510612) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293509)) (node (node (lf 368683) (lf 1035947767908483100) (lf 368683) (lf 368683)) (node (lf 8707854107422429315212) (lf 1022431474018287628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 846773497975144484) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3482023))))) (node (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 125351037239324) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 1022407284896333838) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 1153049058962374692) (lf 958563) (lf 958563))) (node (node (lf 11476770955) (lf 94564442800135) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 981883681256456244) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 103365905178672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 140751985410136) (lf 2056411) (lf 2056411))) (node (node (lf 83572884127876) (lf 117656804851798) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 1144026463994642508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357932668993614) (lf 639588119208902668) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195157)) (node (node (lf 237593) (lf 927840484519739420) (lf 237593) (lf 237593)) (node (lf 1646665) (lf 1144031961552912470) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 7010555462912068419604) (lf 893003) (lf 893003)) (lf 3260743))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 139646433361948) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656526) (lf 1022425976996937748) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023603) (lf 120958896963632) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 1026919680013271092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 918836585008037946) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 1022425979412856888) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345131196) (lf 7674737355146901635140) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1761431) (lf 8053850117) (lf 1761431) (lf 1761431)) (node (lf 17114325179) (lf 113257214640206) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 855787292689154060) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178785)) (node (node (lf 55528894308389) (lf 102261024309276) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 1135026961187274842) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 990899680093700116) (lf 1958091) (lf 1958091)) (lf 3539285))) (node (node (node (lf 1368199) (lf 112159112134684) (lf 1368199) (lf 1368199)) (node (lf 4228259855) (lf 94565516869676) (lf 4228259855) (lf 4228259855)) (node (lf 941365585509941392) (lf 1022407285701640218) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 972874282844225584) (lf 7852564533) (lf 7852564533))) (node (node (lf 401425) (lf 1144016568860000314) (lf 401425) (lf 401425)) (node (lf 16577405095) (lf 981886980865081402) (lf 16577405095) (lf 16577405095)) (node (lf 14564262040) (lf 1022435875822960708) (lf 14564262040) (lf 14564262040)) (node (lf 17249059068) (lf 140751447769168) (lf 17249059068) (lf 17249059068))) (node (node (lf 14563877013) (lf 1144039658134208517) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 119854821228628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 140752253452300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408175)) (node (node (lf 10847144904496058220550) (lf 963883575726948380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 1035953266674679908) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 1153022669743390742) (lf 8389500973) (lf 8389500973)) (lf 3277151))) (node (node (node (lf 1253521) (lf 126450682527751) (lf 1253521) (lf 1253521)) (node (lf 11879678096) (lf 9371972904725949218860) (lf 11879678096) (lf 11879678096)) (node (lf 48933972369429) (lf 1022425978070679588) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 140752253812792) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 8926265428) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 1144016568390189114) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832845004) (lf 140751448006736) (lf 14832845004) (lf 14832845004)) (lf 3227913)) (node (node (lf 120409073868939) (lf 139647037456504) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878649892996) (lf 139646433362004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 7674728318260832927758) (lf 66528037642343) (lf 66528037642343)) (lf 3375425)) (node (node (lf 11342766245) (lf 139646433132572) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1022401787203895308) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 972880883940524058) (lf 8523735119) (lf 8523735119)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 138546787385372) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 124807187382286) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 891803991993270310) (lf 974931) (lf 974931))) (node (node (lf 13624369291) (lf 94566926450732) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 98963563479092) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 936845486160740400) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 140753059151976) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 119853210615815) (lf 1237015) (lf 1237015)) (node (lf 139100905971885) (lf 1144026463994839116) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 8559955859918876213260) (lf 6510288977) (lf 6510288977)) (lf 3326229)) (node (node (lf 1297089471120080912) (lf 98962489376796) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 7047028807) (lf 1026940568519573594) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1153018271562596372) (lf 909355) (lf 909355)) (lf 3457357))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 810742497369554988) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 124804502634516) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 927843785336537146) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 1044959920468590648) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 1153035866970128452) (lf 2089087) (lf 2089087))) (node (node (lf 3825410071) (lf 138546787385349) (lf 3825410071) (lf 3825410071)) (node (lf 516153) (lf 9371972923417646891086) (lf 516153) (lf 516153)) (node (lf 134705812644037) (lf 7674701295563557027852) (lf 134705812644037) (lf 134705812644037)) (lf 3178789)) (node (node (lf 88255274414891845003001860) (lf 1135009369000722460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 125352379449440) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 1153035863748902932) (lf 2056395) (lf 2056395)) (lf 3178841))) (node (node (node (lf 598033) (lf 5637373959) (lf 598033) (lf 598033)) (node (lf 11142328850567661961230) (lf 963864885774172204) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912656949392) (lf 1022424877887946778) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443547829) (lf 140752253747248) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456911) (lf 112156629106695) (lf 11879456911) (lf 11879456911)) (node (lf 16577257623) (lf 1035930175722487866) (lf 16577257623) (lf 16577257623)) (node (lf 12765696389844702937114) (lf 1022431477910601798) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105598) (lf 140751984640088) (lf 2105598) (lf 2105598))) (node (node (lf 50029725442067) (lf 126452763656294) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505183301) (lf 7516979284) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1153003977508569102) (lf 131407277777063) (lf 131407277777063)) (lf 3391797)) (node (node (lf 1035920284480454790) (lf 113257214492700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698537163) (lf 1144039658134372452) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 1153035863883120662) (lf 15906676909) (lf 15906676909)) (lf 3440993))) (node (node (node (lf 1646745) (lf 8053293063) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 1144008871808794668) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 1022435873675477028) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 66528440164409) (lf 1044939579771912254) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14161207443) (lf 8926396500) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 112156629172300) (lf 1531963) (lf 1531963)) (node (lf 16913244364) (lf 140751984681048) (lf 16913244364) (lf 16913244364)) (lf 3178765)) (node (node (lf 15944730714125) (lf 918828887084204060) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 981902374027870294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1153035863346249742) (lf 66527500738633) (lf 66527500738633)) (lf 3506497)) (node (node (lf 11879653541) (lf 1035945568885194780) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1022413881831981068) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1153035864151556122) (lf 16040911055) (lf 16040911055)) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 11068262641749675245580) (lf 125352379449372) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131405666967751) (lf 1022431474152505358) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 990893084902883376) (lf 679987) (lf 679987))) (node (node (lf 24740957921293) (lf 837768495663366196) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716797751741415444) (lf 8486529193584326639668) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108004270019068102) (lf 96763667791920) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 208915598835820) (lf 1153035866567475262) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10268893331) (lf 125351037239301) (lf 10268893331) (lf 10268893331)) (node (lf 1135011022429913260) (lf 113257214541902) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811075) (lf 846773496364531724) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 11208532131) (lf 98964099989532) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 1144034160576036954) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1153022669609173012) (lf 614443) (lf 614443)) (lf 3244369))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1022424877619511318) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 7969876242132420296752) (lf 8389599349) (lf 8389599349))) (node (node (lf 927820697673220230) (lf 963872583764852794) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 102262098264122) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 124809066807384) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544365527102) (lf 140750776680518) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893717) (lf 139646433230855) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 1135020364117508174) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 990899679556829196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162407)) (node (node (lf 125906229436579) (lf 963882476215304220) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996995) (lf 126451891093600) (lf 5167996995) (lf 5167996995)) (node (lf 7584194661) (lf 140747421237268) (lf 7584194661) (lf 7584194661)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 119852807454725) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 981879284283686956) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 124809334964250) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 120958897029176) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1135019265344110668) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675349635222) (lf 1144016568389992506) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 121510733373595) (lf 1044959921408114758) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 140753058463838) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 8053981191) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681115941660810297348) (lf 1035953265466703956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 7674638246268285353998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)) (node (node (lf 3825541159) (lf 117653516222492) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1144040757646000230) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 140747555454998) (lf 1957999) (lf 1957999)) (lf 3375461))) (node (node (node (lf 1006739467) (lf 139646432673799) (lf 1006739467) (lf 1006739467)) (node (lf 1482931) (lf 927840485727911988) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486509076) (lf 1022425978204897318) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466033208) (lf 140750643232836) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220629) (lf 117654187327495) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 9371909871923351961676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 17181728988) (lf 53332690001999) (lf 53332690001999)) (lf 3293453)) (node (node (lf 12819062935) (lf 981879282806915100) (lf 12819062935) (lf 12819062935)) (node (lf 118211393151171) (lf 117655798022230) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541542600) (lf 1153049057485979662) (lf 128108541542600) (lf 128108541542600)) (lf 3178821)) (node (node (lf 15637815465) (lf 1144031961552699420) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 1022421578413490188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695729) (lf 140747823890458) (lf 62129722695729) (lf 62129722695729)) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 126451891093532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405532684431) (lf 1022408384810631188) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 882808892869345328) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 981883683739484212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447573) (lf 1035926878395613236) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 140749300523056) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224522429) (lf 120959030509630) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429659287) (lf 7516979205) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 963883577471844430) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1153018271025725452) (lf 1859747) (lf 1859747)) (lf 3195163)) (node (node (lf 8338730055520019054755) (lf 927843783054671900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 9298194960918998990938) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 140750106034196) (lf 2056429) (lf 2056429)) (lf 3391829))) (node (node (node (lf 319495) (lf 94560953008135) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 963864884029325356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 124809334931478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 7969930285327948841008) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 102263507779642) (lf 5435957263) (lf 5435957263)) (node (lf 12819308711) (lf 963872582355566650) (lf 12819308711) (lf 12819308711)) (node (lf 119311374549144) (lf 1022424880303865918) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118619886) (lf 1153040265822011472) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10268893333) (lf 125353251962980) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 117655261069396) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1153035863212032012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440941)) (node (node (lf 8412526037914533249156) (lf 112157702848540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 139646433362016) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 1153012774138593302) (lf 8389501029) (lf 8389501029)) (lf 3473755))) (node (node (node (lf 1187973) (lf 8926265372) (lf 1187973) (lf 1187973)) (node (lf 7583703085) (lf 94566053838892) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1022413883442593828) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 990906279579484216) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 113258624057422) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 9371972912422530613306) (lf 8120639541) (lf 8120639541)) (node (lf 9224362949183415074970) (lf 124808529166416) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 14698111123) (lf 138547391594616) (lf 14698111123) (lf 14698111123)) (node (lf 918844288368394372) (lf 1144039658134208596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 7231979438893234110478) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 7046766629) (lf 126450682986524) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 1144052852273938552) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 925807) (lf 990888685379911706) (lf 925807) (lf 925807)) (lf 3506533))) (node (node (node (lf 1812062219) (lf 94566926155820) (lf 1812062219) (lf 1812062219)) (node (lf 1532083) (lf 8043744285419708792884) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 1044959919260631078) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 114361826525264) (lf 1007707) (lf 1007707))) (node (node (lf 83417800140907063963435012) (lf 1035945571099918422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 1026932871938179148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 140753059471464) (lf 69825364451415) (lf 69825364451415)) (lf 3244303)) (node (node (lf 12751945878) (lf 94566053412892) (lf 12751945878) (lf 12751945878)) (node (lf 7896134315035445444742) (lf 9371972927815693402198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541313192) (lf 7231862348601457147924) (lf 128108541313192) (lf 128108541313192)) (lf 3342661)) (node (node (lf 3020251171) (lf 119854284357660) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898083468) (lf 1022435872064864268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 1153018272636338212) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p29839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4277ec2031df940a622b84ff09993d66347882d9eb220b23c9c7fd0f253cb627f86b08fbb3cb43ac47db83521f6a148c26f05211d4e14887dd0ffa1d4a3edc6470a26170c12a81fd0a5208643ed88150e7d407612a901ca04f1d243af5025905e1d1263fc1d318fd40468088056a047015c80880a0a043017c03182629a1f00d401980391a1e1494685501f9e461d9a80ec1fd04991ee63dc882f0f96144280dc5251c0940663fe87dca02f17842a346e7901a1b9c02b4ff99ff2015a7fdc0571ff606aa80ac7af0e23206c38848059046201430c5005831e401438a50138f621c1e40e8706a023400c372500f81b6044a7a6cbc5172a13fc5bc46f19e9a1bc2806c045008e0b6a403c815100e18623a7c8230e9d402e37f87b3901a1eca804c7270df7206c37d50078f664016406872aa00720743785001824e0b5a7ffc6f1103a1c4a7fec34908d93fee39886e49ff31b9c40687969fef25244a680729feb03440394ee39dc60cd27f9c14900e53fc610082f69fdf04bc09e84869e573b9c3208f2a9fdb076c0d54fe18d0e137426d85a71fc13fae2e386929fd31d8c3b987c29e3f3c7c3dc47ab902a1eaa7f3c7730ec51f9e3fe87e69ed316647b4875e9fcb0954127482d905a1d64359c67d0d6618441794fe39e46207a7f0c6250d893f7e2cf859b06563b627eec45709e2132a7edc07104d53df62de8f7c9fb3208c3e64fd78cb617843584fd586da151a7e9c5610bf93f462bc8fcf83ea0bb27e6c82f0ecd1c7640d871c8dd31ba402b4edd8d1216c4105820d1db93f2e22b84869f93154c2be46e18dc21cea7e3c16d04353e862ed86b08fdb1fb42cc42878d1218c414282871f42138236cc6d910413f1621885fe9f8709fc7bb4fc1905e1ee235bc67d0d6d059e344820d02ce0c123e9c5e70d6d1b7636e87d29f1f0c947c74fbf894a121a7dec68904fe0c9418044c18b523ee225ec4bd00de13027ddc12702fd099e7ac874484cb099c03482649f731a241938ed89f6f1a2419386c49f6b1a240b28ef09f6719ac09382da893f049c24cc49f0c4a1262346c67d0d1a3dd47d8c67d0cb61784359454b8a2a152a7d7c51b0bde0df4333855c9f5b0f1c7c14fab8c8229f27d4c5c50d2f190434b4fa783da079c29c4fa58a36147c0e747e98dc21fa42cc4fa38b32207c41787e88f831b743e047718a0219f47d1868d103e1b843dc882d0ee13e8e28083bf0bce19f430286090d62112c26547bb90461eea7d0c3d300513e7e1038f678d1209fc7b34f9d8d62112e22587ba9f3718cc1a2c08f068a03cc0144f99861a174c11b4f9784be17f27cac5610a913e4e3f288329f23147428f80289f1f1a2413f83069f1b197428186b09f17209c3c7c7fd0f1d3e262fe8f879042208c3fb4f859dc21fd27c1c5d51e753e062ed8f7f8cfa1aca7bec25f0bfd3dee28c864b0b9614e2212c42d015e10927bcc5190b9e3cea7bbc66b024e0b527bacf5910593dce31884a09edb19f47b647e5902a1f927b8c20304993dbe0fe825704991fae3f585989edb07f419082550d723d541264f6b8b321efc7b4c7fd0fd93d9e19282fe9ecb16242cb85ff048610427b0c5a50b363d827b1c45b0cd6049c25046b18cfa1ac27b0c64b0a713d7e0a482ec9ebb080c12e824c9eb71ee47acc82f103d1d263fe87489eaf19f4101832304a21ae47aac7490ffa20d2084c0e302111ba63f986e89ea70cf41c04f51808e153c0e742bb806e079c0cb81be85630ac431082ba814b00cc11680a49e9f1c1c7a6c81d0e513d2e22d84da9e9303a407386329e8f09e417f4f4584ee0b527a1c51b0aaa16ca7a0c19703793cfe15a82b10c9e07cc2be4f3d83d2079c11b43f5873a0e7c1fa4f3b8d12081c2d943ef8bde0f1c2d94233806608cc1f780a89e73011c0f58072820b03940824f3781ca05140824f35845a09aa799c22f1e5d3cc679780a70baa08da797c03301491cc640e873080030024001800100ae0dbc371878190361e02796c6e10d2b207c34a4f2b8b0e1a52794c207047a08dc182808501a6029a36dc1a90db53c9e34185cb0c961a9a2c2c5850d2a207c370875910060bcc2c986188b0b16142c4861905e6201c40a875c9e0f038c085478d8d0e3c1a36dc3510c8a026c289852b0fb61b6c39f878d1dfe165c1f047ef8f22166436e87ee9e4b057c0b180289e4720bc3ac4f219e16144278fc82f0f95112e36c8830888b1114035844a9db73b6c2704f1d86ee00a278dc18914393bfe2e48efe9e3319f419185e904061adc78082f69df7144c32385c31df53c5e093849a9e2b09e415c4f13894a144229bc5190a6d3c4633586329e1f1a1c1e484de8ee319f42f383bf0d62183c26546df8dbe1dc2786c27f0c653c2e77087ca9dbf19f476f4f098d0e116c783c3cf09b13bce3438ef29e0b190c2e3868e9e071a2413f82fe9e0320c43adc8230eb53bfe04d821c9dfb09bc1794efb835214aa77cc42f0a213bde1d4857e9deb19f43dc87bb0dc21b6440f88310d1a160c3584ef3879e3bc622d84e09ddf19f42f481fd0d66166441887eb90461faa776c6370b8a1a3a775c4ab0cb23ba631e82df0ced3b9e33f845509953b9612a85e906420cd43598ee38ece3b86417882c9dbf17a419086b69dbb137c76dc46108c600a276cc6650d8915e6033806d04d515de2bb80710af1) (ReplayFast.packedGroup 6 0x1b42634f9b88a63efa79dc45708aa2cfa35dc6bd0d763e6c79d437986f200a285ec067089d08c611885b2a17706e42e7853ea173019c26350b786161ab285ac26f05f142ce3d0875ca163128c16e8676a15f114c23650ad840e0bfa855c2790c653fe61cc81e5087f3fe421f50a98c7e1a3a853c2071e8d429622a9094a1470df421050a186820d7a84fc6610bda1afa77acef50996161c2c6909d8d1e3dd4358509b8c92201a84ac6411db63bd4265883121291dce3b987968f9b1f343e586d91dc21a3c84cc5830d61425e77084cb212b163435850938abe0da42ab50918f821332847c4a30ce542367ba868ea117066c0dd50898f4a20a2843c33d06fd42161a8846d07be1e8e3c787a2a10718e422b84a720c542062f6866107420ebc2ab507f8aba155c0f68580a0fb1eec265476586a61d9402b507b903641e633990778f52203a83ac2dd056541ce2e59058a0c70d4483150718db22042837c149098d41b60fc857aa0d718e42b18674a0d307e42bf5067890a1eac3de50658ac63f562e08fd4a0c73fc4795506183720aca82fc8310f763caa734ce691dad41762e3868e9db71eec36c8edaa0b7044c38886d6a0b3192c29b47f187721fc282bc52720ab11b4829c7a50fbd41462e2868ea09f174427186a4a09b3d6c34850298b8a40a47ad868ea0971744353504989563b3a81cc4af0a2140a622b90238772132a80bc1f70af5403e1df84ca9fe311b47f6c77f0f793fae31d84af0ce53f7622d84d89fab0d442934f6f895619ca7b6c1f70afd3d962f886be9eaf07f43e444238b4e108a734ce690ce23b3a798c4a70ce53cae1dc8ee69e5300ac8114efd8bd63d92772c6891e51161633d85849db719ec795482f8d0e3b6a411c0331e61207633e8ee49037197c7ea48158bd23db2409c5e91ead203628a9038901719ac78b48098d023bf2401c03d201d1ff628a90168ff719f481447f38d023fc23f8c67f1fb91fb60178fec8fc719ec7f547d98bbe3dba17bc68105ed149e289852681ff00b407f45478a2a151a0d6c02f035906be01781ae835700bc0d5435580620d521a9c03106a50d5e0188356813b00ac04e409f8056027a050c02b0141044e01e8112822b00f408a4111807a0442081c02d020502c601d80b0838f00fc0e3435980620d62080c02d02010dc6020837086e701041b9436f80820dba1bac04106e91ad633e86b48a9314542a4473d90461cf23cfc8230f3d1f5641187d88dd720bc37547a9905e1f8a3ccc82f0f51003e3f9800e8ef71fcc3bd47338fe61cca37ac7f30de91c063f987008f0f1fcc3cc47858fe61e1a38ac80d0e291c2640687088ee720343c247558ee61d523a1c7730e850cee3ea833a8f5b1f543d647a58faa1e923c8c7d50f211f263fe87ec8f8b1ff43fd47a1902a204a3a8c8150ea11dfe40a87a08ecb1d943bf47b78eca1eda3cdc7650f351e263b287888e731f2439c47358f921cd236ac81d0da91de640e87788e3f207438f46d390361b4a3bac81b0f891cde40d87368c33202c30c46ed90121862375c8030c3116663f8859886771dd419d40578dda015a372c6eb00ad1b8e37280568daf1b8c02b400f8dae003a36ac6d5001d411e1a885c10c8a0f84049823d034214aa3b1c7630ee620e435c4f958bb214547ca47d38cfa1f4a179c68105e50bd634082f485f31a0417c46938cf61a4a776c67b1dd91ae633e86b8899f19fc26744d38cfe134a265c67f0995133633f84cc89a319fc26845298a2614a2295c5130a551b6e2e486da814b034c0524fa78a323e9a084c03502113d4e0248f529f33081c7cc4f8d8bce3e32778c6871de13d2e3438f4a9e8f1a247a34f4183ce3d0279bc0351e6d041601a8104846703541195045810a3cca0e7c047039d0e0e0248382870b01241c2438180920e021bfc04906fd1b0634286c08d871a1436146bf8d0a1afa362c6850d893b663428ed8837b00dc0de44dd8d0e137226dc68709b50c1e344830689c31a1c27044d98d0e136226fc68709bd1aa634186a8815700cc05540a78066029a0cfc51f033d0d1e28e8346821700d40854107806a041a05bc043016d157628d855c9e0f00d478340a9806602a2056c0330159043601a810c8a73146429c453d8a3214f22adc51b0ab5156628d85588aaf146c2ab41bb806e06ea0e1c037038506fe01b81be838300dc0e0436180720d821afc03906bd0d9601c836486c700e41b1436780720d9a17fc68905fd0c06344830086071a2418143058d120c12782c67b1e0914ee28c853a8a7f146429f46ad8d061ab2355c6830d551a9e34186a68d4b1a0c352401b806e006a7d2c0471f491b4e369800ea08709745ec4343870614741a18632a07b18cc07a903ca08316b4106820b0c6640fe22e845f005140f62d685ab01223e4281dce59066638b281cc5e10a9140de2e181a9043140d613f83251f6510461da842f0821369e1998e68964b2c946d350339bda0ccc818cde102da347a6f6cd9702d63792592c4fb09ea2c926d3cb2b0a022e5200dc05b003606fa69bc3511b4e37b40b78d368fbb19ec3ee4fd99dc21f5a7acc20306463d62410cfd910413d662f487598cf63d62370c6e10eb11a5633d8694a05f18fc2df868f8cf61a3a3a0c7fd0e8140b67008d9f051e3962815c3bf1dcd3f361b68cd48e8b3f343a246918cf6)) (q (ReplayFast.packedGroup 6 0x2147c846bf8d7e2eea7e6c5031f991afe28c8baf0a362edc31185a50ac215dc92a86bf0d3e33d292ac51b0a3215dc5db8baf0ac21b3c67f52538c961ab2928c5db0caa3dfa861c64f21853f2627f84f515792aee55d84f91589353e1d18fc8859b00f41668d4ea49f0e3419b846906e612e43c287b49f9307b47e44d63867a0d8a6adc53506c5354e0a184930742130a166c03f1aa60b341628d63065e356a926c7290e0e03fa925c197037549260698f2e85ff0a1410582fea48f14fc0f98536a3bf17341ae853e847b175411e4105828e0412417c63923bd0616022804303090a1e0b2828702ca20bc18342878c620a1a417c5b104160834417524588ae134a8fec35123f9490e18d9224a3ab47544074fb78cc63eda920c143098d48fe1928e6aa47b0c2c872523b901e19da77ac65d08ae3bd240dc515103548e610383271e8d48de3dd900ea46b1a3c7ad900ea0731ee48074f1f9e3e40e2919c6d9232948c634790710ce548be90685faa4431984910507b8bba14542b3907aa45b17c476c522b8be23eda143c4e107aa0a1a914d08d1efd489e1be8667092d3cb632e8f2ca44b3ed40b285b1060d488e2b58672a4430c9c8d7430182ca0c021f7c51b07dd3c363448f0ca43f3f9c41c8f7ea43b0f24778521ba3ba14a290cc5610bb23e5a90bc1651f7948568ee8672a42709f47a482b8a4233dfc2c782f2a41f1d443d088070526119c33b520d8f421fe2905c25f0431482616f82909f2f16f47cb42f18b260bc440252078ce211b2902c7e90e751bb63e486eca40744ac7bf5201a1420d7c19e8496a3ff40643df51fd8a4e0f7c8fdc7910fbd47e61d48366a3ef0c7c8b451f5a01e47ce3e088290d25407e80f8334a3e31a14332870ca3df0cac36251ed84020bca8f5c6690c6547a62f691e786563b628f2c32b235d41d641a883320321e842948675034241d28ecd1d91069478e13c8f150566051408347d58faa1fda8a9d153106547862b5852923ba19d28efc56b0a4d47763ea8810a3b708fc11d81b3041200a28ecc7c50bf9475e2dc8692a3ab3b8435851d39f0a1ac2861c5cf2185435e34490d6a3a33c6c5da51cf888a113c068842a8233008c00e8119225d473607780ed0c651c0e3c48702a397470c36b51c988d2471e06d810287ff166c2d383f887ef0ffc2d083f6a38b0324395818ea3871c4408851c18056031436b51bf8aa212441c151bd8046007c0b484e3062d46ee0b880a0a37305c408051b781ba05ac08051b5834e0d5a8d9c64f0a7d46c63c4871a885311a419b83528847108c21451af8bda1b128d6c50f1d9d46ae1f6844ea35301c403684bea20701b4881519b8cca466a8d3c6650d8146962cd85a707f53b5e2fc8ed6a34701c4034844ca34315841aa519f84d207bc11e519d81c6041a8cdc32b0d813e262dc8f88a3330e3c373519781ae11340388268a32b16e486351938f8a1db216cc5d30c9a1ab2097c1dd005e00f409786e885a30b6431382d0a32304dc06d918f8902044a8c6c419016d462e07886328e1b09dc319419b833606fa157c1f300463d2415786f78a6206fa029c053009e01540d587350e1a1bdc8c4c0ff000e02728c3c479097d46160728106a30714cc1b151818cd6126a8bfc3e706bd1f1e38087c6a2fb0214053517b8e22200a8bcc7050e6e071a8bbc0770162027c80186fca22f03fc88b8112a2eb0a0c0145173816244ee89d86fea2e3037c0ad81130e2a1c828b7c52f06c51ace7708f230d6545b63b487670eb63b84359516b8c5e188c16b51698d02459c3e4875f106a1aca8b3c60d0c2a45967bf91639e020bca8b0c08722bf0354053515d879e138278ed03f225e125c0918f1ca2b707bc0df4f899f121a3a8acc1f10379455e096913d01be1bfc38a8112a2ab195440e51538f4219d28a8c80f229f3b848a64a7d8c8a191c31c8a7ca29b17a47bf514b88ae114c5a451499d0a143473d51478dd6203a889d1130669451633a91438c220bca8a0c0df022144fe0a2829f05d944f603f80b09c6f0e5c1c88e36a2771c5408851398bd2080c3ac5137872e338289ac20305ed44ce034806705d91d163a28334a26317942a3512fa07e126a7c9c65b1f623e4c3fe512d8406093a895c7a1106544a60c981aaa24f08ac0de51258d1209fc7885123828e0432890cf750d25447e1da8f56834709c40d18294a23b3dd4348511b88a611c288cc5ef039a157288bc7070e253bfe0d08efea22b193418582790d4e168c18251138e7a1da2888c0fd0525443e13f82d4a21b077c374510b8c6e1a42884c27f064e0c02883c5c121b5441613782f4a207019c134510187720f8287fc0fd08e91c967e08724a1fb2a3c5d681a914b943ee32a86b4a1f3410417f50f78ba60c3435350f58b8a1a4a879c60f0b1a132a878c83710521adc35a85830c0a1a3a877c0f705ba0ad2876c5ef0cce0df42ab50eb8352191c294509588aa195484a50e98bd21ada873c6410d21439632686a6a1c70b7416a50e18502073a86fc64f0c65437622a84cca1b70d4429550d983720ae286bc27920823d1a86ac52106a941863279060a1a71a3c7ba86b4a1a3199c31950a38bde428a867c5cd219b193c29b50cb8b22132a864c0830051431e321868ea18b129c24350c3837214e27abc5eb1ead43062af8558a17f1b9c37f4fbf80e2) (ReplayFast.packedGroup 6 0x1448e4846923694cfe0268025190a32241d4836306be14bc1eb8f490c6636140798ddb1c4e4cf61f88d17267305bc99142a7853637f40e98e09058e077c71582c91b8201440128c8519120a24909864f054e36148e48e1f05470ea41b1429b8592370402880d9004a0a6c33482c70cd638240ec8e2b0a62389496e8e210902044c38987070ef24ce414482a31b0a472499dd1831c3d4ce602a81d1004606fc29085331c3e0cdc1ab8469266b498c6c252dd87460e0a29ad3391c490a6e6448c8505064cd431981d105360b246e0805101b23d7c7128111004607440df85351c3e148496e93399c4e1c4c3bc805525be3614234835907ae13ba99ac0e908be03cc6c28ddb266a12f4712533782d603fa99ac0510592370406c81110e221c9c026816b2667063c2858e28a3870fc4053453182920ebc26142cfa3861c12164c1d1190a32241678e13058a0b2470481d903a638ac9978dfc859f4ccc6428c8903ae07740f28e091bfa38ac167853123994cce071933301da0ad432793371c560a246c281d1266a1602999d3371c564ccc0e88c8519120b143348e09265e074c6fe5333a66638ac99bc1d903ca38241628e12a6670a240718d8500aa01440e880d9003a32146449337239a193c999857ca66f038c076861b05920ad299ac05500a2036400e933380d60e8c1d683af075238847118e251c3e11a4081870b0ef610a4998c3d707ba029c68b532f81de008c8e6829b0ded4cb6234932b86be387a994c27721bd4c9e19e839d06bd4c961d384bea64701e404f53218cc64bea98fc38b06dd4016096900502254c7603b931b817602c298cc083019a029a98bc4010832388419b82c389060dba15ec2c3057a18ca98ac1f905d94c4e07292e6a33301048cc53118026006403942a59e92041a14dc2a5053618ca987c38b080a10f28c4d00323114c36033806b098d4c2e01e812b0dae1c448c38112a6130fc41af476580820cdc3b253078bde15628dbc133236d3cde14f8f36810f021c04485b2a60b102c05851838752460a925c1e724954c0e20380b0a5a700b49695301805a04dc1cb92d286e30cdc2a28370a5ff03347974415882a106c2d952fd8756113a97dc5f10d894be618e8808a5ef18dc34752f5863e080435942d9861e0b62979c34106c9107620e841f0b654bc61c3806b0eee10a41eb80a6843f037414780fe842f085c2c4821ea00f063c80384b68a6314c415d52ef807e0e3c2a286e525db1ce40e352eb80d601a41b18027037d4ba609680df200a0442973c147020d4b960e98193035d4b8e0fc81f10a713d3e0c78f4f020143561d684490af60f5c86a52e180620e4c374517f874a45fa96fc2a724c54b76326864b037d4b6e2408c429e7b3cf40e751bb818246ea67dcced0a1633ea96cc08b1f214b1e05e9156a073115481c4ca3a58e328a96bc0bd182d4afe77086b4953704ac06d811095331f143df4a978a32146c54b8a9b0ace2a6263fd2bf199a0e446704c5d98ba31fc63852d5827604cc61552d38dd21c2c08052d1a2f61b5a930ccbb19464b1c93052cf81824b3603c809ca597328c1998c84a2b7146428f915aa593051c263519d820e0ad2550c2b505aa04fe09f919c953f2a8454f52c798460a3c63152c58dd21d5c17352c387da029a960c5190a3a4ad262ec1df03b2317295fc399072a33127fdc1931ff54af6611816b18994aee0a29184a57303040648bfca3131c1c8c452b7803a041a95ac3f106c94ace9348cbaa5632fd40b88c22a55f0a8c5d652ad99c2143c67652ab810602da675c07100d609a235fc5d30c3a1afc67586a6a3df32d42878cb699d7188c2d291ee99bf33ac66d850b19bd33ae287850d19d54aa6615850f185147be8f786cea54f0524952c3a1098d4a8e374872d031d4a8638b8112a53f05ac627529da4d233fa93ec06f24f94a6e2fc8c94a4d3146428d9268a4fb01c41765269a4d249f494cc5670ad6284a550c56115414a1e072810a8de31bc40c741098a3e0aec0df806d021245aa93dc3a524c92eb628c851f24b11afe93c927b0d7e2ed49434bab975a2eaa5dac519176a2eb62b1856717592ed628c851b17572eac2b58bb4a52f3c8c3a65295803a029a949c41907014a4615d916aa51f04b4089528d8ef61c5a945c041007a30e2944c33319194a1e67a92858d3e33fa941c6230c5a126a93fcce90ce232b2658ccff19e219c4658527b8d7e49fc28d85190aee49ec67f5281875e15f293fc6bf0d3e49e467a927ba4f6062493ec5190a3628742b18a14a4f7146428d85670ad6062450952798a32146c2bb527799ba143c674527585f2165c26852738a32147c0f981bea0af17041a89056a4db13c422b84cca4cb146428e8362a02f146428d906d202e335235fd2650d3e1afc936527199e2143c672526f87ce0e941b0526d8a32146c2bb926919fd1afe0c486bea4d707b41695255806a4952932c6bf24ca0624934c5190a36499e50b8a230ac2287a932c51b0a3215dc67a5263828a0432930c5190a3626544c985611321497e1d280d507d2113a92eccaf0666326292dc5190a3a0e9c1b151ab81aa46aa7e6c0d5088d24760b1815f1f21237631185a50b5618b428d80450086012448e84a1085623e47e688dca4b307c40df4cd599620ccc64e4c4199aa33ac2408c40a4af07a40e7525581ca))) (q (q (ReplayFast.packedGroup 6 0xa6c06c802504220404382870b0e6e1dec14683d70dee387c1c9842906b20d4c7108521001a0e8c6a7857d1c1215040e3428d9b0a08fc164807d004a084494a829b01b202e406a93011c4508462348e1f1c4e0ea4984407d9b0a08fc1648d1700fa08441468e25026e0d3c06c81010e160a6c06082ae869f0a6c06c8387075a472496942afa5c2387c2978580851b036401283af22de387c1468dc102560404382871102564cd2146c3af05920a6c06c80190026050c03980b902664b4c1c48d531c4108466c28c85191208440958137026a37047128e1306ea4732108cd170182345c03e823f01b23614164829b004a4b4c1c3821107ae0a341c9932a851b361411f8d1700fa08441eb82c901b20a6c969838702021c1438880251c4a4cac1c38025190a32241c48e21237e473499a8dc0842b0f5c1c38521069e0d8470f42118592036414d92d3070e040438586f50032004c0128c851912027c03c80771bb6355407580f301e2370431982111c4a46fc710838b1c46034403981491c260cbc0bc8e1c8423036414d92d3070e04040129301249a388c71084190aa20e0203ec2c9047e045c6fe8d85005a0a6c06c8025190e320c6428c89055e389409b846908d6119c70f8e2707520d8c1af852f07ae0f9c71180c5072e1ba437186e71e521c2c8018797042a084407f809f051a01e403e8ddb01e603c431986530a1e1bb422185dd08790b2601e82c91b810abe11f81171bfa0abc6c24495a39a125426142af875e0abc9208dc0855f04ac06c82af01fe0a2414793151c250abe99f8704847f045c6c282af047d1bde1f88e26855f03ec016829b01b20074012816b02e2376c68b8e2701d61bdc6e0803d055e154c71293091c3e457c71183910dd21c5c947916188f212f28afc0d507da4584411455388d24cb41f88e1e847f045c6fe8d85003a154c2988dc102d605c46ed8d171c4e08fc71286f7249e0e5c1c98e231c3e0f9c8af524f825647ae01e8f3f805a0a6c9a046f7817203248be83ed1c4508fe09580d9098e4cd40a487131c261c1c1478102846b08d42d1823e8aa70abc6e0853181d605ac6ed42af875e389409b83a31c420e1c06c91eb055d104e1d784c686eb125429842c9804a010401f8e211c1204941d185530705045e012933b0826370400c801305920dd471183ad022e01ca1bac4131b8203ac6ed8d8501921bdc7128143075e0dd237bc0c902d604cc06c86f6859336142098dc101d6376c0b581330592036403580670172493c71183751c4a1bde234850f1e9d0dd66c28133082637046428c89059203b46c2802d0536008c6a984c31c4211e424a8041239a4cbc71486d70dee3cfc20287810a820dd2927c0b900ce01ac0758ddb02d604cc14d80d901a2355401d92d3236b11a42638e248593104c6e08387236a38841648e1f0726389486fc14321ab124c25f44139b0a036400e90d51c420b2470f924f0722388c71492f1251a04ac1c98e2501b200941c88e231c520e8c97893350e2e1c0438991bf009e00740118c85191246e468b8233268610042098417227a16cc6ed822501e603c40dd90df03794d0e1d1844ca37301dc8dc52f18722388c027812b01a203546aa8d1702e201dc8dc87290dfa1c4c0c780b109ee4a3a8dcc171009e400c383809f069a46e2927d0d51c423614095803d005a0a6c92792f0a6831b5c99fc71126694bc6095803d005a0a6c99a871725e21ba299ac0d902214bc61d180c9017a388c6aa841908994b7623c8112a51b46346aa524f81b202e48e551c9818a388a1abc12b01b2008c19b8469249a472414481bf0a420d5c8f58776a49b036438291eb8e22463a86ad0d5236b0e241648e1ea1ab3614095802d0592387c86a84831c5146461f68e26a1ab0cdc01e829b01b2044c8f587130e2e15043bc87850dd20dbc05c8401019243547115183a3620dca164c02523050abe095803d053600741d683a91c46387c8e092f11a2d0a6e14d8e1303ca38ac0ee8dfd03ae38240e88c8519120b2407482af0c3646d2164c29b1c26075c70481d100460b240e74535a07e4602170c469066e464494683568593009414d8e1303ba37f40f28e2b2306387c6c281d71c120b246e080510a82154c710924d1c4a14d424082e1249d4936012829b1c2607746fe81e51c56460c70f81d71c12154c71083370a8212f41648dc100aa014406c847923d70dcc3c4871b022546d601181cf050647aa29ac33700aa014429a91c908d21484385877b06ad14d6240805500a2472423487050e161c3c3c0877b0f6e46d425b42c7803a3cba153d24d031d0a6e00e80190026008c0128c8519120a6c6fe81d303be382471582c7054e154c96e903f1a9e4ca429a931582924c5229acc89190a0a6c6fe81d31c120b1c141801d0046004c00c802503be38ac153855325ba40fc3198d4f0a5e387c325852101b20b246e0805108f214d408942a79c420a6c6fe81d31c120b1c0ef8e2b05060b246e0805500a2074406c801d0032004c0118025190a32241538149075e14c423c903f022618cc38b916f0f0a387c19b83730a8215f49949314854f38841538e24a36b01540e8833706de0dcc1a98541085e15f41d68e22854f03641648dc100a2120408987130ef21c1c801829b1bfa074c70482c703be38ac14182a7267e387c19b933500aa) (ReplayFast.packedGroup 6 0x3b61a783591c4102a600c8dc1001a01b403880a91c560e6c86a8e248153009400c8dc101de03b42338e23009e045c0718d8501d6376c00680690536036400e81ed03e607e47048dfd1c260a3c1ac8e25044a040c38586f50e6644a4972820f042a4ce41c98d171c3e0fa405443598032354c6e0434f80323704006806d00e200946428c89069e0e341c4838f1c4a387c715916f09290d3e0208117003237040718d85005a03ac6ed800d00da01c414d81231c5205ac713834f0dd21cb40c7850b08510d3e0068069003a032406083591c45045e00c8dc101c63614006806d00e204dc08b8e2480330064006807108f201b41a78429898638921b1c37f260e0e0a079c0f323150d3e1a78018859f01dc1674225801a01c40128469265a089470f4359a586345a167c0bb013d08ce19b931e803300f414d80d9004a04b400c8ddb01e603c40728d85005a08cc71180c908ce416a119c0191bb603946c2812d01b20074167928f0e261c1c0808429001a01b403891b481cf08941af401981b24a3c38b8785003235540738e230466013c1b183590853148470f4363801a01a400e80b686b34c5c714423381ce388c01e812d01b24a3c38b80191aaa003414d85211c3e00c437483891c4210648d140e7807a04b406c928f0e2e039c3899003001a01c414d80250192389c0748e1f2612345c1b1835e81d300c41c886e881cf0034034829b003a00940b5816d1b0a345c71380e701d208cc0538e1f07da00c471180c906b1006606c928f0e2e04b401e800d00d20a6c00e8025017a00640b5816d1b0a345c71380e701d208cc0538e1f07da00c4711835988ce1ba200cc0d90a5e38a2006c00d01ca376c1ac8e230852389400c80d51a2e05b40a385350a6235540718dc101b238a48c3852f80fe02f4096915722e213cc80244298a6a14c46aa80bd06b2388c00680e31b8204b40728ddb007a0a6c06c80250a5e3884713917f1c3e00c41c992e10dae1c5c37d84288aa310041bf452f8a62355405e800d01c63704096803d053603648c7871725c214bc70f45358a62355405e83591c4600340718dc1025a00f414d80d9073e0eac1d28e211c4a387c8c792e10e2d14c61ac8e2301a214c468b9191263114c600683591c46006471280e31b8204b40728ddb018205b42989332803300640098147075601ca298c52f1c3e00c400680e31b8204b401e829b0e561cb437392e1070e38940a393108a5f0d647118521804a45fc7134359801a038c6e080e901ce0a6c06c801d004a119c1a98d1706b200c470f8521019a08ca290c00d0192038c6e0812d01ca376c06c8d550a42388489d846a8a430d640188e1f004a0e741af83590062387c06c829b001a038c6e0802501ce03a423383530dee345a1acc025001a039c07484670192038c6e0812d06b112e61d0807288d701fc9814467870e0e641c58e2b08ce38821a9c02b019204b41a94467990a32241c883971c3e38948b791bf0c6510a689e8113080211e41bf43758466345a1b1c3d726450d5e378809e85c31ca40c7400d8242003211fc4691c3e389c1ce93270aa60f9c8e48d168467470c713422587ce389a059c101202612e2006cdc1007a003471580b31c4a0e6c11f8d85005a0a6c06c82251c4212041708e1f046602e482d42e1816638940068e2b073636141ab8dfd0a4a0b82119c2331c460e9471383e7089d08ce0068e2b0166389411f8d85007a0e6c14d801d1c4e470c68b917b238108966e0800d1c5602cc712839b047e3614112839f073a388c70f846904660d3e23f8e28846738a428484b722f61eba112c0b3003a006400980230a6a3704112802506fe00f40068e2b016638941cd823f1b0a00b414d801d0e2e1ba405c80c91c4610646aa80bb1a2e464405342259b8208fc99a40b3847e00347158d85005a0a6c06c82331c4603241cc80b30a620d4c6e040b3801a38ac1198e23073203241128e21074208fc6c2802d053600941a7837f08020d8c6e080eb0286376c98880b31aaa00ec85f913c86c703248f54359853603641a9c03d23950d3e06484931b8238a4286803d254508ce1128e21003a08cc146c0d1231908ce1128e21074208fc0068e2b0032004c11980730286355405e803b1b0a05f40a48e130286370407880f3004a007416783a1005a0a6c06c8c85191212f423c8491251e18cc38987170e0e1ba407f8395051e387c6ad8dfc8467019c9524225847e00347158d85005a0a6c1468e23075608946e080eb0286376c98880b901a246646aa86ff227a103c7144225803a36141468e23059e0eac11f80d90032004c0118c8519120d3c05c80c1017a01cc68b81111aaa05243898e130e0e03fc144828f1bfa08cc0dd8225082a4aaa1a7cd85001a38ac1c78041047e3cfa167c1711a2e389c164c0d525850a36146814305923702146cd85005a01040068e2b071e0a6c11f80c90dc61de4374870b01b20074011828d26220e9c70f833726620d542908525059237f46e081bf01d60a2499b8dda8593010414d800d1c560e3c11f8d85005a03249a0428d80d60a32157c16b031d0a3614681171b810a360068e2b071e3614064802d05360364985423f8266361208bc125098500366c28133047e045c6fe8d85001a38941d784c7028605246e08e13051e036403ec2cf01fd003603e823f1b0a)) (q (ReplayFast.packedGroup 6 0x492c7a88f60a3db192c2e592e303760bb47b0811f1ea20b6a7d3c27f060e16c4105820d09be46fc312846308c200e480680289e073e9c0e74ed99e0616a476c51eb8cae17642b3854920ee19d20d8c5bd0435046e13f900d0a323c348e5845d006e492c01482d305b606c408d51d98cfe115440251cd9f4e3bde29c8ef70a7d472e29c853f07523bdc834926a8237046c17651c98b0e13428e0d20d0ce503b631d80eca37f14fc92381baa373195432e8b40a0fb3cb422b84ff20fa20c28dac085015546be7cb91918fd21fd28c7c279231e039478a91590569463e13c91e3037a01b40f8919ca31b157c2fe518b84ba459a8bfc56b047d45ee0d085bf0c7e14a27e3c3c909b9136e2e182551f8d08fe2ef823e87ab136c26e846307aa00a28bcc1cd033d0f4e23083d309b145de31884d8a2df15ac8a9d15324a1459e2ed85b724a215ac8ec515fa52e38228abc255227707f481b512b88b6202a894c2071e053f4e12e8fd2946b17042e18a34a24f095c0fe92050435447689592509e0b07f412b8f05206e1d0c41550c7a18e3f8c404511984de47b287cc68921f1439609991b89e9f04cc7a7476587121d92857c1d925dd410627991f4a00b1a24820434380920d0a11ec64f047914c61cd85309f931904857429b8b720a6a11fc5b9047d2aee06f900481cf1954073435381be0d4a157c12d055d16567e48aba8233018408c42f18b2a0bc286ac58b22cd418e322906283e7138c0f9421f826a087a235c0bf08d5433605f930486e30e541b8506b8a324ca27a8c1ed1ea102ee05d91768a2f195c835433b8a2e0cea115c0d304550dd61d1837483970c2c0e540918796024285dc1d3225120be2db882ea15705b4967481b8bc6206a84ec6692231421e0f79126901b196c40648038256200a3fec65b0ff9358e04192fe859b00ec166439d873a358a83dc0cd2555407e195922ca02719848d74ff38c9e42ea7a9c39d210d3d061ce8f529e7f00dc7a04e2984ba3222713c3271e050d8e13e8362847b06e485d83f1047937f61868f668bef2d3c2dc8b530b7a290c2fb8a83156517de5a785b916a616ec5778dfd09c62d0c4ed85870b0616240aa85f716aa0c7c39b82f70c1e38863b087678f8213422fbcb4f0b6e2d2c2dd8aef0b722d4c4ed8dfd09c62d0c0aa864b0a32161c2c4831d05ee1d743b08f230f421f043b384d108a2182430785f723e229ea2fbcb4f16a20b7c19a85f70ce9382631e92089bfb2d3c2db8b4b0b7a290c2dc8b5303ce0c34559831d169e16e45a985bd14860b6453d85b716962d4416f81e7061a2acc13785891ab70bcc79187671aab097419a4c89863a407c97c4c8782aa133a641c30f21c92cf688e8f7e95070c347cf477b89c6137239bc31f02aa487c17b472d87923ed2387cfe905f11c2622586b88df317a419082030d66207c37c86050d211be619085e90def080c359881f1efe20c43ad82f30c161a42378c1f51fe508ae0f7822b04d515460a285508ddb035405645538756130a2a8d2df054915060dd90cd037914d60ec8525032606b2298c1e50a5f04f4373452181a603ba24ac0d507da45f2233c0d1016d10a6047808d0b650dd62a6841707010d8e13d8028867b0cf48bf435981a2111a1a7c26f25f24a5c14942c38d1242aa158c3b507bd0a6e12f905d1f0e17fa11fc25d0bf9089628e851b0c5a188c24b8215873e0e02108c5df049d07ce1e485d109b2187c35641e78b96494a0e5cf470c9a168c356411790721ada077c0851e5d03b632f84a720f5039e31b909c8123028c1048090816706a46fe40a987220cdc20282c280331ba43da84ba801b0034038806d016611e421480b308f2045c00c8dc101c6361401680eb1bb60034038829b004a02a40738225265a129471183d71c4e154c68b80c526721bcc37c86e70f36010421e85511c4102a61c680a91c41039e05980e71c4211ec71440e781660094073800d00e211e41c181cb001a01c401280b308f20e0c334836281cf009400c8dc1001a01c405984790706150408b80e31b0a0a6c06c81ed03e607e47048dfd1c26064c1479179020502ce08b80191b82038c6c2802d001a01c414d80d9069e388405480b31c5607b40f981f906b238246fe8e131c4a00fc14780e702061c2c38786e90f6e12dc71485091c46389c8d591a31a2e106405d8d5481cf00340598e2b03da382401f834f1c420d6471280a9022e00646e080e31b0a00b40758ddb00e20a6c012823f04224cb43718d1707ae400c99c40b3869e38840548117003237040718d85005a03ac6ed800d00e20a6c06c802501da38940778e1f042a039c0f881e71c263824338803f016608fc99686e307ae389c801933c81cf03bc70f821501da38941a78e210152045c00c8dc101c6361401680eb1bb60034038829b004a37f4073823f265a0f5c71383f11a2e4ce437987090dce087c01f8e1303d63822073c0ef1c3e08540768e25069e38840548117003237040718d85001a01c406c802502021c3c3db84b71c5214240738e22842b00646e080e31b0a03ac6ed800d00d200740b7837481df00646e0812501da389400c8dc101c6361423483490abe0d3c710800d00e2009407783630c362d043388e1303e237f429e8525167903be0768e25003237040718d85001a07ac0f38e131bfa0ac4338828f1505) (ReplayFast.packedGroup 6 0x3f142fe8aad0abe43b2a01c5bb0ff2500612e8fc5203e2ab29ffcad126522b327fec63b0efe1e8433c86770abe183c7fe8536a0c711548314f73865619948098f77024e0d147b953fd8656049c0c153fb897a3ddc837d27d20dd4cf6229933c854f05ac15353f9a1ce207c79193f7829644d2862c45321894fd610393c8a7e720949f8c7a124d541a62e3905d04aa07f48348826a7df1a4440f8f2322690496092845f01e9481e7ea8351240d4fb62538f31278f4f1c23653eb8cd640029f4c62304fe0c947c78161201a05747c853e78cd640129f2c61d0a32463a9e2d3c525fd4f8e0fe8255262d4f8625884b3254534ae04d8d2b05f634c29efc0c703c64a8a9eec5ab0c654f6e1928286a7b3059498353d79f7a081c18c53d588aa055426853d38b26185417953d18da61bba181c307060609e418c53afa75e385a9e7c52506a94f3630f84dea79703f445753c982ca3e3a9e3c55f069214da9e2c14b1f1d4f0e1da87c8a78317ac3e45395a27a04e49ca53bf82aa4cda9dec20104be1fcc9ddc16d03614ee67918fc108aa4ede0aa9368a63f05ac238455d808e01242ae53058bb24c122bac2e506ad15ce32085b90d1e20943bf8455273a207c7e08f2310561b7c41387c50e9215cc2ee820304ba4c7c2ff457384ba177c89a912d047e0cd401d80bd227a15cc2ba82e5217d4ed69cc93368e3f1c4c38f8158a7670b7c9354a5784aa295a9d8c35108e94ebe1978e30a75b407c4e853ab8b721a5a9d4d39925fd4e9e0b284c0a74b0c9c85353a38b724bda6aac6df1aa94026804818e86af01e4060816d06ad4e862e68536a73f037407f42a781ba04cc153539d805a00c423a539b933e26a487689a28f2b159c32b86748eeb173429d45078a0e1dd43ca53998296130613f84c0a72f159c11f4ed9864e3b62713c32b1f751da618d90128e8f081c713418782aa0c7410185df226a4dac3b087470ed21fdc3e0824d225a0cd426884cd03ae02f40c38587078a17fc2fe90cd272b0e6485f5331a662093232fc5150cbd3d267a4810aa7270f3c26e539184be4e0a9c7c431056114ae829852aa71b0ad49c5c0f708e14d569aa8536a26b0c7489a514584060c7419a876b0ed21e843ad9144a2230b7c888538984024c5c19887f2a70f003c38b51fba3f644029c2c7750a0d4e0e04d82652703494c68e537f813634aa9bec31d04064dda9bdc4a310154de68a3926a9dff026c100815526b605cc3df80f70e823bfc15b537782aa4d6c7f482f6a6eb116c31945e38bc61fa29b9c31b030146fe013835d237d3cc631d8f30a38347047cb53718af204329b7c4a322554db616f8e28a6d71eec3ad936989a24d9e2cb82f6a4d718ec93551d98c76476293ad2750e994d969ad8fc10e9944461379110a6c70d444174d17801a041c68b8d849bb70c6c7d94d17801a05ac0b88ddb1a2e4d860428168a4a702b40558067003a02140839252a6bf052c26e535d8b6e14a48f087d70c2249d67e08f2324e94d6e0aa92fe9e63196479853598c220a4a9abc0c915754d561a49206a6a703cc0b451b380da1602834c741043534366c692c31a190d0614e835f236614e41ad834120d219a483547258b7a06a42b591e10a5218443a94173a5fe1c940b953518b6e15ac2fd4de39bc6498c9238d8ca69f18ec1a8882f20a611d29a6c4310bf51f562ee856b0b6e0d44218882f0faa17ea9a5d263248e36126cece5724c63672387c70f25fd4d2612f82010fe61d7c3ae87410efe06c40b88470a68f055422a825f04021fcc3af875d0ec21d043bf87c10362134404983b302e20ff41a484749bc7378c9438d94a1830c7470e47d98bbe1d243e287d921823e5a32fc65f100d4d163a487c5049a17f4860c1c521814d0e13b864f0372472a9a0c1c505ba0b4a6adc2031ab5476628a865723b14cfe2af90c2a67b129c238533b83f61f22907c63b241d4cde22a83bf09a14cd61a0932ca66700dc0198234a66307142ac43d987b217fa1afd1b306be14e2997cff3218641ac1a0835ea18b1964862532d9fe6430c1afc3a906bd4cae2ef8f96a1b3193c86c53298bbe097496fc35125bd4c7e2f5902b0816093a98bc09b0b92086a98ac325214d4c466ce81711a554c2e2e487c8a61307d41315307840e09e41848304a14f0c248534fc58bba3f12982c5670bf94c0e16f8e12a6030c1c2d485b10d8a189427044c1864e130418352cf8c8a0d4496792ff88aa4bba927c335249e0a4a978d0190f1e411a8f0c5b723c14bbe1dc84d0a5c7021c053519fa632033c8cf52df8b6e15ac41787d50bf94b3e8ff852aa587034c056433f867e0d92955c6450b6e15ac22a83510772149c8ff84d0a52f177c2fe41b7836e00a294ac3251c394a3602b879b087949ae32c84a70ced494e6c6816b1bbd493e3a78768a49b095412e8a6c86f701241bd8028a48f440c7e7522d8b4e138290fc567235d486606a80eea41316dc2b092190faa43aa3d4c7a90fe948160e28fb28fb715ac3ed4e638ace2f2272ece631b2a11a472e51f588aa13428f6c0450086060a7a8c4311c450d16993853707463d4206bc0d704d5046e7c7816102ba09fc186830b0b96192c28c8689201a3c341a2802708ca3ecc0e6811a9ec304840144f51a48e15fc29b43458b96192c8df80390a3218cc0798345068216cc23291ed05a6)))) (q (q (q (ReplayFast.packedGroup 6 0xa246428e25001a47c425e848f25ce37046c2807d81b604ac03e491ba03e25c248bc2770cca193434286bf061e33041af8887a03e27323cad01f133d1cfe36883410e7e1e545c8888714aa2e4412f86d104ca0c74a12488784ee199432686850c761afc1878cc123e22e3c228856b06be129c5b6825d228a220e16e90b88f2b1e545058155226a1d843e093bf203e2c9a3cac6d10c761e5416e8917110e09dc16e84550c9a1744132888304be246c34f934706364eba443c2770cca221a48dc2010b7a0b7415981a124161cec19793b8922f09dc16e831d04ba245c132832b217227ac25e9414922f09dc33282dd110f1b44326830f26b11e5622a86d10c761e540aa82770cca0bbc368864d0d0a245c132888304be221c34f8e1305d6345a443c6650d0a377c64a80f302d247c4010808b27fa1192441c8871106061a48bc1550c9a1afc1878cc1122e15ac9ae81a10aa30acc2a882b8922f246c48b81868f2b09dc33284550c9a1a1431d8afb0d7e0c3c6608a070a2615ac2db835f094e27ac340831d040609742ef85290ff21fdc3fa87a10fd640943ca83b3077e44b450489cb015e17b4a134cc1a1b215448304afb8cca18ec4bc825f228a159ca158a08830f09740c349b988524d4a39fc6d10c9a2bec486891117222b141858279039648e46608a5504ca09742de81fd001a478c0d082190e7e1e8493589b916d92bee3688afb14e62b4257dc6d10c9a0d04686869f15f60b74332827726b30cac5504cc185ba1b4434f864d04f219941938aa095f71b441a08d0d0d3e2bec31d8cc1094e4d6455e827706563ecc80981c523d62b3a9acc6d10d3e3b62660c4550c9a1744342866504ee0d7c76c8cc104ba2b3439f87bd0a320cac80f8aa1155a154499b82b921b205b40d08217146542e61958f769a1b1b440e585d105b228cc68684a7157a198c251832b203e049c9fe90130d8a12646b185a71e820ff2686c63b0ed74704a03476999821dac3b48334998318ec3d08ffd0cf215ac5664afb934e29ce1858ed89373198c19390f886831b441a08d0d14e62e640c489b8954b4d6433b49b9895e26e44c6843b284616ec16f89fb0c96172c7fe87f9282529ce53990b914e612bc57d4a739e3e3304552936d14e5330678f8cc11e3e12bc21d941909e206242dd863b27020b7ca0987f90fee1e843dd87950cf24bfc2af814b09824e6a9c0c983131650444c34d0d9a1a4d949a7937194ea4db4580536597224db4543534f8c764d3c5478a0b26ca44429a7d37d26534db44c74d0d89ce1b446868a8f1602282c56882df01fa36741868a5d0136099412a93809a1b139c3688d0d137629d455382df01fa36741868a3904be36549318fd11b19365670b93711b29343627386d1265227e454380fd2556295412f809b27024dc468653298da2139c955932927fe0c440f3532988aa199427386d1064e4ca49c184a727221a145178a4d05be03f4990934f088a28f452d84310a32397c2a88daca7071154368940d272219945178a5b05be192c2e58ffd0f7a4ed49158a3ca6530c9c31d8979131e1c94503864b0b964ca425184a7283a27aa994c63b2382404c50452aba812479613f8eff864e0c34856434189ce1b4416c81cb068228dc2578eff217306244df4eff95f62e660c489fe95f7506c0c48a3ba03e273a51bcb01172229745688a0b146305549ad87bf0f861d047f3938886831b4427382d90c761f542578eff068228dc8e091e915f50d0677f8a31095e1b4432684e70d0a18ec21d9423147647045cc85cb03ce0d0480f8f73088a12f475d4b99a3d22e6251dc4e70da20b6451d4eff94623c7c5528cc18312407c4d94aa58b7610ec1dc942094631b4427381cb146206244d24a318da2139c0e584af05b23c7c552843b04ca28c412f8e4521723902518d01f14612a9680f8aa48fab139c16c864d0d0a50c43ea85cb03ce0d04660825f1dfe27e49c18af89dff097c33286850faa41ac22892ab040216f4332868104ee0ee477f921f23ca2822660ca39198229523ead4330faa2be49948b8e8fab097c22a87d5255726ec46788cb030d1f56a1a92ab0faa055480f89caa86b4df450354339472295452d897902aa4aaaa18c4e703960b6455389a7272228ca0e5c3290395322612a8c88a85f3a0c8378e56a85717b4a15542da03e1132a15c25f063a0cd43ec876c9e3f10dc2798f1f281550a6722906f1c2d1c9616f8724a84f0df421551b388260ebc8d952978bda155a539d01f14e514a612e929686bf18ec2b585b70a5219e416e82b306be0ad2294c817102240643cf852908e2068407b82b89cf739ec34f8eba8fdf1fbc1585425865638c434f8e1c947710ec2dd9421076a407c51d51c18bb2159c32b91c099830ee4195901f088a330451e521f8a2a176490f541384ba504aa11c4af0c764d8c2b5940d2032183c40b8672a8431a0418e820304ba177c2ff87f7283f1d6c9e987eaa83b0cac0939013068a1262660c4310bba16ec340831d0406097466087e90fea3f12a0dc42f09e650663dc8f2aa82f1e545675415894e38baa09c5df0bfd414e01c80370a7d0d7e07b81a108e2414c29441b7836e0d7aa08c3292641503e3318496a81b18ec1a8905526c542e697e83ab2171502e279902aa81318ec5688a7105be500c3d08795280f47a456754058b76) (ReplayFast.packedGroup 6 0x368a42fc31f0caa19f416f826f04b2483c406c75d1019186612c8619100e3f9c406c8332421164e7d891d9106109662c990d481231cb450a8ad1024e203432a885f0122053622a815526d620c47bf858f0b1a388417b40918caa0a242b9863b1216243c10185e90d663dfc8b6879d101e20d441887490eb644d4179814b02a2053430b827301220b7433a8677066a20742af84b30962096412d8a55054e430c3718475171e0d2c36a4091921a244432682770d0619ac16b81c5049a094412a80af0122295242fc573101a19542f48f7f106a20cc41888390e921e843ad86df226a080c42e88610c76052c42f82dd0cea19dc19a81e304b64f8242fc86310be193413b86830cd60b5c0e2824d04a2095405789790123024418786bf056618cc0d9903e901b1cb45df45178ac6145c83b880c8ae71cb48a28afb024e15cc13f9035064a3ddc0f5913304d23224596934706422ee2644c6cb04ba38d2595c72d15ae2e5c592ca950e4a284257dd1450e5a1b2c2b9832509d2429c12e8c888ae71cb42b98a15863a0c8456b4573a28a1cb42b98b9515aa2f1432a85db04061cdc50745738ae64514396863b0b722ee484692508ae745143969095142a2c9457d881f1dc249442b98b96942b1cb48a28a15172a2f14595845524a248dc4184bb98c7609742ef8f890abe159c8768bb8942b18ec2dc8a150bb6039a9a3c3252653060c0bf808b016d2cb61908bc4942b2e5c50a8b2ca64313a475051458e5a1b2c8a28bbf15a20c94980c4e924eb0c84750523995aa2b5c910c655167b17a41908b3ca12b2b1456b90950a022ab28a7c5c7245142565628ad5212a2b5a592cb2517894516396863b177e2ef4894c655063e43f634890f9a29e207a826c3a7098d3dae24d849908ba0e026c9ce670666393a593d07b02f92a360f482628bc714541df85e2823f047c209476b8bce48a23a7c4a71b251cb659383c90e5a378c2718fdd0e9e0cac80f84dd20260594713474f964e0f243b5872d1bc6138c7ee832b09ba404c0a591350eba1e843a7926b1e620b7c2b38a8c8e9f4db4540472d8ed62a3c16f872d16ea1d3c7a2c81124d51d3e3b5872d16ea129c6f185d108a62a3c16f863b0f3e1d3c7a28ad123ca282c07e829708e6068487e83490c9614fa7a2c74f0ed62a3c31d911114151cb63b58a8f164e0f2422d8fdd09c2138c9438a0b0e5a1b4418980fd1b3d1dae3b5919a9c4f2af455680ed159d377e2b3825d1f111dae6ef8b27079218ec36884e30ba219347ee82d90d5a0c2c5688abd1466129c3b54e178cc61b02709c4a71d0d377e8cd86d1164e138c16c8ddf04ca0cac12e831d1c61377e6ef8de38da2466a6efcb270792138c7ee82d9097a2dd452e84a704ca0c7412a832b1c5d370612a8e4a9b3b2a4c2748a0f05be365607e8d919cce498c6da400d801a2ef456891e514ba282c54780fd05be099412a8e1b24c6363a68bcdb502e2351a649c66519262b12686c25d1c9d324e19386c0991309947274b27801a466a57dc63b0d212a96326904e8d870cac3614a15a09a40aa504c32902ca4c02503c453094e1d5248bd3d31009228655e93b314e11e9e31d92070a2d123e82e868f0b8a28e21afc10f091d0036006835f02351d5631d82df01fa11c43d387a50eaa2064552435f831212bc31d88a106be27fc4bb91c113fa17b44c6936d1f722692452c69f1c890d7e45084af06be26544be82df0da2099412a8c891356245c76c435f91420d7c368826505be12bc12e88a5122f1a7ca1448a59c2641bc712435f9e3e0d7a450c6d1114226344ff936d23ca2692450c6d1114226548f289ab25f21d843e0940b1475228678f86d106be0b7c71491e50f290d7e80f89868237003408d8b910da22a1c16f89f901fa4d9456291e514aa097c13289170d3e2bea08dc00d0da2046c5478a0b05be03f43928ad123ca2974368826504aa245c34f8a151b29046e22a800d02364ca41af872582aa115431d826f24ea44421afc8a1114a061a08dc00d06821b4431d835f094e046c39286d104ca281c34f831114120b7c07e825d15f7385c50ad2631b192826193867f145e2a0412e85df03fa16f49908c9314ee0efc7b593b4940f099476c8a7114660b7c07e825f122f4d2c7094725801a18ec368834106be129c08d87250d3e0c345388abd05be03f412e8de30ed3052c71347258da21afc33286850e8e29c416f80fd04ba367434c934b1e92364208dc85f10c6263c4d389eb0cc609fc193873f12f21c94503864b21f2401408d473f861a44a21afc6d106be1cfc36882650ed21a7c188827f064e4fec74c83311c891da63b482df1db229c23b4c5d10c7650bc34c8ed9146609748e08769159d1cfe36885d108aa18ec48b869b061a29c416f80fd04ba1cfc238491788aa18ec3a38a7105be03f412e942f08e21a6439fc7a50ed22064a0b435f8c76269c8f2897923824884504400d8e7e00341af8b98891f0b747a2435f801a1b440c484af0c760d7c4bb91c123d227f21afc2770cca193434286bf061e47c4660845106be27ea006c48f031212bc3688a3b28161ef43d0891712fa09540064917865609dc332864d0d0a1afc1878cc11542285416e851720262872247c189095e3c7c22a86d1122e246c12f800d8da20994006869f1c8a3934986850d1c820eaca16400d8c9a)) (q (ReplayFast.packedGroup 6 0xc7c32a85c904b23bba5dfc4ff21052e3e42f831f150e19345928f270d4e2e3c2e98b9116da2952397c27504e61b4c39781aa8ecf217c18f8655012229d457c8455177e0c3c4dd8a3902aa08043f987370ec216343b34bbf8122217c53a864d063e2c9479386a715fe174c5808a3916db097c8b34b258d5e1b3a518c7250c7628c459283b9063e080c2f4937d22d217145074b25863e2e5451bc5c5227128c6048831f0caa18ec87e8b048e4b02445b68725160e2e5c56b8a37164a0c3c5088a3114c528de0488b070d9e3c9c5d983511e4e2ecc5df856b1d1e47e473b47d5960e079c72b8bb324fa0d441b38e748e4b2db408d87250faa2b440488aa70b762b141dc867f2556500c519825d04ca1e842ef81fd243e326c45087eb159e1fdca0247258faa4d949a787248fab32245b68091061e1f5451b4725812229d439289ba9913046c04884e71d152ee63e08f2a9763046c04884e70d512db6048863b1bc62c1c5cb8ad7178a1a4440f8fc126b6284249bc4a71d9924ce12e825514b9245e04884e50da23a2a431c50120551ab627186ac8ef7201c3dd90ca8c3319f430c414d865a2042048c091097a218c19289171266129c0a683211d391cb61e481650ef5053648b83210e5a218c04884bd029a24cc49b8325094e2bee735869f1d31243632a898f05be243249bc4a70d9624dc9e4816527ad24ce48b865510c60c940a6809115020b7c499873f103a2932499c091122e18ec9108b78922f1cb40a68a9501222dec25384530eaa2842431c8630642053404884bd0e5a2dec54a8ad7122309bc34082df0cb2129c229863b24d62044402890f8d9e33ba431c14d0122218c32a890f22a22282487c863029a098c048890f094e114c32a863b16d9165632a88a10b2a4afc4074863829a0244396863b16f62a5456b84530cb20b7c1378f45065b1a043ad891685e313fc85241878d9612f431d8b7b152a2b5c22984a70cb20b7c340826f19de4de20a6c32d0642053419290a7065a024425e872d0c760bc40b28fbd06161b2c74e84a71222061a178c14d064a1cb449986cb26410536196832105e20534196827701221cb443189a715f61b3c5524afb8c9a129c22986550c762b142ca86b5106a20cc41887410efe1e843dd847124d61fec26580f702de0b742cb8587056a0adc18781a1043a28ca431c2f1065a195457d886290bb096425384530caa19f431d885d12f2080c2f4881d04aa3dfc35982e5106a20cc418880f0e921eac403875b1e623f941268273226a02f485792e90911218e178814d094e114c196865504ee18ec4318b6d840617a47bf86b310621e743ad931f2269218e32684a708a6195431d89f90bd213fc7bf88330efe1eac3d0848524d63cc416e82e510c60c3c9c648638bd23dfc418875b106a1d24101885d12f20bcc40a8fe504e602f485742f1865a0c84396863b2472024425e832d029a129c39686cb0c76114c32a8e87062a2db47988811101e0bc44314b6d8abe430c10185e90d66207c3488bb10ad62ef2178c2f1165b17a43594b2b90623dfa49bc4e91d990536196865501222af418f893713d6053457dc3c909c617a47bf88310eb64d7c89a414d863e1954048814d16d924de31d8091065a0c7c488869116f1244632a90f8865b024425e872d16f6244419290a714c60cb4499c5d10d9e48f2196ca11064a129c229863b0d962f1474e86910b8e3b34413882509d21d043bf87a127920594238926b03f637cc0b7832d0435244604884bd0e5a2dec4888a1115ae129c229863b177e1b3c5528e87172e0c3c0aa8a63063a4d22488c72d094e114c31d86cb178a3a1c3488315104a1dfc3d0846d1e620d247f98bb30ad62efa487ca8110be2af20c3cb7920ba2932048c72d0c7602441e481871f6a3f74271890f063e48e2487c09107923f742718ef102963ed40c386550e5a18ec91c886310624532431c75b226915ce28c864b1e19098e4d3885f131d061e3968091079218ec7da8ef11fba2b5c0a584e327de2f12048c09104fe15cc0c3865504c60c947bb82dd24c60c84192873f121e218c486490f903a28ba486c81d12f115d616f857484c702442b985d10c9a0c2c13f866b206a0c947b38fbd008e429c17f900520a6463a0c3c0910ae61cb40c38a95142203f4486831b0e7e298c13f90351eee07ac899926304c609546c78d850d3e3632486c18714222a5407e827f064a3ddc39f913324c6298c98482551b0d15d68ab82552225061e49a893904fe19ac326830b200a3d9a048c5730122061c2ba8ac508aa243453882df064219542e8863b24a245bc8a98833159a157c3bf864b0a6e0d2487f89a6921b15cc04881870aea2b1422a872d0d9e174432686a7061e28cc190825f0bb618ec9289167106a20cc41c8acd0f8a1dfc36f8f97066a157c9aa45758caa0c7c42f9251106a20c441c87410f761d6c36f8575150e11549db898e8aeb1d6c3dd872d0d9e17441eb863b0c9a1a9c187890d08aa4da40aa82f112f2097c0d88575066924364fc93bd14a9061e3968b9708aa24cc49b8ad70122061c5084091812215cc2e8863b165619544868ac514e2115416f83210bd23dfc419877f0ea21e8433a855f134e03f414b847503420d24292853b1599243632a885f150e080c2f48737131d242e13682f290c703f46d28d990d3e) (ReplayFast.packedGroup 6 0x34048857314c62c1c508809b0b2a1a7c34c84bd16f6129c6a192c31b811a663b385ab1de116565318091160e284404d800d1e9612f45bd84a71a824b0c12a8e448ae7466c195869f1fc112c616f915488eb12c458343018b921e9a0dbd053036d0a5e7138ad084c71b4436041ad80c2131a0b3c263001a1cd40b38a63064206b425e8595149906b6048800d04c606b439a816714c60c8432a85e91efe20cc3bf867d147225e431d845b0cd6245c2b98a2f14b60b7c07e851306a2483c30b847482cf098c006827f02ce0c6c1804167801a098c13f809102ce02ac14b8699064a12f47358d27094e026c4f54699897a024457a8595894e48fa14bc00d04c609fc92182968aeb2c1c5d98a110db62a5214bc00d04c606b42ca809104fe059c22d80ab0cd615cc39a8575052e12c4486809b1a5a2fd434c91248b2b09fc3b3851f0b5a4f9418242978122098c006827f02ce02ac0d68735052e1934258937f121915d600680910eaa2ecc2ba8a94835b06b4048863b14722984828881f1dc2165453188bb8caa12ca2caced904c506b6131800d0c761cd436581ad0caa165425e8e87094e2de419085e9229d1b962778f08835b003413187350d961b940d6473582ca4422372c263012218ec3728b07178a41a404d8a108dcb0c9c2724263917628cc04886e504c61cd425e8abd094e28cc55389a7013634a405680ab236a019c00e8de7020e05ac6cd47358caa00340488b2b0cd6116c55386870ece41ac28e8735159922ee131885f063e1b9432a800d012218ec45d8a2f0c9a09dc48b8a4d08a6129c10185e90d661e74407847121de19da48bca390d0e116c335876720d6147439a8a5a9177098c42f831f0dca1abc00686cf197a3c9c45d8767097a3a1c2538b7516da2dca3b3c68708b619ac3b348bb951e2db454548b9806e00d415c47d59efe3c043f947a78bce0ed48b447678c9a1c32372c2630d5e1b2c04881728b2b116c33581271ec6126c95383a1098e15e481d426384c61654048831d154e28cc568825f04ca407c2228f511559098e131800d01221b945838ad714c61d9c54a8a1101361d5425e8b7b094e34a496182551c491d56343845b0cd61d523b3c63b22321d743a8911114211d56583864d04ee41ac3198bb30a3a1cd61a8836519651b9619586e48e4b19348f846e592661aa61328e1c8d4f12f45268a3d14ba129c2188e9484c7098c6f18595863a2b5a272c6d11c2d098e131800d14c61b2c0d6825508b619ac0938f631c5a126c2bc92a484c70cac3688e70835b12f47098b7a82e713bc745400d835a00341038dfd02e5096627382d8801b098c006865509ca09640a592ff0f8220dc259c32122990966006826309ca0ee404881ad02e612cc273827f04b224341928f8f041a02ac19085e91d4234c483e869b0136061444293e714991396048825909620032259c00d035a024419284e7064239b2258c655147228c453a448fa0be1ad2131c00d0caa295412c8a31150d09660b9800d0d5e06b4048830b0c9a12c20b9c00d012213940d686af02371b2c1929274801b09640d68263001a24e449a8b9708aa046c185830d14222a54531809b01fa1b6c3aa81731766129c0a5827f0c962dec9f38f8e823709640068263035a024431d84e50d962f148288827104a1d043d0811b152a0b7c733926b24fa41bc5bd8ecd0cd6480475884691b21046e1848a6327c62842006c263035a123c345830b061a046c04884e7035a0bbc1328d0d0019123e13181ad0966081c12c848f0c7609fc19383070296165497f87c110521a4408d8d9c8b2b06b4177811b192512ce13182590632123e0d68309091e12ca2c9c4a71a81123e31d848f14c2414440f8fc12751123e048863b0982052c97f87bf0f821d04414848f27c6283a259c63b172a29544fc809b20d1098e1318c89122e02442738a9505be02443ea4263922e024432682630963139c14bc6cf0d51098e48b864d1761096612c8091160e098c53a82df0236139c6ca89ba84c7024457c81ad0c760c241858a39160a417440f8fc10cca4ed49158aea84b302446448b06835b1c9419086a704b22b1439282630b2a17a453882df08aa024455388bb1172195431d8f7f171e20d441988390a0240643bf87510f421b7c55686750cee0cd42af84b30962078c06390ed0dca4f84567873501fa164c3d38311052e09c410781ac84c71a9c13182590e4a17a40488aa7061e28cc4d386551efe20d43a093e28d4f1c9419082590ece28cc1318091158a1c943538a710b2a0b7c2f485d3154e0ee432a867d0c763dfc41a88331b0a1e8456686750cee192c2af84a30a6e4c9c24f46a78ba61abc32686cf0d4d36163c790190a26170499d90468ecf1c941908766971f3e747954b2b94e228c616f881c8ecf098c39282590d5e1b3c5688f2704be459c566426384b2024455387250c762b542e2868f103e3b84190925115a109663928655063e217c518876704b22a1c22a8b2b04c509665c7872514621d9c18f8655061e096452a897908aa2cae0aa937726d6163c5954259863e096432a85c91b0a0ee47774d8593f233be2f492f50e764f8a5c7c72514621d9c42f831f171e0ee46778d851e4e3664353864d1516170410185e922d136662e98a5d14b649447ec93629b0b2c943924cef8e4a28c45c787670772))) (q (q (ReplayFast.packedGroup 6 0x4592055c0ab1eed0eee22584cc876f16f42dd8a388763201c3de84ca869f11c47f684ca860307148f542ff8bd60ed43f442e9877e4f0214bc5a90475059e2f0854a829b0bfc0e740ab89364a9c250409584de080c17c40918cb2129c22987ab0f4212148498f30801b025404893f5001902460b380ab029a2af432c809115ae22840c3c80f1dc212ca048c14d01222a9c05581671142205c3e28ad10b7650020a6c14d015612f40c3829710be24445bd4297812a174c1748167152a2a0432a831f08a6129c2f48f7f106a20cc80c877f0f4249ac798855f0c7611b4903834920b22a2a0c3c14d05d202ac0b3863b030e0c7c42f8300829b02ac0a6834f052e4be49b6875d27e22dd21a7c2df052f466c0b38a81094e0c7425e82970d3e0cac74c429782ce2a04253831d097a0a5a0a6c0ab069e0ec4137814d25f218ec3ae8fe70f4220ac935905116f10536048863b15ea114c32c926b063a05321d8c167012218ec53a8a9315024fcc828434f82ce02ac25e82df15020c742538313052f0cac73540ab82ce0a5c53882df001a18ec0558ad70caa0c842f48f7f10661e849b786768157003414b866b02ce29c416f8091154e116c04a86870c7602ac2e986bf15a2177c12e92df159a192c319826d134e03f4927831b20260d361a28f62852f0c7414b82e90cd600340b380950c760d3435f83b105be217c1a780fd14210ec622d8687152a080c2f486551efe20c43ad913505e6052c1368ef30c6629dc32587a70b822a2a1b3c28122e90d360b38313052e1b2c174866b001a116c0b3863b024e126c8378e5905be0c065498a3715290ba60b38091160e217c53a4297863a0a5a15ec69f1ca90a5e055800d0cd6116c0b3863b052e0af417491110e9a3c8c3b4913485d302440b39371012a1afc0068687151e177c6ad825d04da4b7c319864b15150af6048816726e202542e982dd05be2a3c2ef825d25be2a2c3258f72852f263c9b68a0a83030cac1314167812a00349fa8167142a06041748095061e059c326829706a2024400683010d7e1d9c25e8277041e1a1c15e84a7069a2af215ec2771cd639cc1b2836725e6009403782bd23390d362e082890c7623d447b8b7b0caa080c2f48f7f0d6645a441890750fae0eec1db875b0ae2436c39782f2852f059c0c08095061e003435f87670c9a024418082770c762b345d9829716e50c0613b932d20c2436401282eb020d0ba60068181012a1afc3b3864d061e059c13b80910c762c1c57a8aa7052f114c253831f040617a4359879d101e11c4877926a8303025400693f502ce1b2c048863b09de060425e8ecd094e2de45bd91291579060604884ef001a3c24335845b0302059c36582770d0e18ec14b8e8b19ee18cc15682a11b6a399c01682e305ca049c7b18f4b1eee37549938179007a2a6c7588d730e2e0d3405e86e8852f2c1c57f8b05154e2bac32a85bf063e1daa0c0c09109de025400683d32659059e04a800d0d0e0244332932f052e378c32685d305b20c3c0b3846108c613549798277117212f4332832b203e479c8069013154211142d483850aee0ba417583b100e60604066919f23b50a5e04a800d08b602ac0b3c6bf0e4902ae19584e4812b025414b80ab12f228bc5038a4c81570a5c0b380950622003404883010ae6137c9e48325041a11d4055809b097a350c69a84a706422dea2b9c30102ce02541888319001a024434f869b0d3a137c9e48165064a08347d38475015615d404d83211a61137e1808095121a2842180c00d02ce025418c831102ca15ca14bc00d02ce025418c831108b60a5c35091250b5a4f2214bc09502ce0c4400681651e9506de12f92f50e764c5a04cc6630c6502560b3800d012209dc04a830b09de4f240b283250b4616c41068f4b1bc6137c05586cb0c3e18942308463013240340db8edd25e600d44668d371231026625e84ef126e27aa04ac28902ce003404883150c9a0a5c04a86a30d3e026425e8301094e164c5538a33134e026c6a180ad015646d403380b9003a37cc08382a71b61164e25384530caa024431d831f10ba164c51c85e904061acc3ce880f08da3cc41a483510abe14dc52d4593863e17a43ea85e925ea1e7498f430193d62bd455e8cef149906b697a873a8133116c3358767024e3d8c34c851d0a3e237424d83a102be058c0d68028812b0a5c0b38315001a024436084bd060246d404a8aa70b2628ca04ac091236a052c25e86550c760c7c2ca8a3912f2293422984a71d32350430c817702f2025404c82751d9637446b88503025a45ca2cac31f0caa1fcc7f3883922990c0625e800d27260c045268a3d094e140c7654301801a4e4c25e863b06022af44d38aad08a6129c7c68df110661dfc98f4301801a4e4c25e8655012218ec18f85950602114c253861904ea09cc353809b1a824b0c12a92528d4f129c229831f0caa024446588cf15d6179c7c6850325ea20cc418880f0f561d6c9358487090a1fcc172811106d605449c3430184022bd41808b1c8b2b0c7c42e89ea852f059c18a800d012216548da829714c624e458389351422026c48e8767097a2dec2538d410d3e350a14bc167062a00348cd832b203e1a7c80986c10d4e0c7414b46a78122111436d86a714711b6e13282551c61164e55e89a70136164a360c7670b563f722cac167062a) (ReplayFast.packedGroup 6 0x43b41be85ef20fe0ebc913494b92920a842ed8edb10620c8435b4949854219f40a885130c9a2da45ec8bc10b6e176c27a8949166e0efc21b940b0f7e1e4c3e28efd0f912526150864d17b2054435786c70992193c4a4857717aa15842748ed4929317bc150864d178213d45ec81510b6e2da422a861b17b2176c82183210d6e20d441887490f8a1eec29484cb0abe165c99848ed8abe15848768bd485e3197417848218bb61ada133c20304ba40bc133824e8fbb10dc34b88211e25178e7c5938e855705447388e930556406a150cbcd17b619345ef815112ca25841b582a115cd15b62528e4a86d709742ef867b0b6e144c18e8203205e209c40f882b0e921f143e48f230dbe3dc489694130a5244d419a81d9017e100c2b6913d027242fa150c325179a2f6c12e85df0c9a2f7c0a885b712ce258c36486350c42186c14390a7175229bc13281fd053638b47278f890bc610b415084ed0ac22ce416a82d3078e2f5c090836a8bc719ec28982e9104e40ba1bccb19086e504a1b5c5ef039a109c21080b506f10546327815106d62f345e7436b8c9e054419085e906d62b6c5ad8b5d0c6a187c19290a7142e29943489069229e20940b8860f0cba1dfc238937b16f90dae327815116ba20b45ad415182a2193c5ae86350c360dac3ee8ab511da2d147478b5f064e4e9452281fd2456178a4a3c635245123b60a8864f0fba2ad41b588ed11d633045af832116ba18d432a85e924511f761b581510c9e2d7431a87dd1eb22d7a3eec1510c9e080c1b58b5d0c6a1f745a2901f0656178e58a868f103e178c8098b568fbb1f740a5861f245a479a3eecb5d06d61cbe89a8fe325ed0dae327815116ba16e45ac415186d6207c77088bb02a117960e28e6686d72d7431a869082a317948f48150823f43b4913811f122d05460a88b5d0c9e0c9456f93f916ba080c3278151063619ec31a861f06d617147d487dd103e185417f8b2f22ba2e6c9be8a1a86d72d743278151063618d430f8b0906d62e6c244c3c909c10dae348881f2772286a171d2ff1eb63ea20a8c9490c9e2b7c50d8b5d21ce2094101881f1e461eac4a3894b0c9a0a24310861f0c361b2c89a831d029605540a88e7105e62e6c15082ab062a185c308915d05aa3ddc72d8e05041e2cbc0878b7f05c61cbc253836b09112526327864d214e1b2c4a68949050e299c12a826509d2393a2f2c5e51d1f19545ae8bc98c6a2cf2416c5e904060c8c41690e68bcb18d45e6864f17922d742f28bca9d0b010401f81669bbf0ddc2504bcd979a466a2f2c5e51bbd39d67bb90b1101539ce32b85b90ace48c25e6c64d0da1060630d818096bb193c3268bcd16ba00340c48a188157049c055435f8c6a186c3d587a1090e0d7c33b4e6d89663c0489a47fb8bce1404358470989fe1c243fd4e6785ba0b5a72bc8270f8a08fa56ecacb15722b748318aaa9cab3cac8ff8bb09c4f12f47654e2187420e0a709c25d147937f67c394129be70b7c31e86749be31a7c7424de7885e13dc7894dd189f2370632e8fa09b4713f48144d9d8cba12ca6cdc6550d61366627a90a4959f0eac21149a993522b3a011c01f004605a24d4c189135136460e98ffa9ae308b429044d58c6603cc26a81689ab7392c6c784691c75350e1988e5a9a832dec1a891fa9a6f003c39181589a63115c27e900e9a534adc9244d27a02242aa67bc7c50ebd33be7bd924b0ab1152e28c854a8bc719fc2f14cc186520a1a649c395279d32262e691be99070c848c54bb389ea3bd208cc059023123de34388f69763191488341678cb6059a5cbc5ad27d12dee3228fd496f30a048bc46bb8d121aea2abc55f0ac6155c5e9475380d216022e1c5c321d606a43a94b6d82664b4a595d329019e060a57fc5c115792be61d5844695d7198494b48cf8792174446747a38f460f8256bc041007a1222566c77f0f421392562c5cb20a52af61a88abc8d5b158c35691dd1fd51fbe1da87ee957b10bc15847698d0e193c13d8768955b15ac4d3920d15592a4e2ec856715252ab62ee84370bf52a9e2ec85fa94ef172c32584af0c761dfc3d08a7695430d242af9072952748bc7f54a8b9f82502a53bd3c71fd529d62899147134d29c606d911694c7080c1794a3d8b763f1251cc5dd086e4d4248bc667122d28de21b85fe946710ec2dd85fe9463176c2fd46c18bce1b0250ac5c52785283e28985c1140f1a042f482030f91269e31c9222931f1e8440649798ba6320a49cc4ab0a211ae67f388390ec21f0422b84ff0d721634269481b8ace206a49bc15525dd246627d8ef8922f0df4250491189f610dc28844e58c761392486c5d109c61aaa0e5c4e703951b86101809b04ae0bcc37081b084a7094c8bd823691ef146c3b448dd83723fcc1f88234919f138c3b386a491973dd481747dd8fba0bca450c11d098d217631d933c8fab166c3ea482f8b721a3a3ead1a507fa0e94226477b84f20ae407291e28ed70ddc1a3476988b643423b3c61f09b11d5610182fe8e6b3f8c17947258ad6485441746db8792138c7ee46c1876a4c2a356c63b20c9151e2b385468d4f049c335861f0c4202aa34cc5e90b2b1fec2258f2c8b27193418590d6885310a40b445758cfe1ac4419877b106115ce1878cc08a97146c2bb8cfe89cb114c9f644dfa07e127223ac5d10d59118619185e90406)) (q (ReplayFast.packedGroup 6 0x156c1e485bf09c2052c0b2872f15c9156e070864d015605442b58bdc89db033c546435f82a216fc055902f104e1e3c55e800c869717bc1be891702ea10aa070c35f01c202ac1a584fb00190d7e2f1855b064202ac1a5861f0b1e054432684ed170a0d7c5c28b33023e2f42276c65509d9156e07080ab069613e4006435f815605442b186550c6a187c30d835e8a4f129c1a88fa921123f22276d11d134d11ce2b5934c86bf3e4c7d883691066125c3d0908e869702ac0a8864d0bc613b2172c0cb018a086a070c0ab0caa0384128c5e90d6103860a888cb0a4e02ac128858f0c3619340a880ab0a4e0d7c18f90fb106619543d085e90efe20d43a486af0c6a188433986770abe15bc2b882dd05ca03840e2855b05ae1b246a98e68855b0f247928ef081c30c7c4098f710076096c78c846101c201fc30b8273055a00b40188472855b1b8c36a834b08d9094635380ab06be0c7c87d88330f421dfc41a87490a4e0ab432a81510c9a0a2431a86210c3e186c4a989510d822e04093937b0ce619dc2b7857105ba0b942f482d704060714126825104b61ba436b8f1908c21c2c0a580e100fe185c139921d0da62e7c1a5873701fe11ca360c64d0d4e25444a980ab06be0c7c87d88330f421eac41a87490a4e195433e81510a2618d4310861b08a63cc493590c5100e3fbc2b7857105ba043c13a85e905ae044410181c50e2e093412d86e88d4f02ac1af831f21f620cc3d085270caa054431a85630b1e19ca1afc5270156195432686210c360c8487d88330f421a9c19290a706be1b04529881526822072360c6350c42187c73a45278156054432684ed99062d92247cfc1212d112ea05844b0ff50ab62f180ab0caa19f40a8864d0c3e0ab42478165260e45742f486b1106a13b4360852711ae23549ed45278caa17a435888352032144c9b185268d830594983889111264f6a293c67d03fa1b0459944ed8a262bc451a8a4b223e2c6a247c2ad0c9a0c9427683211d3d0ab62f180ab02a2193c326861f055a1b942478aab15962b745df84a310162b0a247c64d0bc6054405582ad0dca0c7c29386550d6a20d480c9363091e2e8a372c2ad0156178c32a81510a2619345788ab9169217041dc831f0d6a281c41a42ad8156195430f86e5063e1ad4418875b055a4fdc8ae42ad855a19342f180ab0a4e0542156c0ab0caa1ad441a87732032178c0a8864d26c62ccc05581510caa1ad415688348ee7178c0a885130c9a2bc458d85c1076a281a372c5e30d4f19344d7864d0bc6062456a45e3815619545e4458f895e0032293cc8316150d7e05584a708a60d7a281c31f056110ce32e89f28847129488d43e19dce1f0487843798b624f2219fc14b076647d2158c6b70d6a163c8a142ab84060ba2150c4552761065630f861b094103ee1a891fb176102ae4a482a102a219340558b6916c62d1c2ed87d301f646e432d8b61129616fc0ca894d0fed06561bc8b5081f705443268b690b7e251a055c0fb12921f4c0558b2305422e842ed81510d4e16fc31a861f205e1a3440f8b9d1dc23dfc32e811f16e102ae1508321129203ec15080ab0a062dc4357864f0c9a187c30d81951592049c81a832509421b246a7839d05563a920cac6a7105a0a8207dc6a70542187c07d833f079213840ca81650561065615081950bb60544353861f067e0f24817881f1dc213841f084230cba3dfc0b2831f15a5108e1f082a1032a176c0a886a701560cfc81788270f8a1f9c80c83d701f616fc31a8b7712962edc2b08f890a4e17ec3fe80cb04661dcc98743e181560a8427c86a70c3e0cfc1e484e102ca0f844168ac087c3187c19f83c909c20594150819502a21a9c81788270b7e252c1f0882d13510f862b08422832b02ac19f83c90d4e0a845dd84f917063ed40ca433f81f602ac150864d067e13e41f08b830dca2cc21f0c33f05421abc32686c701f60f845768445087613bc76243e18c9a187c3c6433f81f6193430f878d16510ac64168ab0832b20b457040fb81560a8427d850316ee0a8405584fb0d4e03ec0ca42ad876a283a0cacfb5105a2b4a07dc2a1015613ec1e48b030792193c19f83b30b420a842f381510d4e16fc357867d0a26193414483511f52178c413895512ae40643c78a1516f62ec415883e11446077c1cc81950866026c53581ab1b0a1cc415686e30d9203ec6d446a7815619345e081510c9a2f642db8949174e0a8430f84f909f62e2459b915d129623b45ea8423106a1a9c7d844238bb6187c30d87e70f8a1ff42fd8369085a12840ba8422815719340558bc1031228a23c6c4ef0f191a9e18d86a681570a8405585db02a21f4c46586b6929b1b6481747d386420a822f1c5b706a2178c7d44697a05e0542055c1510c9a2f642df82a10c42187c30d8697103e3b844a68b310fa63e3418d80ab170525365dd82a10d5e19345ec81510b7e1a5c40f8ee11fae3c6c36389491742252c25e8b83094a3b3a4a5c5ef079e193c30f861b06fa428c91383ab20fd252615081510c9e187c30d89490b7e252c5b18bbb05e236643b88b830cb62cc44a68f1a92970a844a481510b7e18d4310861f129613d428084ff16522ddc08f902f176e209c32d868d0fce0c6c9028f949297252c150894902a216fc32786350c3e186c5a88bb3168240bc3b8881f16323b847eb8b61129b) (ReplayFast.packedGroup 6 0x5dc6e143b78ae22e4c5dd825d04a62b4c2ef820306062f0497c8e290ebe0b743a487c5049a407c8f3832b0cca071459485a705a628f43188b0309c61362171cbbb0bbe094c569820306062f042b88b930d020edc54892f91fce233c84f8b03176e16ec28a82e30b310ede5dd85df06062f0450685711726094c5698681154a25e458183b714be1b8404d8615224e0b8e33282e28c1f0e7c1c143038c1e0c0a354c68727ba138234bc253063a2b4a30cc4530cba18622b8c5710d521a5a2b8c25315a628340aa84c10f8215c234bc25315a628340aa8697178613043e08b5108aa13442cb858d0e6d1aae22a909a8d531a5c5e1850116521aa45bb892d1252196c5db837d213a17bc08f903f07a30f4405a842a8d531a5c5e184c10f82094c5698a0d09a70c7c27f865d08ae055426986b926cd1a9e0aa90b48d2f13043e0825315a62d445068155266e13aa344c5bd235d183628985bf1f4640ba2c2c6130c0e183430a85848c0b4be467b85288afb146c28c857c8bcb0d241a88ff3175d0c0e5e1825315a617942c48583063e1acc40f83028bcb2f0c1298ad3063e2f0c2f48bc304a62b4c10185738eb215cc30591628ae73dfc30287588983094c569831d09821d841298a6315a513061298ad3063a094c569826f152209b43058bbb105213045e186850cca20bc5e086890bca16f42db8a5f175e1afc2b9468984a6080c56945e59776094c56987ff0ede1d2c49589270a0709bc2ef825d0a52504c19a912d049a0e640ec80bf02724b12171c3b505c513063088bbb106e3e02181d0e716a10ba62e090a885c73d9459442858f8220dc3e18fe70a05082e142820b060d094e19285e504a6297c12a82e905c60c0c5e0830b141a13048998f8f261208346ee8f2f02da3462260c5e506062f041858a91141a13045e185e904a6297c12a81fd05d20b8c496892904fe3e3c7bb820d04162ddc32e84b3106a1d043a49157262e09345d78b03038a192c6448f6105a10c0e260825314be0954171868b0d9638d417182e91bd6094c506830302da08349248d3489830ba426045e59f7a0ba62f282e917860ca41298a5f1776097c17186a916a2094c52f868917822eec12f8a0d05c60c2c548928701fa09946c3468985d22f0c307c68b1bc50ba6264860f05d2139c2e88a0d16a21abc17186cf247a2a4494380fd1b3e0bec6d242e98c1e0ba435782e30ba21a243678ea08d130bec33cc6cf0d55183e35784c905c613a43638ea105f63a2a174ca0d05c6094c52f8b03236a34aa171c32117863b6412982e30632183c1298a5f06422f0c80f8b29125a24a46608b93172e09540fe831b177609942de83bf0cfe19948d384c1192e1a6c0a582e91e1a1efc22884d28c1f0b8c54883211786407c594892d125233045c9866504fe0c6c1298a5f09fa469c13190131fbe2ddc34d8bb7177640d4904924b23962eba171c3211786199418d8a7304c50a5632480fd0529094e1298a831781094e1298a910c861a2c1038689064a3e3c9e4814b1bc62f0c3658b930d22207c7e0868b167a0c8430791c905c513ae80f8b2885c72f045c9877116521a347508bb709d617541f74253925a24a40558279260e429c18482e3160617543268baf04a61afc4bc86790ef51936184930704f2436495d906084a74f645c98bc105c62c0c2ea8bbb260e052c18482070d1218fc8178827103e193480c8fc109a216341df8b2907de2edc2b082531f110b8e17193d91725193640f8ee11776429c18d860f1f021932171d307029602ac1dc82e30b3a174c2e78bc1175e40bc40f8fc109a2114422b82c30cd62dda171d30702961a5c5e082e316a11a5e055830907ae4c1c8538279125a24a435f89791dca19e60d986bb0d9d193e04280288c9b4e945e145e582ca2e4a2b8d0dd16a115be343937485eb185c30783230ec60bd22acc17f0116060a2abc0ab006e00d415b455181561542293c8a51c490dae1948262855700fc6c84181a45a1b120a8c7c522fd0386289833f0fea0daa055c64d030203840558151055619345b5902f104e1f1411f8b6688e719647b7436b8bba11ca1afc3a307010cfe3408754815705442ac852705560384055835f170d02ae0a885590b7e0aac07080ab0c9a18d430f937b06d60cfc2ab867315ca1844101831d0e6a4bda19fc8110db20cfa1b5c2ab02a215641afc5bf06d60d7c413436b8d2e1562133c5df06d600ec13345598a4e0aac07080ab02a2193431a86210c3e186c5ee8b8d0b6e1564574937b024e177c1018529063a09743fc87f50f42409433c85e5049915660a8864d01c22f742db8527171a0aac2ac855b8ff214a22acc2ab01561e842abc6350c42187c30d937b024e0c9487186788a4f054432680ab01c20aac79888110db20cfc2db881706bf1f14294433fa05e2f72155c0ab02a215ac070855b05562c342b18bd316ce157c2938b8721da0d7c59a42ab8ae215bc0a8855b0b7e19ec055856b0abe0384289864f0c9a186c5b38ba50da240bc413881f1f820aac2ab8559067e0e7479f8265249a178a155c5ef166a0efc99b82ab1eae052c572930714d9178e71d85251bfd0cfe0a880ab0ab615ac0708b670ade2e94817881f1f8216fc30e833f15ca1cbc0aa8a26867f4c1c19f8f828ae3054405585630ad603845e9456f81c202ac0a8856b0c3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d40698f351965033e49385ab0b3a0fe406786bf09de3322067c0cf261124ae66280cb017e03146468c1117f2249e0528cb283d707ac7d24917870e245a490cc370a3614741c38917041633341c78cc3070611e44014343870e188c31786290a361874663838d25060d0a48bc5190a3641b463f490192020b0465f86230b4a1b14190851692031c4c480490388f2146c28e847f0906331c7108cc292032a6c61b48ed807e076437148e7807e00f463a82c5186d235e2b18ccc91970e1c400838f11831dbc66148a58c5e187436382b522b5224e1168264814b020c052488ba55e2eb4612828902e204cc07f487f8d8e32ca416c0770a361474866931b198a1004207821519850d0e1a18cc2902b02f40638c0a8ac3158c2b084d8902700d428f851d01160394014480d82f603d2405c80b07360e6466d480ba26e33b2403c5190a3a49ba400c3950736331a3fec69f06311fee14f92628fa70ebc3c647a7827e1db2105c1f904151e360fb857c83df146428f81ee8ef708b49844773837a0a7411d4771875e15f21f4c1e91f490d861f483608edf146c28e849307051db628d851f24ae45aa3b3c0b5084d1d8e6678cc307ba2fea28bc6cf0a2d1d1694d8cf48a2f146428d85770a2e1d1467f47598a321474151435f8a3614741af47458a361d142b5856117ad1d1628c851b1cc62f3a39bc5f919391b1e28c851f045207be0f781bc8a2f49e436785191796146c28b8bd287f70fec1b2457197f2313c06081331a4d152607592d88a2f13642b18cfe86d7195c31c856320f21522175d30d075611320b0c161036d08369e5887484170eb42be4161801a2d520aec3ab1fe905361b5814d064a3f0c0a281490d7640d40f5866b04fe403409383070416049410682ea829b0c947e1836b029201bc35d90350cd609fc8069225024e05840ae82eb0ae2053428b86cb2601145e81a86bb02c219ac13f8325201a3f0c093836b02920574175814d05ba071439f86c689bf00340db42eb8cd607341bd84de829b0c947e1836b028a0524175806f206a07ac13f9225024e19ac0a685710a2e1a2c18c84e90d961cdc6da8ecd045a351c0b889e70b1e28aa2b8d22b1ed5145e81a83251f8607ac0a6836b028a0524175806705ba09fc91285170e7e03bc2b893090eb21d8c12a8e4b1b1e1d1468f47598d3e09543ac876393ce06245aa47598a4e363468e87458b1e05c451545178d961d121b5c6bb206a0c947e181eb0cd609fc80682ed0b261d6428b836b145a06245e245178cd60c9413f90351f8607ac17686bb201a164c131866b04fe0c9480686bb206a3f0c0f582ed0156435c14f90a70b260a24912812709d21b2c28b8db51baa171c3f1807d104e1d040fe825502e2086a3acd035064a3f0c0f582ed206a0c948538fc305ba0714363c6c70ae11d5638b81148e973b142868ed28e6f1cdc727474596d62a8c2748d9514591cde1988ea08417082c0e74735980a05c4619472f801a239a35dc3251f860b7400a903503d6073c809827f00c20bb485386bb00be4c2405588b9061600d40e285710d8e21d44b189690d96095431d906902e2363a363c5e9064209543a2901c8d7723cc43f915511e115c681a83251f8607ac093866b0a2e48ac8098263029a0c2c93e906f1ed5145e1928fc305ba09fc91286c70ae21aec28b8a590caa2904372c63b0b1e061c33b45178ae219ac13f8325201a40d427a8517111e2e5c9f391251f1e11440a58161099a40fc3e081cd106e3f5c53445178ae240d41928fc305ba071428b912508a21b840c489728dc3195427a863b0b1e123c91d45178a3614645cb88890a2e222a2b8c27f064a489452a8571001a290a363c66b0c3e049c1928fc3206a07ac05582ed0292126a360c58f0ced1aee0c489808d730d9c78846ad9ade103c75a46978c6e39ca32fcec71d6e101c6ba42e3879e0b8a30ac05d00b212fa302c5e71b350f561e98f2507a917962f284f909fe2e422f2cb7509ea2dba1a6c5c7064244848a641678302059c1a685e50c0a13e4490892527b51816480890327b517964ae895b27b50de632b86ac869b0de47da434b808a0124250416783022b9445f88c1069a2b8c56884f909f62afc557845b079e3bcc0b1834b13521794413881f0fce3b847d88f6306d20ddc0b38367038a376a2f2d0e7156d166633582810c650d360c08ae515a213e427d8abf08b62abc1e78ef3069626a432d8ab70db62aa426c86ad15b2192c2e5834c83030cac0c042bd857a397a0c0c18115a206244d5418182ca28243138631030115ce1988e708973012425c45038d9e3b1a275c40109ee10bc2228ebc89b3288c0c481b68983115c32f43b78bd215ca181c2d302ee0b5a171c5f1085506de34b82e30ae22e4c1818bc1036e0edc367904e876f15c45c981b707920c0c5e084e30ecd094e3a8880c836f2eec1718bc30bb62c0c506825315a60edc52f8201036d0ede581825315a60b8c3678303178225e4548826f16a22f0c324861916ee16ec10184610c0a1e9c32d855f165243b45db42e3941a13043c8825315a624ac4938bbb076e2a441718b030b76136452f8b510bca4e3c27544d98b76080c9f186e10e761d043a190250eda200428142e3876e2a442b88b931776097417183031782138c1e486db05b213745bb84bd04ca149c7188e4d08fe) (ReplayFast.packedGroup 6 0x41a0d7c51d000614641b241ab87421dba0d2c0432191038e11c8318819f0fb4277401b87da1bb2002d2b71e5d000e66480050006309400d809787564b2200dc01b1996142c663401b9996001400d8cc7019e000c61286230c5a18bc30e809709921aa424a8bf90262038c608413580da4612098c0431025033e23c847b019e330a071cccb0a3614740718225163a0e142078cc281c7332c200882d0f8e1412067c51b0a3a183a04bc01b198e00146658003184a188c31685190a3e04fc27480e3186e0d0c24d86bf17f200f44818131001623d44f58b73149a1ed404b86e903a206940de8c64803700140018c250c4618b4317861d26261aa40018c2501c62fe40a383ab097e11e49898c4f0036030455d80ce81c70fb4273401b82da139c1f68bf8800b332c0018c250c4618b4317861d198a04d40648005189e1aa40d58c37025a240c0718abb0e3605b43db8bf91966006c66392e709d21fec00e86bf0d3e492466a41ab800604fc6124005826a33146658003184a00d40729313198e04ec002801b0f5e1bec38881ab008a15247c88c1100ea43320d5ccc70276045461b4135998a143466540e381be240c08940cf827e30da029d0032599006e6628ccb000630941cb800b120600140718c36801712dc2c784ba800b332c0018c25006a16942d5851b0a3a11e4481847b186e330c02283850ece3e42001c0cf194a4a240028003001605c45fc400b800a000c3bd929e800b033c65280f703c2077464688a518c9000e00d8cc5019e329409a8003186e036c0058bf900a603fc00280cb0eda3232029c0cf194a146428f8289051e3194659822f0381002e0018c3701b6006c66280cf194a04d428c80c5000a03fc144828f25223192002c0db007a33140678ca5026a00b428d851d0e0a1c2c38886e9070e0e2c66192dd0705000e00d8cc5019e329409a80f7005a18bc28d861d00a6000c3ab870b01920014608803b0dc61cc40d58c65056e0a3c07f800b035e264c173927911ad082e28f851d0066193a0d5c01b198a03240168053019e329409a8005182200ec371900300061c2c02280f70a32147c28e8037114a3234105828901fe036400380dd0052313c0428bf9013a083c79f81aa8417033c07b88a5191a146415d81ab848a31d2002c01b198a0324001870b00a601140678ca5026a00b428c851f057e32340028c65006e152462780dd01fe0a2415d9273038232cc63a8ccd041e08bc4768bf92006082a002c0030e160afc646801b198a03240298045019e329409a802d051e087c07f8c4f000a002c2a486e300661cc45fc821303550afe0678ca501ee2294632821f02ea313a001c01b1256006c6628053019e329409a802d0dd200fc63a800300e23e92001c02d0036331402980cf194a04d4374803b1822010466180030dea1e1c28d851d07021dbc2008cc719961424220843d07ae0afc04e931917f10afe01d8c11007e31d4107825f09da3232029c387072e0e2c4608cc68037033c07b862f0c3a006c15b88a5191a0ccc652401b819e32949448053189e03740678ca5026a006c07f870b0e6603dc4528c650a36147c92b826518ea083c85d420b80f2030c04e401b80a6313c0678ca5041604d407b802d0c4618b431786290a32146c28f851d0c3a0a3c6328cb3006e22940df92730036070415d822f191a01c4666820f18ea2fe4061803f259a1bcc37391991196330c949903c80a7033c652813501ee014c06380c1017a32345fc8c11114a00cc6b880430a92328c6658c37120629c2029c0cf194a04d4016851b0a3e0ccc6598c8d0d8e35c492b8c6517f231d4147819304ca083c02982aa8417146428d81d103ca33341d6857a819f240480180cf0416323440080c711ce04cc15f87310e0e0cc465f8cb305f621fc0779045041e1afc632831305121fb400580fe90ff0afc1058c8d19660cc465f82fb018e200409989010e0e400c2d6859d17f221fc04e9189000e0a2444582390621239e06a80d117f2304443f880d80ee0272105c20b10030afc067817117f21254664420b857e082c5fc877b9ae232ca105c0cf1202400c060820b182201dc3bd809c8417030410582bf12021c1c021808b0266462407f820f01b240847c8420b81820a245d68c65019e082c66681df1202400c406809d000e332c7e788e712021c1c0168129029205040808cc7100230dc285890327c20062406c0cf0ef7083c2b842bf989e0afc5fc80cf1202400c855820f10fe32342b8c1f501ad0afe62780dd11ce033c4808707253e04cc07f8289175a31942b882bf03be082c6664571819e146c28e8387009e082c66688cb071e2484661871707021c042008419227a304215fc0cf01aa32cc15f877b19190afe2b88c11048a091c63a82bf197d15c60168133018e1b9c395929f0066033c07b862d0c5e147c28e8043010600a407a81411996063c2858cc703d70eac26340cf81ee18b4317851f0a3a07ac63a80cf191a0cc465f82451822010c49385710066020c40680288ae3249c0f58c75019e32340ea803f122e00b45fc887f0ae1249e0678c8d03d631d41988cbf048a05e4608487f8a32147c107821322b231920e9c1f504d1033e0678c11124e2fe403b890103d631d4495803f122e3314801802d026621fc0b88c65059e074c373872b0dfe02c4217818e924f)) (q (ReplayFast.packedGroup 6 0x18bc28d8bf7060e26a4362821e80970394064804b0c52029465a404b8a3e039428d9257017a012c02682a31826000c0728225183a147c28c9087180e149405c8c090a8a074c60c8c1d0a32146c6068671178d013605e804b0546304c00180e5044a307428f8519210e301c29280330172146c1d5804d056e30242a2893d04d501361d582bf000602f402582a318260cdc0728225183a147c28c9087180e00cc05c8045028601cc0f48c090a8a01343be8c9307ae1122026c193009a4bb215fc04b054616942d5842a856f011c13542a3817a012c1cf91ab183509ae378876c81d7106410a404b8096188c07580e50c5e0fa427642158a36147410a404b8106012c151817b04d50a8e1648c3e84d7020c02180331f2204840bf4225875a1e32025c083008600cc7c880d90592012a0d7c33706dd012e05c80b7021e012c0278003080210641128cd302260cdc38b878506dd039606380c9102a1ccc648808305923252050c1d103c607940ef80e51901014606e8f4e80330e2c3744007871e1ba2001c00324b6000c28c851d0546146c28f800703a2006467681d9039e31ea00cc0030032146428e92b5000e06bc0ec80a104d6000c00c8807056e31e42878050856f001c0e88fa481cb16b428c859d0a3e317c3b98bac80a3014402681d10a32147c60f8beb18ba05c45d681bd0512083c07241af800e09ac3278bad053a32ea072d18905c10286003826b0006006440385190a3a4ad49578145073a31748c282c5014206bc9568c0301ca183a0d7d2af18ba0b1402681df056e2fa41b08c35188e143c07fc16d1575028667681df18dd001e13580030032201c40585190a3a0fec66d8007256a05145ff918518aa0d4c09f8c3c800f0fec24e8cd1000e000c00c880719b6032467685190a3a4b54615802d23321cac1b283f10dda2ffa003c0030a320e7413582dd05ce0afc1fd8bff000600644038cdb0192202c35481af07ae49940038c5506a61b1c61e86f30dce04fc96a400780060064403880b07f60b9c5ff826b05ba0afc35481af07ae49c466d80c900de461496a92a90dc605c48018707013e0284003820f01fe0a243fe91ee87f714bc1fd443d8dc6400c36343fb8006146428e850500060064403857b0032000c403880b04d60fec24e843d0d5204ec16e87370e8a0afc38586e300ae400c3cd86c70886309c95d8c508887201c3ab814524ca15948c2806b00e2110c2fc826918911d5e6148405185d1c2e354813b05ba0afc02b879b0e151d1696080028e6f00640018807101609ac24e86a90276146428e802d00ae1b9c3cd872b0dda4ad4385c003100e2ff45fd930f18011bb60b8818e887b1aa409d82dd0006201c01c85190a3a49941b2805d00de0fc495c82bf0dc6015c801879b087a333c5fe86c70aca314c0b8809f059e000460b84810a9230ea363c16d26450afe016802f00560afc5f146a98e160b14945453182d614c22bdc0b90c524ae404191c287f7000c28c839d000600644038ce101924ab409d880b19ae01041738c030056039495142e780064b0400c426b8006006428c851d05ce09ac1fd92b5180514c606e92d287f7000c00c82e704d6201c28c851d06ca0fc45ff8bfd17e619c428781b685cf16b428c859d0a36147c0e882e703c607940ef81d91902318463981bd0d8e3cf2173ccaf03c2077464c8c710f4e2292135c6a900060064403880b05ce039406080030a3214749328365073a01ac03883d719ae0104794925d041e09aa072c00302e205b461880e518b10b9e00183fb05ce05c40b68c2101ca312a173c0030032201c1fd8ca90a5e030401586a910160b9c653804123321e5c28c851d24ca0d94035807107ae3ca4221820f04be09ac64043fb8a5e030401586a90006146428e85310af630ac9328365073a01bc1eb8cd1230a466462a86f302da0fea2bdc671036d1596614918518a514c60b892688a5f000c00c880719bd127617380028033000c93d801887f7027c1678079183204c462a4361a55e31746338481058a30d215fcbe9255e2fca00cc0030a3214742ce80190b560fea15bc1e503be32a49578c6a8033000c15b80190192337200cc52f19ea159428c80030c5a0afc1ce92d5056e14bc40592770c4633a46168cd3005a01042988c5701d612741b080188a63146400182bf073a334c0208c2d005a33a415b8cdd0aca4b5493b857b238a466429881d9195a0b1463e40198a32146c4f7801913d915ee61f83611575159600182bf0a320e7429782b70aca315c0b58c2c8acb18b431180eb093a1bb42bd40198aca158c00c457ba4ee337465c8d710e8a2dd215fc2bf021a15ec14f8cb88af7000c15b852f19ba33d465c88930af50afe15f80028e67031c0608bee8e17010401f8c768ddb0d8466946a9827604e4655464f83a23e9462e462981924b5a30ec00d14f5183e62c8ce118864d5c67692db19ad15ee93f874509b1158634f86d0897f146c54b84bf0ac215ac54e452f8eb2000a28bc31f135114161eb836489db05e416d44bf8a362a7c54b44b7976a06da1c2c12b14e10e0e1c6852e86c333a42408c3e868733fc39b8ce485cf14641ce42bf80de499215bc5190a3a0e941b0422599e6334c2418c3e843f0c8c28b420b9882082c23d847f1871082e6688483187903ae02280eb04150396072926500de) (ReplayFast.packedGroup 6 0x31b46a883db0656380a1edc5bb048e092451e82ff0fe90d861b0805f006a018c134825d1b150d8611a805f00c60a3c1b0826904ba38521b0c06100c60bb21a0c25722750afe80f820d847e256c0d28969046a465440f8f2325f2083211ac23f115e407c45481a5115a16e444c88a3086e504c3fb86d92756226a0e9c3132665069615f81d30d16018402f8033006e018c03281a50b0209a417682350682223c2bd887b111a0b7c12e856b1c310d060e982bf034a00dc02f806304d209541a08943016622aa1a0c2bf00c601940e9858100be09a40d282551c560184176930308850afe0e9806100ca0afc18784c70682018c0328581204206242448865107a21a4426856b04aa12bc72443418e5e24a215fc2e1057e466a17bc05f006600dc03185a90c1d0b4e35285d306210afe1a0869f057e0b84031806105da00540e786650656479c16985a722ed0afe34f806100ca131c17b83610d020b8400a80630682073c33282ed03a6017c019803907b611341fb832b05a60b44136812704060c7415f890b1286253c48289150eba29f426043dba03e0b821a0d1e905c103862db80e0857f0d0444d88ef057e38a217bc06300c20bb4170801500c6199413f832705a6404c0e742e1847e21d40c48934809f013c6b38d69080a3592106c23f041a231a153c56b1ca5096e2db85250a5108fe12d81d3054e1954259883510621d043ad8321047e24fc17082f7117e1274101888d0fe6136c43442e1847e0a9c02f806304d2096c01b8f99111a12c429e88a8847f0a9c02f806304d2096c0e9823f006e320c1ed82e11f322224258853d114d0f6e1538c830642195425988310eb620d43a0825b03a64db4453849d11124ef443242a780c6019412d81d30b02017c134803509b2250c190825d07b6253c28d82a70966208432e890521da23842808915098609ac47888d3089222ac43680fd0862362a153c25b03a6250c02f806304d200dc41a8741054e230c7cc888f22ae22ac29ec30b03490a9e26c825d04b6074c4a1805f00c609a401b80390b6e20d43e285290bc620c43ad87410a260c8410192f9140e22ac24e81a5111e1a7410d93bd054d0f6e2db83210bd23f4c7c28fb085ef195445f82f71151096e11f895904ba0f6c11f895f0a7a096c4488655047e25642f48c83096212cc4a288ad106a02ac3e2850484b708fc4af806100c64ccc12d88c5061222b417682df1c3514f602f806304d1141601b803920a614f42da918c87b71abc36442f784de1182153c3b3006600e434f83fd108e0f6c282425b8caa17a411f8035006600dc01c832304061184359916d229a182c136826f101e20c4456875b1fe6155c17b894510e60b7419a867504b606240b682a70d510d86031806105da00d401c88c3112e0d8445a45a389ae05a224ec05f00c60c3c1349332854716dc01a80390bfa14946c4423f8de209fc327823f0c6a0a8c2ab82dd105e20ac1908d5485471bc411f86350c9e176c15182571f12157c3628f050b461bb4346891305e21272376c03700721dd22d1c2a30c9e16e42ed8257047e18d4378882f104e1f142ff842d006600e42d146c58c9e16e42ed82a304ae08fc31a86f1105e209c3e285ff085a00cc01c86c5113e168e1e483f90b464f22362c89b0de20bc435d889c8547193c11f86f10ce221ec151923310610a8e327823f0de219c435786c511020a8c6e046c58d761bc231ac6350c8218fc2b288ea8d1b226c78288ea8ce3017c019803700c61754103860f84d208e211fc3210c9e1a3411f88f10c1e494211fc6c50ce208fa362c68d0c9e16e42ed86ed11a519c63278fa9103e3b849288f810cba19c2346c6370c8223c211fc64f0b720edc36283210c9e22d47d4881f1dc2209c3e286410b721a347c089a90cba22dc12e823f147a157c87688b28de3193c2dc85db076e22d4461864106421bb632a92288d8b193c2dc88b1076f0c8410183b68c9f193c47746a98abe343c68446718d762412327d0e7103e3b84259865509b118a67d0860f9eea20ba2bdc89103a622222b2c0370072173429f45499dc61ada297c5db0bf9141601c8e390d3e387a261c5d1006600e426144ed9dc20eb2261c3c909c60ff224ec6bb11f512260c4886c8887229c2b588a8885725142b5895887f700f482d43e992323c2c30243ad89f618121b2c5b50b7e16e4829893e860f16e4183436185be3972183c4f70fb90b9e18a81a485c322f40e988c4858b195c2b38fea857f0b7416f889b04ee155a106c96311e6018401a806300ca22bc176820d05be1aec48484c30e9d0ade32290568547225427c888484d719ac05582770add087e1a88efa83a7192c56241a5815609dc45c4193866e015c3c4918706dd04c605f80e881d7137c4ed40e5a1da26a205cc5c123f90296277848909d1013e0278ead080e3aa2027c40f08163a9a026c0330a3e14740d2404b809e000c06080bd01ca012c95c8be1044a0fa46018beb01d62fec19b8545009a2f940528be701be02e41b991b1251d02e60758bfb09063002052c00301d62fec19b813117c63004241918310050136060804b01ca4ae41128c03017a2f841f48beb01d62fec2a280a50086152402640a58006146428d8037127614945f4404d8096030407280bd17c20fa45f592b9044a300c0758bfb0a8a05ec31185a50b5a))) (q (q (ReplayFast.packedGroup 6 0x6b48b487f507b11716324826f0c3101be03790bc8b8716ec21d8aa68b6b17148f987f08b330c7c7bf8f012209164e06293388b17195427a86b087d313ec1f4458588b6047a2c0c0c90cee19cc1208ff8876316342c583b08af7100c27a90908acb100c27a8bb88abb13d420186b50d6e1f048794557828e4c921acc39f08320d62201c4f5106e43a20d6c2010bb6097c0d681b087a3003458940bf863a02fa0e6c6690bde15747d7837d024e07341e8846f094102fe2c282030cf616e42ef825d0d26209c40f882b0e921f143e48f230dbe084412694130a5244d419a80bf080607649ca453d805600bc018802d1b0234241f88d7e8a0b0c7c37b44eb805600c41dc85bb0f46057226dd36f1221057622a939c802300440ae44b9802212e2268c0110d710f5600883d4855b0044156436780220d9a261c0111e491306008859286f700441bd428780220a1a1b1c01106c51276008891c8913004478e4477802244ba237c011207d11960088edc8893004479c4029802200a2039c01100e50d962f483648887347472083dd1c7102663428098887b179c32e84f70d623c2c6f3442b87ae13aa133c31d04cd0066020801880270e5c00943db8cfe1aaa1c1c04107050aae01782aa86cb1974384405182d60142098c03b02610d8628f859885eb17a417a42a18c8a0a8219fc5c11a8103ee2e080fa8613170496741af871206ba141c45d0ed504961418124856702ac15942b981560ae215ac0ab05690bde055865085db173c9a142e78cae2a4a170c5a70fa90b0e32385c2857f18e439242a78b7a482a151c63923c109e60188764849702ac90942498a3e1da2123d0cd0a1a402200cc0c90031002609580db0906002495040138a12004a120c13b027219da11fcf2b23fe2dea11ad3ab1eea374210dc07f017a1c1438386fb0e3a1ca489e815b09e6063a106c02b0879014605e805083a728645168c83144900263808785016200241b741a58182032469f415185a2438416a40b38bba10dc2b382c5241a180204dc6370c863eaa032c0c10d8d018e2db865909562ab2030c6590956269a02fc43b0fe213c47e087cb1271013e2de81fd241500e66cf81711a590096010802502d100de1998d42806b175410480a3047100ce017910c802f11dc304846e802b1d847f387c1105613442c38692802704dc23f800b202a200a008c01500222234170824123cd0046009804f013602ac1b28015002200e443e88bf11863fcc97b88bd02a2209a009c25d063a026c101804f01560d94009902f0d1e182c3208a630ebe1f1447788eb0bbe141200ac20f0022013c0d282e68027013c40f882b1e461b7c179833504da0b742ab40118136013c055823f00c2017c01a803700c6019478a83092042004444a88750b8e09540fe801311b215947fb863f0d1e209c3a087c5043608644ad85df02e20a8a009c04f015600d401b8f15047e004443a809b061222549f18741104e43d2008c04f0cca02ac01a80371e2a0c2413c809b0cf648ac50486bb002220f443688691092216442981fd0c6e177c1df8da30c1a211c2b288648023004c332922b01660c9c00a80632026073c00840138d76013c13c8a09016619940558035006e3c5418490210066004c00b8bef08ca0b0a059c04f015600d401b8f150612095412e888c8023004402f80b7009e02ac01a80371e2a0c2481081711a96360c1258d868137013c05581a5047e00d4019803712d2083446a824701663c54184889110e617240fe825501364f8c5f68bf10e760bfc11a40b3834a231418e804f04ee155c16e81a50156074c448825512b2177c059850523260cd20e9c04f034a00e40e94247834a013c01c902103a73fcc0e94235a03e238a106c1a5009e02ac2b281d392b202ce12e81a5128a017c031806512be160413486d1054d013e0d2804f048e157c05988d50dda10ac4af40b3809e0afc11a80b311a223248ca85b9104e1f14a098437119902ce123855f0dda074c059888d111215ac44740b3848e157c37682350166177c321820d006600e48ca829b103e3c142168f2307fe4be47dc88bc8167074c123855f0dda017c0318269046a069401b893f04aa0c64059424780be018c134804f046a0694030824711a2074c446825505da092426c424780be018c1348235034a018412e824705da257c124c2df0da2386a0e9c05f00c609a40d2867103a5091e72b9194809f0afc02788df0bbe069447185c5046a465412e88270f8a17fc21d88da8483166c17b404f8482091c18d824900be019415f83d70892083400880b70066005c01c90130702013c1ee8d07080a3412124c31b041a0afc00a801700c6019420584070496404c0e783811c1d091e1b08241034a25642e2820d046a00cc01c90c7117e091c20583291a660f7474842478022017c15f80b7048e0ca41064247806600e46af83dd1a0509060d2836112b2171411a86430cf617ac02f8065057e0f5c224820d002202dc0318247182a4144413881f142a0cfc13488bf1aae0c9c1208d60848f0d840d289590b8a08d4321867b00be019415f83d708920f6c123824908860bfc34a444380be018c1348c8e87b706944ac85c500be019415f83d70892083411a80350066431c45f832910d234bc0b88da086c3017c03282bf07ae11241068011016e00dc218836118d2) (ReplayFast.packedGroup 6 0x390c0ec8ec880671a7c2774005824e0b043ee85f9261a07ac1f8803d08f204b40ed80050faa00b440187170e22204c01980c704c2189a0edc12d261a07ac1f8803d08f213a4409921d00624c4c82287d510061c5c3888033018e1ba431381db1c0d189e3bd86d68bf30b04221c6b90c4e1f7423c844326261f5441e80eb070a14341448e4320de19c2160c56103d5078e250845b09d1015e02086e300ae1de43c482c08003078c0008d1f1c7a38ec3818d5883c7352475c8eb30e0635da000c765071e078c2fc8001026634446d48d4d0e0706bc03b87030161000616686e700021b5c37f8781016206bc6b545f9859a36ac69d829d1ada04cc3ac43739a7205c46d442c1866e46841b9429d9b5605c469d4089814e022477841d98bf20cc433882c11d2d00ce7218e5301920e6436b803303b207946ff8e0b1c360a74117924a8dd3078c2fc80070dd23ad41ca881307e24c9a3bdc0e9072a3b223b0c66901be4a3c389900300ca0f5c97e844501a210043b0466981be4a3c389900304be42aa221c4790cd21dec3ee812d01be044c3899003088642aa3bdc7dd025a03fc06f8113087621ea3b3c0df251d1d869638d5886cf0d9c16a45a3817a063a123c0c9048d07a60f4826881ff030407f408f811e168a1ecc5bb07b11c0609591c6879b19943b34283879a0a0a34dc5df268914e631c8a74841b0304106444384be390a113cda71ca1021e043822683d71c043fd81eb0e02052420984c707561f1a0f5c1eb0e02052436884130d361b3c263906f0d3a42041d583a7053a21f429c83f708861dec118876083d707ac3808149082621a43e341eb8e0205240f5411d823a05f243ec30f1ac500160a39123061e001243dcfff00c91c063808d9290eb428499384a08e031c047dd887386561b3a221c25d08852006986917c823b04742498acf098d1c063808d0c806f00dc4008e3490db0e146ea470190d2022c0ba81790d9e198c97d90130e0202da415c683061a20aa434d3fd0d9d109e2d585a5084d1a6e34d86d0905720ac0b44757900600b438987172006098412f833323761d5a432c86510d2275427a89c890d313cc27d8a0490cb28444e5850113f1204e75988131c751df66d48dab1b6e35ec24181ae844f089c79746b99d8e3b5c72846a9933a4db44c241bd845e3ccc03481bc81cf16e407346138c26284435489f68c271ae435486128ef71dec3be85f91b5a05c469e4859844e4862356d1d30bfd197e8ca90711dd1102e20586ad0cbd1fb610283148187030c0628e428e131c243f68d7c85a70b4c18948539a2605c46bd484d83ba075c6fd4583818e160a1c7c395071e3aaa424d027225906760ce8632908f0d8c15c483d8c4e05c43ea44438ef6110a416c1711a3d20ae35f80f2902b34fc0b88dae902717e4757480b92f213a2403c16b1bd1089e2ea82270b6515162a28e5290030cbc70d47fd82de34b23f6c1711a291f766ec8dc50bf2373a2a2ce0b0a8a38f2313cd1f1a9217e469f40f58c4e03d23eacd8f1b7217e46d742238446422a3e3cec51c9e17e476a47b98bc6394a108c25d04211ebe1998d968f4f36bc0b58dee8887110c4dd47a39b6a05ac6fa479b9b1e05ac6f047978c620b5a3c7cfb906291df66d981711a891dee68e81711b191dd613b82b48ee71afc36844c5829249f4262476f84ba43023b5c0f305f610a214bc59b052d19ce339868d086e26ca118d29924cd088e111823085570a3c15547698b6e18e490d89a68ecf0c9c887415186560542385c70b036d14c609985308ecb00b4018802b1a15035e8d180d68e9f031c3a747619d86143476841518cca0542301c1330c051d6603b802b0dce1bcc12b809c8d1f0ccc71146518ca21a3a3abcd23000e34823aac7551d920e3c75a475587320e2c75c474f8182032468d4603827204b46bc4601808603340394583818202f468043478c06160c300427d84f609f41b1837b068d19c61998e608427084c33840078082001a06ac0d5089d1aa627c84f114091a5635486948e8b03a43aa47378b3a16ac1fc4733818a1b5c37386fb0de64c74217809e83ab38340ea8e1a8dc31154370472f89be2d3a392c1670bc915ee22a857a8e17136421d843715d91c260b6816b1a21002620780088e0b0e2c2028008880f35642038e3c8817197c20584051ad91c0603481508def07740f08dfe8cf713cc25587b91a61184e27a89e88aeb1a0410185df2322504a1d8c3b10ae9181e2e381fd0cf60efc2f586070f921efc413900f0c124172303c6130c0e48d2378c45720ce34c2376c5bb0f8a1e3c1ef8aa10bf51b2632490fe8023010c0084199833206ea363c3f122f91b1609d90068d8302ac85b44d3850a134a35dc4a51ba213e479046b993d613fc4fc46b38ab205a2168ce650a1e3982023c045008e0b420f6c04703da01ca355d04b09cd1aa635484f509f229fa354ca8709fe2a0234aca95151213c4542468fa35a3b1a346c43b085e273a339ca0b137610c44e546718a4a18d2334cde11bde17e46fc46518a1a142c75f40178692005a327c5870c12132a31fc6551be518d652d818912f506760ce85b28133116c04c4619897a391a307c26f05e5183677490b3220917f631d86c08bcf11541dc8351176239542e787df0a121e441ef45cf86a241545d843d98bb6080412f831f25ea)) (q (ReplayFast.packedGroup 6 0x1f0441b8604834715ac3b4418599ee504a0b7c20323ed058612e85bb0d35054e101831d0421053e7ba910a82371ea49824017802e407c08d81b7001a2cec5a785f716262d3440d85670fca156a08dc0170656404c00bc0eb002e0582049c3250309005e221801701260c2c0b7826512660c8494a40fd86163e7a049c573002e110c177865d0236024c491891f0e4a2a3c5c884571506297410c83d70bd21ac441a883310621d043bf87510f762d3c32480fd0d92068c23890dd20fa0e4c19c8153029e1b4c3bb915706a908665c88b01077217a483e40938236197400b84430bb605bc0498695145e2a1c358825f106a165483e87410b2e4eea049c2230bb6095c14384571e5a20d441987410f8a1dfc17285bd0ba2176c7c7893303f616c429785ff036240dc10c855f085a024c0d083f91ef60d243648b4a85cb137c52142578bb60a1c27f84571e5a20c43dd902300dd088e0a583af050d05be00b8a830885046e3978443002e046c221801709be05944748a4304be0c949e48fbd08ca099434f84d282370594027c30d1f79005e2b9865d0236110c98a8017177a0d3452e40178886046c98a865d0bb6088c27482f1125e24c48a58a6116a63d345ca85bd171e123c2ca907d160a1cec3ce87f50b2e0efc12b804f265617fc0d881df085a0e64172809302de4a341fb84a9002d0bc6221811b0cba4c5411185db23ae207c7708f2d050f137c5a142238a9a176c2dc82230c82153a111c34d1485046e2b9865d08860bbc08d8319124a2ef45a7872514ba088c2e382f121a62e4418d82868633046c221855d09d21b3418c8e8a8abb19742ae854c8237110c9fa84e9023515762ed82230b72153e914831b0309134e1908e34830b05940c282868887153c0b0855d09be2cec5a1844309a515762ae81608ae7137c59d455d860606dc26f872f0d9e4db453d8979154a2d3c57783d91485153e26f8ab28a9b137c5a942238c82088a2a5c8071b3d14fe34385a10b4e0f2497141e1962212bc59041d783ae0784705453b80060d2439b451d963212ac58844d78c5e07bc15c44c39e060aea24ec5731c59110e59d8b5509fe2d0a214c47b071a12ea20dc4af094a27ca1f9c3f313c50ffe25783f38956275a1f5ce4d0a163912160c67305810fa6035875287c302ac38643d18caa475433a43b19f3601f4211432d84de0cb21d7c5db0b290e3e25783e886f70dec285850d1d750df6102802886f73b042878eca836706cc2a8434f9d06142c74443439d9a142c7694317817a402489e4303836e00340b085f715660edc5a942fda2be441217bc4b70a95036606c83ff137105468f381270bda0542160c68d137d0aae27a82aa855b195418f826f131e3ba2155c45507610a760a48fce850716ac24e8ef084fb0f8476d858d10621ada08bcfe7022d098622a834e84934be47f4940a84631a4c32786908447190c53d41eb83060bec0be41e3831226d20ecc31d14c506ae22a8ff12815067624787ca814320c42ae4089833a365a02bc579261a3f6c2634001800200ce8818ceb098d00060f580330d3e0004311862d0a3e147402b84e90696130a02bc1eb00661a7c00085ab1de213a2019c1eb000200cc1a183ab259246ac001803108f2015c0258cff188a30cc0508395007a04b49684057800200cc1a181eb075646ac001803124b616942d58479035604fc8e783d7193a33fc6198cd9018e02841c7813300ad00ce00083af202d000600083af082601b42bf8667028601648d981eb0066022427784e70d061a84351845b09ae058c47b84a110ea09f42a682230a7d022600083af082601b42bf8667028605248d9930d03d600cc2e680890d061a8436d80f303b217342ac816905fa0fbc99441d98cce1dac2a6854f03b102262748165011103662cf85af07f102262e6866709d2078c34383c902be058c2a6837b0b66092410291bc80670b04019406f836e00345774033800207ac01983af261a104c044806d028648741f983e50afe13a434180870bde2c9a019c001075e104c036857f0cce052409392c9046201bc130837d206611e406c8033087610c41e8870a84c307ac250845b09cd08c600083af0826049c0a492c907ae40cc06c422780fe091a0edcd7b1b8e37346de8dbf07220aaa0ecc4a10c620c0a0cec1711a4904764168d8e81b311e406c811d1b8a347c3b08de0823b04741998d250ec2379208ec3331b8d036623c86030e9e00cc113850d031e1c9c3948711200603643d78d8e81b3200c6dd85931a2500ce69f8dcf1c8619a46f7400589e640e2000c2c103d600141d592c9235611e498682eb098e113c200805902860fac1f38283006604742c1818305f603640ce86830d421b6c0008491082e26e20cec3ab2356160c175930d089e0f9c14183eb098e01641e38401259211e427482f700021a1c22d82ad0922105c0ce40d9a0e6433c29d84e9062e06d41564033800a0b0417581eb07564c3422783e707d60f5c2638143029204a402c90ed08024b248d58479083610640ca93a100661c240ec86830db6105417e842901b2214c14e928f0e2e1e143be81af02e234e20ecc3e705060fac2748687055a05943f68414806708c47298dd91b72031c3ab4005800a07ac98680330112076c09f86b9107a07640754089a2fa022427341db83d600cc22141d98a1a) (ReplayFast.packedGroup 6 0x8ec08140d380a249e4052806f0a32038c36580d305520422069c5a500de16742d682390f1d02960288125012e33f467f8cf10a1612da037c0510c5a4954052405181ea01440378171256205a435f81ef09ae498435f84d70a32146c091829d19be038465d406f80060d2431185a50b5618b428d87d3044a1e3466f853b074606dc0068b4d00de125c210876316760db458940cf99fa142c678405181ea146428f908701a649e431782b90a36033c290801b1ac64af40288ca31322264c4cb8563197501460fa8f5f00a1033e35f80cf0da20492069c0f5045a006c6b18427021a1584069410d8c4618b43e9835f032903d62d6859d24f205c4086823b01ea040a086d27902e2043407a86bf02d31b440b4410da4f204343178171056a328c25f8cba821b05c493c8169021a1dcc07a410d82e249e431782b9021a4af4959410d810a04320caccdf092e005a0b8c56102d349e409280cf0e6a4a72092c2f719fa143467241238d7e15c207ac62f0a32147c07a81c080a347bc02841038206321208fd18509c1034e069929c81eb03d415a4051800632dc6118c4d181e11a40284119a55e4b2a086c5ad175a44cc411410b83ea44fa071c29f01c504161598f070ed9040e001851917ea318c1098cba81c716b42ce8bad01c503d600183490b3a147c0f8854081e733cc2868cdc81e33b8c35a40ef88d2040a067c0cf0d7e006a070cbab036d036602e805b0af9034e619816b02e2316c6b88c04819709ac27340b586320782047c1d703a901361cf804c811b138c19c4089a79a1a92035c1b7001a2bbc5898ab3169e03845a5404d87da3f32023c001097900e633582d6806b0fd41c040258caa480c33b4023804a41bc0129247088619ac093849b058e44ac232814d009a008c38481790245008e22180250cd6049c24d912b09a211940a682c7009a00e402382d309ce1a8c188845d093205f40c1814b00d6008c086831b006a068492c80890ca206dc27f800d05fa2aca044c3e706ea14da026c443009a0214035c1270cd60534895808c809b022422181270cd601ac092817d0932126c02680431ac64c6431585d50169023601180f48113110c78382c72301011e355931080730c4c01c402588860534335812701a61a0c23280cb01de009402380391a2e0c4435086bf01e6022422d816306960d8401440898886049c33580cb01de11940698025008e345c0a6868300721a8418886bf01e6023c0e686a30112008c0b484e71372022c0468fbf261a073c085408d8cd6049c24f849b082e18c41fc9001073a130c8e64047823202140a6866b024e008c9b080f501e2117c7df9001023e073a012c443024e19ac06580ef08ca05340698479008e00e468b83110d421afc01288cf22563d8c2b7930d264e2be440a81a526520dcc10780890072180c0bc82cb059a0234114833302390236426874503b5009622181270cd6032c0778465008e345c0a680d30d0600e435083110d7e03cc04786a3011205a4273808d011603647df930d0002041424680251e86042e134810a820b0bac26c840b05be29e206cc66b0932126c06c8f430f2d011e06580850886049c33580ef029a034c2328119008e041410a4119919e2004895410581a61afc06580850886049c33580ef0c0611940a6868308f2008c9b080f501e2117c0798fbf261a4004250864b037e073c2aa81050a5e3962082d30d22fa1afc34186a100020f8c3a5872e81df0b1c082849a8197110c232814d0cd6049c069868302fa010c115806b01de033498c84010ba61afc1eb83c7039a046409286031bda1e8c28083ed050208143d39001083a16cc0cf81c5032e072424c81950bae1e6c11b86f70a7a3bdc251800101964a0426c91d10eaa0dac4a0843e8457119422181190e1108560698465088605dc0f48039236a0854268904a83d30bec188410ba076091435083331056021408e40ef8622042c2a540959fd20252069c1e9088603bc244860308ee119422184790a3a00e411580d30a5f3a2c01c854b1b96367c70084950d8e00f440181dd1d0239dc38b80e9819203a2244c489088514766f680891ae23962280c17d010600a2244c2c72246460223bc465091240ea1bbc49500710b1e30f862b0c4a18b47a442459c22393c1228d72821b19ac268912b093618ac3168376821704340858067058d0a0e77882830a7d04868a4850b02410dde335814d137100a6014846f1bbd03d624c804908ed02d61bb80b5083a081407a44d18c36187c24d448981de110a232c4650d9d048e8f681270cd6048a10ac085261a3cba07ac46f091203d401441238ab2048a0f4c1270885067e11581e9033d048e0118477024605a2077c14d062501ae0938b26804b01240128683070201ac06c808501de1afc26840d9804a0e041cf8f4101b2085429d44ff8c3a06da08cc10d0216448c08c44d3872e12ea254c39f08991196221901f02a30cac09393290656404c80f81270cc601ac0348f6b1ebe05421f1c3e310b1118e3688ec48887062400b43f78d9e3c9a1d7ce7b1d7d0d9e27b843712710d3621b86ba86734a1c08584631e1d0c66252851c85e310dc33d41218a1e39fa08bc323022e298a023c025008e05a4090836685cb09545274287864245347aa901c84af429c1328e34844715ac31a4219a6263782108c50110c6)))) (q (q (q (ReplayFast.packedGroup 6 0x8605e813902960744036806900e2390c0678073014e008400e8401227a1bfc373802d020e363a039cd1f206201ca010ce43027201fc05680a700420dfc23c81dd1b8a124c7288e4b0ca24334805800a83bb02f406f928f0e2e04bc716822f1bfd033e1c88228818700c41ac8e43007e07441339319029640c409c83591a3e030c0158e4306ae218495184391415016e19e8d8f1c760374872403183de37840188e3d007e0b740e8806d00d201c402d8d1f2062033c6ac81f11c860e2c1a981dd1b8907c603880690062113a067c0c1005604e40f880cf1c8507c61c58072819f01042238401227a1bfc37383830425016e72781f103de01a402d807123560a0c72180170a1e033a0f8c03109cd07be0f880311c7a01a48be81ee84270e24725904d1c7507be68f8e51018200ac6e2803f03a2120c0fc81791ab2103c98e86ff0e2a0e0c40181ef1c9507e601f82dd006d07c601f82dd02ee00da0eec17b006d00c60188e4e819f46a472540318062347c1eb8e3d008200fc0e8806d00e204e406080cf1c860f9c71d838904f208346f09185098e356a067c0c1005638f4020838b019e099c946403187ae38f401f83ed07e2390c0188e3a819f38f42028e50806304e4064822500820e4401881d10dae1e0413c806d00e208cc94680cf0ad900fe036806900e2386c22481f103f2382c7298213048a0774721824b1c7a00fc1eb8e4f07e238ec3dc833706aa1ddc3c08371044b100483d8406807f390c0fc824503e237fc034807100da112470581d100d245f46f0803f025a04cc11c8dc4807f0324017803f0dae1bec23582248497386c0ee8e43019207e4109824503e237fc017806900e201b42248e0b007e074412586e30e6209a49938e531bfe38ec29a820f015909a670d81f103f2084c7278e5304d20fc42f142699c3607e4109824503e237fc017806900e201b42248e0b007e077472180c903a2092c371873125ca0a2401192a304cf1434728424b825a04ec12541dd842601c40ee424b9b8a354c72542459ca60e641ca8e4324be38ea109ce1b0476084c728423b823a40c479b8e2c8427386c68f80c103e237fc017806900e201b42248e0b007e07e472981d104263efc725421382760e6c28592a28203045423f8e5081df363c1c383ab074a0e7c7258e3b1ab638f409b8337081e11ec1b787830e0e040410980ee847304fc6c7400783ca001a113c13302d6089a11bc4b91c7908b6382930f1ab20f5c98c422b9c7a08a69938e3a844b4c646ac4215819202f472180111ab107be9898d8e83bb46ac72741db863e43a208bc31b042901ce03b803b018200ac03992a280d7137c0064035863a21240ec400d801a045c559400d969e00345aa86cf00d600d45a941ad87b206b2035c6af0d160bbc1814035836e195401a8a7b12f2290c4ed80d3103a071416e81da806b0a240ee400d8cca407c19581b7001a08940238117156600d46f1864b0b96005c70b91e72026049c34f85a709323dac1fa8344806b06dc0068b4b044a011c17781ef002e199480f832b1c2e479c80981270d3a1a7c2d3806b0936126422e8034844b0cac0db800d044a2d2c2b58017029a404c5598577063a39ba112c1b7001a005c112814d15650896332832b01d6008c80982ed04ca1dba0f7c8e504ce2d4a0eec02313b5020632c8f9b0cfe18ec22987bb0f3e020426581ef04de1644402408188a61eec3cf84cd0996217404080df0e3e2a6a0d6c5db0b7a08040d6825f0fe60a9c19a85ff03ba0e6409c820c842b052c2bd42138512008a105c9b703122bd20facdd30d3e3722002c437000907be27883b083c31b3c4bc41db8046005c13b93ea83ab18f4012c2df0049073e07989f70cb228aa0e4c20906f9070631b923080a30db402841bf87361b120d9c25d14ad03962af856701c906969b6899a833f25cc4c484b113c506561bb854a82331f1408c40cb829a267a001c0030195064e00181b282e3000c1f040878006021a04cc003013105be001826a82db000c2a84169800613520a2c0031f5904a60018414824b000c15241238006092a08fc0030b65046e0018632823316e45184117829a005a086c14d13ad042e407858082130c8c4d141058a0e1102081c6570ace046c89840f58cae17642a340f38caa10ca071c4f9209103862f4816e81b317a408b40d38bd20a1a05dc16d0175012e2ef804a819f00c40c9407380761cca037c6450bcd014627e86f080970c747ae401b8c8a173a001c051009601bc25e930d1f7e11e400180730756146c28c801b1f7e1dc467a80f301c1000e001801b0ee233d41ca80310252051c0a48143185a32b461f80db03ca0fea052c18913c501be00d851b0a3201bc0708ce90a1633ca037d27919ea006e00d805181b2012402286230c5a146428d834b0c2a082c48388f911fa23fc2b18cfa803701bc00d80510c5e029435f81ef019e048c08240cf8036029435f81ef00de014431781050036029435f8051028a034c694853b09cd02963688cbd00df006c028810b24f203d4052869f00dd0296368806f9962033c0db401b80de029434f86bf0206006c07140a5a4f20292081c0f524f2337c25b8cbb24f203d466f84b7250a01ba07ac0510c4618b425e92c9074204fc25040d380a216ac316811e80df01bc06980e3a4f2014408c85ad0b3a) (ReplayFast.packedGroup 6 0x17602184c080b3010c1b1404588de010e0218045088501260ca8e8a808b0164024804500ba131c24c40a7861a0c12048c5db0d59023e0ce8510806f170401b4043a3da010c022808f108a0cac43c88710caa39b40a5817c811f0c948f6408b8bba28da043c4f3201d0216330809081070994926800880ff09544be40778d6605fa039d3351fe501c622c8b6c80db190487388250efe108c3d58f9b031201f202ac3c700a901a605583630235019e2ea8205023d016e21d83b90ae901562ea811e807f16ec21d818525f100de22a83b9210900c63af8835056100b6011899680433ebc87683e903d900661328008802717c46774011838a034a005c5db063e06b47cb4009801235640098e4300163784045828d0022392c00c8e510a16126400b400b801235640098e430016347c01090030022392c00c8dc500ca0f5c1ac8e3d090203fc2858e50802700447258019005a3712005c0111c96004c721850f0015004e00480691ab1002e03380091ab24c64009871b0f6e1c5c0088e4b00323714096803d1c9e3944036850b00aa002a010c7130027004472580191b8a04b408040118042029c0048d59002600440a381491c3600dc6c780191b8a00246ac81791bc21e6c7288e4f00620d641eb83ed1a3e019401f86f2806300246ac80d1003237140098ca11c7a120c40183850e321c4c144828f0e72400c7168dff0062492c0e181bb0332382c0eb801f0322071c2a2852d025202da010c0191b8a00246ac80130042390c00881470292363c54d8d8f1c3600246ac87110e4e016c0608d1f00d3020c1648e4e80b700646e280091ab20cbc1578e3502f23782010c0191b8a04b40048d59002603240108d8f1ca2016c0bc8e35065e386c0a4806710061c5c38887870e4e063c08e80cd045a08da02dc0191b8a00840648de10f364ba2010ce510432051c00c8dc5025a008468f80ff06ae11e41ee85571c75008600c8dc50012356400980cd0c0212e41d38e3d1c76120c05491b10ecd006611c8e5101ee006406480c11c86347c92f80211c96356c285800c8043004c0a18214803300640048d5902ea37840b581331ca205ec009818f006e142c28681411c9600447214019826603dc0048d591ca205d46f087290e561c1c3d991b70032392c6ad850b0b1e393c2148e3d264e0f5c1f883571a3d00660048d5902ea378438391b71ca2004c0a180111c86143426f40098042378400c80091b8a05dc24e40099ca200640108de100b64c4c6c780bd2076052426383870742002471e401980d211e40108de100b6393c9898d8f0266006405e80af1ca201c46e2818310060e1438987110512400c393818f0a1a07a4721820f092a203468f4071824e01a625e805b9ca2392c09d80190a16168c39587b300d20e5c02d40698032392c09d850b0b461cac3d9872920061c9c37d80211bc2393c05e8c9f1936390c24a8d1f00ee027c04e931d0b9207f42f587ef0726016e033800a803300846f080191b8a3944727813f023a1254721850d0077049c00b4019804602ac72780211bc202f40578ca1021e006470d823b010a1254721803b1c964c4c6c78e2d053239440f587050a1a05a471e8491002d00ee0108de11c9e006470d823b092a00b47214019825a008c72780211bc202f401d80192626392c0168e431c5a0aa46ff86f700b61c5c08a818900cf11e400b405b825e4b841c68e3b067a38f2016c12d0a1e0e5c00b8479022a405400540198042378416e812d00460a247278d8f023a00b454d8085092a38b438987171c861c1c3808019011e079437b8e53208a065c0de80670a66104c6ad401980760064036813104550086057814b004205f2026c03f0e41008609f814b1b1e1e6c09980dd0042086c7284021804237146c780dd0266052c3cd80bd009a44f437d87271ca2063c113850b1c86392c0779240809b363c099814b0f3600846e280bd009a063c7288227081e142c7218e3d1c960e7c86f404d9b1e04cc0a5879b273e02bc9b9814b0f3601fc6c780dd0e4e1c740ad83bf02b2080c39490030bd6100464f8c9b1ca2089c2078e431c7a393c0268d1f00ca42ac2e48f692231008602d87270e22008202dcd8f01ba04cc0a5879b00fe02f40c7803f0dfe1c84058815902b600843898707236e09249cf403f8e2a0082018c20f045e42ac68f4021825a450200ec023144d004e0fc80211b1e00fc7df8e4b027a00746f0817702f237147288e4f1ab211fc28580bd0026200c7218711092a1c9c08e818e8043007409a8de0803b016c010801d07da393a00ec0311ab20b3401f813900b600840a581d100d2390c0538017010e11e40388f2f1c9e1e6c00e83f100da4b9c03940a784ce390a043c0311ab200fc09c80210296005c90e80711c9e202c01140738f6a392c71b800a80e301fc1238e50806300fc02d802100620b740348ca11ac61754038907b083e021c81d407187ca393a036c3ed07e2390c0748e3a80b700841eb814b007e0b7468f807900b640c409c806506ae1bcc37787150e3a00dc0bd8dc51ca2037c94784f102b5016e6ac82cd1a3e00841eb8031007e0744034813901760d5c1068401086a12a47214021829600c401f81d100d201c406182cd1ab204e405e8021088e03542008d1f20624c74728802b062e1bfc37e850b0dce393c72592c900b5)) (q (ReplayFast.packedGroup 6 0x4be44d8401b8dd6203c2fe400f814a003c00e801b232a209c3e2802322fe28aa007c0a5001e008c5138025144e28ac3ed89808037008c516400f8152003c00d80231361006e0588351077202e40528207006e1efc3de87c10efe20a403782e9003628b201bc0b9040e4f14058401b861a174c978400f801e029400d8525006e1e740298af3138601be22a86c880a700dc3ce878b001e006c29280a5034e148c017826f0172083c32383b90152115488086c9012211b41ef80c5073621dc3719003259a027403d870e806f02a4052826f0c8e144c33f84550dd6003c00d80531f824d6c79583b90a46157c10187e90a86288403789f721da27542048a2b0cda00da037c479039d014e7918fc115e6270c353859727a9006e00d8597019a3f040298af327aa270a029c0cd0036165c2c480a504de02e4107800f0c8e02a47e085130cfe11541a8806f06122ec407d8e5526b61bac08687df08fa19b43c887a507be0244062805309a5033605287d7019a2ec4054401b80361154054401b814a09bc32385130cfe03dc00d86ea81ef02943eb80cd1762279c49b8fe90d4d03363a6826f15e60a544e1401b814a3c8c35389c3014a3c8c353800f0a2619fc1dc85c10fd2279c1a8806f176203ec72a801b0fbe0e6c23e879107be03142fa8409020902e6052802313ce270c4c0821f0fc21d0c8ab400f8162003c05286470a2619fc1dc80a908aa13ac1a8833f047e2dec15b87d70fbe3f043d292ff05421b2403c80f9017211ec23e833b0dd609bc13888771a6d02e6052800f0152115419f823f0c8e0ee405c80c508762dec3eb8fc125fe1f7c3d283510d9210c406692cd270a1bba066c0a908aa02945bd87df0f4a0adc00780cd0fae19fc15080f70c8e144c161866f0dd503de0d4861105160a8a066c455067e0adc32383b90172031421d839716f61f5c7e092ff0fbe1e9404883510d9201e43f0874309761ec480183410139003e054800f0163008c4e1400f814a2dec3ef87a5054203e419f87d71f824bfc03c835108aa1b24791823f056e0ee432380b90a120e5c2e085130cfe21dc007872325f20562007c0c500561e1c37a8441013a102420287e9067607fc00740a58046266a048c45506a20a8409b846c80bb0174006818913c101b601189e080bb0174186874700ba174c1868679004a139a02ec06d012201741eb81ca8123008c066806d80da02a40368023033d01b603680c3016218d45af80a516b6195412f85bd001a13d421d809081630c2c1fb406d80da0032054c02313cd01b602e80c300da292402f814d147d01b612f85df03fa01742db85130cfe0ee48c88a3280cf13e432c806c8033097c00c4057931a0b7c500402587ae03a419083d70042009408d805710ca1b3c751405783c2174c3418056804b078401183d7004207842e98683004a015e271867907923f1c1e980a902be02c403385f316f208bc0da83fd25d60b82012c3d7004203a40f08a830636219441088310f761d6c07b802500ae115481584cb130e165c30740f7934a267c81589a081d3008408d80e9061a0c3c07b40e993aa279c515806b0d9e3c7c4868a048043008408d81e1150603da06ac01708360fca010ca83004203a202bc0d5131100964c68809134900862ed86cf12f2008c035832100ae008408e883310621e843ad81230c76163c1628025132500862e9868307de25e402b825d001208848818ceb1e4e131c010841b1d0d048e01692f9135904769288fb1143d03de4d881a5145503a60f08a8301d20b7401189851c522672074c0f70bb61b3c4bc80d1004627044c2863b0b1e03a208dc6cf12f2008a07bcb071386046c57e8023061e05bc13b877501a22bdc83080f71612191421187a510320184587411b8992270c08ac4e705b2008a086c6450a5611b2083d40b1532022a080c0af27f9014e02987b081ff011407740818f320202077c66b02e103a6190802480e7198c7f9932d00e64c9c1ad84a11142503a06cc5e5174a13c45c3405d814a017401180d881bb1b3c87b40d993ce033600689e30cca004e4c4936d134209748f289730b7a1f6c4ee80cd01164cac98289c50abe004c4ef40cd8ff21e84775810c80bb029406880cd13ce03644b9825f0ba2099402e86c113420c741958e3080bb199406c897304be0994004800d13c6138c06180dd064e017497d89d705e2271206ec69f12e6097c4d0831d0656387206cc0ab13c61a0c16c830f09c6030c9d289a101b2277486188dd1fe606e48ef823d075202c47b686610245036610185df0cfe144c2db856b0a521fdc3f583bf203e2712069c5a90d7a3d1a052c0d10ba21abc2ed800d0d9e029402b8979247a2a94061858b106a20c441c87410f8a1d6c36f818912e6213c00589a080af029435786cf00ae034c46780c281a7195435786cf001a176c2c588330ea21e840698023131237cc2af856b13ba192c7bd90f7034238244d04057814a195435786cf001a083c2de825f0012015c7e8834309c6030c27a8091085a0b4416f80d8814b029400640d98046262206ac8091341034e011897281a3078c00640cf8046184a066c18900190326137831f04a60a42061c00d0312276205ec09b105d02ee13780d8816f06e40b64069897a0dea021c04300d102c602181c88053010c01440ad8086211a054c04307a9) (ReplayFast.packedGroup 6 0x266c03c858513261784014802d0caa0f3c7da8505130501f6035802d005218dc02a899b0caa01e403e8585132618a441786970ace209c284811880fb01ac01480551336262c11a89888053266401680790d0e01ac03e84e31312261403f845b1de616144c983791322192c0b1815f0cd60d84093802880ff00b402a899b00fa2624035898b09f212f42578df101c501f603c8055133601ac784898b09f200b42558e2680f301fc035802d00aa266c041898b0956261c1d688330f56195427d80791332262425e808d1f3601f43678db0810701e436d899880f3265400089850792261c035807913120c1c7da898a80f3015434586cd00eb0c4c0194055931200b44ca807523361abc4c5806b094a01e4368805523d2264a03ac06b132a407c4c38075131a00b478f898880eb407c9d3898300ea266436d807f930a00044ca40759082210c05f899480ab18ec2ec82c52382205c4b587490fce1f1407a85c306d2261402a898701da3c7c03a898a80ab1a142f8814500aa0f1c4c181fb063a09741278425068d01e62af899b005a159c4c98aeb0ad626444c4863b0da203ac839858f06924c9c80f89871ea606ac03ac6db1319016605586a50b361b0c02c407384ca0124004405985b20994041800912663b4c27c84f5008605bc0d9404b937e25bc03789c28093097403f404384ba0b9201fc67f055500ee32a8323029e453201cc0590086064c022403380d600cc743850b1d1900ce0198e8100d614347464033875600e40198de90076372c74591ab1a5a458402540339bd200fc6cf80331d1500e601f8049097a11e401c807500e634b203ac3d70076372c01f8d9f01b604ac08987170f0a1c4c80180c1059e027c6ae80751d160f9c73b8467080210640d78e78807300e40b94073892a3a2a01cc4bd08f23c9c1d5803f1b3e00ec6e584c71f7e05241c2902d05120aec0cd803880971d9c3899003025a01e4032917107ae1324273403f9d1a01ac286850b1d02025c743403b824e3a3401d850d0a163a0474381430aa500ce8d587fc8027076c17a83ba800300041eb84ef000202a41eb844508c5000602580a907ae0004023803f088a01ac01980632846275c73e866300d6000c009403380e601ac2dd803313ba0b9c8f48a12806701ac1da85dd0c96172c376875f0fa20d9c04e858f1c261fe47fe868f0066048204ec9d70132485c13681d9134101ce1eb807309ce079c4ee407380d63c7c27381e713f500fe023804b076a177405485bb07ae1114035809d142e1bb43df87d1016228049d389e3135a379c4f9825d007e15d4647802d00e60992058c4f3010e1fc4288845113e6128c3318f16813b01ac4f185bb15fe1e443ff9412808f000402585dd015216ec0238a2b00d602744f180b1142e2bfc3c587911dc21ffc35b8331011502c603589e3069a27cc1da85dd07ae079c37684e70fa2136a02fc06f12fd011e00083f700d6012c02389dd071e286a023d4231472279c27687f480030004023869f009602a41eb844500d6466c515867d19c6017a000c0470d3e012c05483d7088a01ac6738ce3016202e400083af0b1e279c02fc09109f6017c41a40b980d60ffc25e83ae81631a7c8cd404787ae1114023837b00d5029632a863d05be09bc42f85990a620a4a02fc3b50bba16ec3c987c50f921044121808a8097274402589d5014a012c05889d313aa195404881e11066261c3d082df0bfa2712025c04b274e05344e489c700be03aa025c99f015216eca0987f5204a012c0e2936d130e0c741eb827706563ecc4e384bd088a272c2558e948163177c4e880b90ad602c44e640b9815227442dd85fb0fee1b6477640b18152274431b829b12e216ec2af90c3130e37f48ca40a987ae19ca052c06f12e102461909251015202444e880a51dbd02a6259865d064249444f940a589f601aa04ec1b709f62742048c321039a0472040c14d135901be10786af00dd003e50d800f1409016e88588250f42016c50d8061144d016e255865908f2016c88588250f423ba44cd80ab0c6e11cc2af877f0d16430c18a80811386173427289e6810316d40498a0480b71a2c36584bd1d0d00664f9805313ee268c4f589f10032016c4ba405380a627c203dc9f113d601ec00589f680f727c44f584370bd6016c4ba8f7d0ff227cc3d0808113de0b144eb405b8d5e27cc048809d131602ac187805b041611d44eb89e91e3e01ea02dc09d13164e944d182030d0209742ef85bb146647a43fa89ef204a1454081815305fe016c1b480af138e0b8c4f4409d8d5e02449b691e5134502464fa89f727461b643fb939723d227ba040c9750bda02047dc89a2810327cc00cc203063a1a0410782650032479c2de825d0bbe17c42f686bd138e27bc6458e330ace040c206868880f7407c4e3405393d6002e357800b13460c94029873f12ea01be367801880a7002c4d1832500a620c436c86af13ea1b348ca825d0642095c4c5400b90a2215400580bf13e9002e02988390dbe20c43ad88350f8a1d042ed86af10aa09740058a3312ea009410540538d5e01bc4108f811f62184c27d865313de024c4e389a30bde080c03d89f500a61f644ba8161004101ee03788210d5e184c04989a310a2215405f406f80de03cc7d0406f8d5e184c049810880a720d407984b2806f2044040880e803b))) (q (q (ReplayFast.packedGroup 6 0x114c04782770cca02dc4fd400b801e004c055806b0006174c000800b018627fc0318367012e27ea005c4f70cb20bc479d900f00a227843de8a1d0bda0212002c0011402002c4e8800300d6278c06a800509b1002e005901f1455002e00189f300d6000450084f10d5e3b7c418875b00160784091400b8d5e0374310800a8007000c0138025005a003c011806b000228ac500801f1359009680f8027000600b4007802504da008c4d684d913a2177412e81010069009e13f80258006008c0018013001e009426c88831c523bfc4d6402580060004011802d001e2804001802d001e008c0128a2a8017000418690ad00ba045c00540258006008c016800f010201ac00fc4f50175006ea0589e28017081c05340038ba61a0c00d8003023e082410280fe800725e418782d90d06000c07781270cd6002c02280a3052e1b3c2f886bd1655006e33582d90002007c341830f003601140b8401f8796139a00dc027003e00e2005c27b032500060258047003601ac000800b00d6000402386af004a1b6c2228673006e13ec2814047808e012e0c4806a808f006c03580010d5e009402384fb13e21b6c222808d0a05011e01289ce806f00043578025008e26ca00dc01b00021abc367806b09f211e401284bd016a3b3a00dc0010d5e1b3c03584f908f2006c4bc8023097a0354767401b800201ac01b843d003600940c480a8806f006c00086af00d60624025401b80021abc36785d109c60f24552808902ca027a003c18b031a185c3058487090a19dc0038333005e00ac10b883a800f182c13a84730cee04440038716800301ac0c4801b004a00dc4e18001144d00de39681890036289c2e884e30cf20f5c07483110d9e016200dc037274e009422282eb232e138c0f983eb0092097418789ab09b2006c03c4037a74e009401b80a900a6003c2c7802d015601944e78277137e026400c84bd08550196000825d136602cc8f385ed1379014e04e84d8806f138c36d80688053080434085dd086e097c7be85bd0fee1d6c39e941f0fe60bcc0d883b5077a0f0413a827327a20192012c06b03120094016802912f201ca014d01f0d9d009601282890046278401b8029064226ac13784610b8a196c4f8858523a100de80f8a26804b407c1448023001e00a451585df04ba01ac0378091106a20c43e2875b14664be40124029879e485c0b2830d09ba1a7c039401d812a133a007c00f003a407c9d3803700360a24011806b00a627244e780cb138e12f42558083005247944b88fd104be149a014c00f00d6007432c8eeb0956203c3cc80291f95014e200800f00d600749d3828900460534029808309e627a2029c01d029a09fc007866500d64e9c19482890046014c16a810f00f63bac4078799218a0172029c01d029a003c8f2840100d64e9c144802324fa44cc2628fd1089a014c4f889e91e3e0172029c00f00d600749d383290512008c77584ab10221eec029843713fe502c02e40539d2a0cc471f401d80360a24011806b1356014c00c8eeb10321b7400e8367133d014e00d8289004626ac035800f0f2a008c20080af0db6269478f89a0806f466c007401b803601aa00ed01f001d006e00d800f203e0bbc1448023003a054400c401d8c7a1964775845310220c74196401ba6da0a24036400f8512008c0078655003600740a682df117620cc3d08df30bfa157c01b90ed10ca02ec4d040378512008c035800f0caa006c00e88bb10661e8477484b51be60b7c2fe8751106a1f9c418814d006e1784742856913420634052403785be195431e89fd10ce26a428b826f01920cb4149818d03be01c200ec2890046003c029806b001e195405c400f80360a24011806b140a0b7c4f3800f0b1e172c3258ffd0eba00740e789f7006e17f200ec2890046053400e403789e200da00dc09300d60a24011801b0caa02c400c80b9830e3baa058c01b0caa0b7c144802301621b944d040b1a6de0ab200dc06b05be0a2401189b113ce163c00d8f630db644ac22d92a7261a02c40e6915d1442052c32b831d0c1902c64e189d515f210bc15e8e6080370a2401189e70b1e26c4137868105be18f40e78019097a114c487801a815f027400086a88153278400080d0813f0c44019409d8002270200ac6910d2618243058589002a0be2021c6cf006500260218008807f163c31d865509ea00fc22a86e104da123c16e82b50f3a4e2a023c047139d025e56687ce811f15ac31c8feb0a72068c408826d03421e7c9c582b8811b0b04035408389ee13c44e4404d8caa13d422a844b0b1e1b8431d848f011e0cbc026407f863e25b203ec315006500964ce802512d901362b2810a805b008c0094029821e0f32010c65508061eb427a845706ca41f425583c5009a121a009c029131a004c4c38055133600b41088988802700a44c68055133601ac27a80131316197401089890bd20c8434c907d08060f143d68f9b009b037c02681588027049c0e68993002605344c1401380aa266c014898d00d613d47eb88350e9217841918013029605f4057912d04ba2652010c07d132a01544cd809110621b64037896b004202f44cc407d932a00a44c6805513360ee42dd80e0805301f4035802d005218dc02a899b0caa01e42008841108601fc4c584ab09f21f3428882510c6e20cc41887a10db23bb42c0407f80aa) (ReplayFast.packedGroup 6 0x59c00f80350d22207c770802102ca37da010cedf15c9007e0c08019802e01ac320801d08aa007c22a801700d61904348881f1f8249b486e91f50b0e006c80f814d0031007e348881f1f82437404384f5155e407c572401d973201aa00dc14d01b1006600b8b1f16ea41045b740178052062400e40158cca0ca401b4011808a0282005c03500363b4a002cf5b0029000e003800280030004017400380d6002c01780130caa00d40028003096620cc3d0801121860002008c55f1fd6007a005c06b0042001c31b8017008600d400882890032006c005803b221633e423c80ef13ce2094228858f0efe049c43684708033010c008816f0017006400b804300220a2431b800b00720edc02680670b7e203c4ee933f08e5008600b886f10d602fc26c400b8062002a00bc06b002e001c4d84017935a008432a89a10b1e26ac2dc8235002e070400c80e5133d005e32a803d1341002e0078032801327cc0db80170046002c5c5804909ea2dc49ec8008801700ac00b8041203e4e9c5288b2116e2002c30340179582011c40f804d1716407c00b8b20809b080c1918b2c802f005c0038b8b09f601265c580491582011c40f8ee103b50126011802b009220c436c902f0fc62df43268a5080933b7c5c540478056439c5a040458f761b6411840418652429c0114009801e002201fc655104a20cc84c92f6807b190427d86288073004c02d8a2a800300040e940378002098a01ac0010d9900c60008314805f0004514402b80022e22014c0011779009e0008a02804b00044fa4021800226ba00fc00113c900760008a24803700042744013800228b2008c0010625003e00086d0800f00046f14005800201f2001c0750003012c001800712fa00140038003000201ac4bb802712fd00160038005000625d4035801b0022001c001868309ea0074177883f107625fc03f800f0caa43ec009883301de1e844b984511fd629dc111804c803b006c0088007000625fc4b6800f00260c2c01f89728037001c001800112ed004600380031301001e003800100ba268400889e700d62784427884b203e00744e2401180d6001c00280010d06275c061805d09ea2684100831f050a00c43a4801104ee03bc22889e30caa132c2c6801a8023001c000805d134201ac008898880370954126881d038a0b749f540118002007c0614007800a01ac0088021001e004c00d80070032271c185803f203e27da003c0070d060084007801301de117c093814d000221cc03b401b8042003c31d858f00d6004400284f3077e502c13087c1106e0eb400d89f7070a049c0fa8dd6803701ac78f800513e201ac78f84f3001e004c001801b009209944d5831d065638ca010c01100d6000c26c85bd00be097c51581072759007618e80288023001400089e91402003c31d80130022198c13b91e70656049c85c85ed05b60b744fe830113fd006e001830b00e6034c7db401180022804502800f002609dc00289e90caa22ec41987a10bfa0b7400893ea801309940044007800601ca002c01b0042007400380048037008400e806b0006000426c8a0112fe16f412f901f13a2022c3fb87bb0035008603584790002184c80f8082803b01ac255801d08f212f400180491c8d00760018264800f0c84515400588f212f40008007003a280403584ab08f2184c0028e9a803b0004003800312ee0014035847913fe12f412f801d140212ac0128e2e803b11e40038001097a01ac0028e9d09562802003c479097a001c00e8479000a008426c806b09562bea010c4bd01aa01ac001802b12fe097c0108e2e805701ac00180251c5e097c013c9731e3e246a012c06b0006008680f80d706f61a7c735401d8d9e001e002806b09e23a8a002c0050cba01ac27c86b5106a1d04003845708061eb401287c10006132c2cb858700420072012c041007a122a010c02f0056087441d401d80d6001400e800706ca055c27c84030f82115c26583c50786165c0c5865d0d6a20c43ad87ad08f20bcc13986d50e26044406a8fca803b0074003806b000a13e420187c108ae132c1e283c30b2216341b2865d0d6a20cc3d687a5004a00844d640258296115c0358001222a017400984a51f3619241ed8ad701be05741388d36803b2c9400240078002000c002806b09f2197435a8835140212ac41987a10f561d0419289a5000e1182002c001000a0cac502400580d611e4278832b145612ac001898104aa099430c4003804a00140138003274a004c007901f00a5000e01380350296009403580050006000400c8039140227044d684f1077200dc00e8012807300040128005001e096402a4027804a000401a814b000a009c0128003000227cc5008a2b06ca0c6c18f873f135900de002800104b100d6012806b000a000c000804f003200d41878013001e28044e089ad0fe21f0c7f392f8806b01ac00280030002139c25e834e804f003c12c8012804b00140008114800b012c002400b89ee13cc5b8400580060014007801301aa01ac0f080fd003219640058025004e00d44f089dd00c20afc0d188170f8a096a01ac0030032115c33f8659001e004c187806b110e023c51d402783c20b6418780ab0ba61a0c7f990c3037208f446e835d03ee3bdc10491030cc2049405640258006006432c800f00260c3c03580010d06269406189ff0d02)) (q (ReplayFast.packedGroup 3 0x33a005ceeb09f21e8401f400789ea0042002c0070016003400580170032407c58b84f30c0e291c00d8ab7000a278200dc00b00822782003c007001600345b3801b029a2ada00dc01909ea005c022883103b500161df84f302aa00146434019800e0074005816f00d9001e0058019000e2d9a00cc00b167e136400b814f1b39002e003800b003201ac0c48a2680331be400b400b8032060400540198016005c035864100322b1c80f8691155e2a2c40f401980164e6400c400b802e1904348881f1dc2007c010806b0036002a010c06b158e2b9427a8020803f005c3208691103e3b840b380930041006600b86410032) (q (ReplayFast.packedGroup 2 0x20c43d087bb248a009c500885710b6015c190800b013618fc1208ee901e212b49ef4007801200944fb89e90642001c31e82df0bd209f42a481d507a2031c0df4011800a175c0e7801100261ac441886d9232a00bc190825d05be03c2009ca2b0026197c25389e68023002401280e713ed003698a93f5029a) (ReplayFast.packedGroup 1 0x12c001800f00e6005498a8023029a073c1038f8f02964fd4016800d0022001c00285df00261ac4004883107661b647bc9195000100262f486b11066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29839 : (runProg 6 (evenMask 217) (s29839,get4 s29839 0) p29839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),(R (R Z4880 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z6018 u111 111),Z1977,Z1977⟩,⟨(R Z2884 u64 64),(R (R Z7530 u30 30) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),Z4154,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5383 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,Z6450,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7758 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z462,(R Z4606 u120 120),Z462,Z462⟩,⟨Z1496,(R (R Z5689 u112 112) u120 120),Z1496,Z1496⟩,⟨Z2415,Z6719,Z2415,Z2415⟩,Z3386⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R Z4767 u78 78),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7091 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,(R Z4897 u78 78),Z1104,Z1104⟩,⟨(R Z2024 u111 111),Z6126,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7645 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z254,(R Z4285 u112 112),Z254,Z254⟩,⟨Z1327,(R (R Z5412 u120 120) u124 124),Z1327,Z1327⟩,⟨(R Z2241 u111 111),(R Z6492 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3203,(R (R Z7793 u46 46) u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4658 u112 112) u120 120),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5722 u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,Z3445⟩,⟨⟨Z864,(R (R Z4816 u78 78) u106 106),Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z5832 u120 120) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7139,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3985 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u23 Z1131 23),(R Z5149 u106 106),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2055,(R Z6222 u111 111),Z2055,Z2055⟩,⟨(R u57 Z2952 57),(R Z7674 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4408 u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1373 91),(R Z5556 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6577,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3260 u111 111),(R (R Z7837 u46 46) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4679 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1694 65),(R (R Z5758 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6874 u46 46),Z2613,Z2613⟩,Z3531⟩,⟨⟨Z915,(R (R Z4846 u78 78) u124 124),Z915,Z915⟩,⟨(R u53 Z1887 53),(R (R Z5850 u112 112) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2759 53),(R Z7228 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4023 u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1200 32),(R Z5176 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),(R Z7722 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4542 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1409,(R (R Z5581 u120 120) u124 124),Z1409,Z1409⟩,⟨(R Z2347 u111 111),Z6666,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3341⟩,⟨⟨(R u79 Z639 79),(R Z4725 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1761,(R (R Z5780 u106 106) u124 124),Z1761,Z1761⟩,⟨Z2667,Z7003,Z2667,Z2667⟩,Z3595⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5954,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7342 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1985,Z6050,Z1985,Z1985⟩,⟨(R u57 Z2917 57),(R Z7568 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4166,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z5396,Z1288,Z1288⟩,⟨Z2213,(R Z6456 u30 30),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7763 u30 30) u46 46) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4618,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1531,Z5697,Z1531,Z1531⟩,⟨Z2459,Z6734,Z2459,Z2459⟩,Z3415⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4789 u78 78) u106 106),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u4 Z1822 4),(R Z5814 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z7110,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R (R Z4901 u78 78) u124 124),Z1113,Z1113⟩,⟨(R Z2028 u111 111),Z6146,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2939 121),(R (R Z7649 u30 30) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z277,(R Z4298 u120 120),Z277,Z277⟩,⟨Z1331,(R Z5528 u120 120),Z1331,Z1331⟩,⟨Z2246,Z6510,Z2246,Z2246⟩,⟨Z3207,(R Z7800 u111 111),Z3207,Z3207⟩⟩,⟨⟨Z546,(R (R Z4662 u112 112) u124 124),Z546,Z546⟩,⟨(R u79 Z1595 79),(R (R Z5735 u112 112) u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2582,(R Z6843 u30 30),Z2582,Z2582⟩,Z3470⟩,⟨⟨Z882,(R Z4821 u78 78),Z882,Z882⟩,⟨(R u68 Z1860 68),(R Z5836 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z7151 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4006 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1143 23),(R (R Z5154 u106 106) u124 124),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z2079 u120 120),Z6246,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2956 57),Z7680,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4470,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1377 91),(R Z5563 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2295,(R Z6614 u46 46),Z2295,Z2295⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7842 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4690,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,(R Z5766 u106 106),Z1712,Z1712⟩,⟨Z2635,(R Z6883 u64 64),Z2635,Z2635⟩,Z3540⟩,⟨⟨(R u91 Z945 91),(R Z4851 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1905 117),Z5856,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),(R (R Z7254 u30 30) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4034 u78 78) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5184 u124 124),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2151,Z6377,Z2151,Z2151⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7731 u64 64) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4564 u106 106) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1422 91),Z5586,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6674 u46 46),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3355⟩,⟨⟨(R Z650 u78 78),Z4730,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1765,(R (R Z5786 u106 106) u124 124),Z1765,Z1765⟩,⟨Z2675,(R Z7013 u111 111),Z2675,Z2675⟩,Z3615⟩,⟨⟨(R u68 Z1002 68),(R Z4868 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R Z7361 u30 30) u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R Z4888 u78 78) u112 112),Z1082,Z1082⟩,⟨Z2001,Z6070,Z2001,Z2001⟩,⟨(R u57 Z2922 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z225,Z4182,Z225,Z225⟩,⟨(R Z1310 u30 30),(R (R Z5400 u112 112) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7773 u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4624 u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5708 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6747 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3422⟩,⟨⟨Z811,(R Z4793 u78 78),Z811,Z811⟩,⟨(R u4 Z1831 4),(R (R Z5819 u112 112) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z7118 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1120,Z5104,Z1120,Z1120⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R Z7656 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4374,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1335,(R Z5539 u124 124),Z1335,Z1335⟩,⟨Z2256,(R Z6530 u64 64),Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R (R Z7814 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4667 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5747 u120 120) u124 124),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2601,(R Z6852 u46 46),Z2601,Z2601⟩,Z3489⟩,⟨⟨Z894,(R Z4825 u78 78),Z894,Z894⟩,⟨Z1865,(R Z5841 u112 112),Z1865,Z1865⟩,⟨(R u117 Z2751 117),(R Z7166 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4013 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1155 23),(R Z5162 u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7686 u64 64) u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4498 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1388 91),(R (R Z5568 u112 112) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u46 46),Z6634,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z7849 u46 46) u111 111),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z607,Z4701,Z607,Z607⟩,⟨Z1729,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1729,Z1729⟩,⟨Z2647,Z6953,Z2647,Z2647⟩,Z3566⟩,⟨⟨Z970,(R (R Z4856 u78 78) u124 124),Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z5864 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z7283 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4040 u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1244 57),(R Z5333 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2159 u46 46),Z6394,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3072,(R (R Z7740 u30 30) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4578 u106 106) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z5670 u106 106),Z1464,Z1464⟩,⟨Z2402,(R Z6686 u64 64),Z2402,Z2402⟩,Z3373⟩,⟨⟨(R u16 Z663 16),(R Z4757 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1788,(R Z5793 u124 124),Z1788,Z1788⟩,⟨Z2681,(R Z7027 u46 46),Z2681,Z2681⟩,Z3619⟩,⟨⟨(R u68 Z1010 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z5983,Z1968,Z1968⟩,⟨(R u117 Z2846 117),(R Z7388 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),(R Z4892 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2010,Z6082,Z2010,Z2010⟩,⟨(R u57 Z2929 57),Z7641,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z243,Z4270,Z243,Z243⟩,⟨Z1315,(R Z5404 u120 120),Z1315,Z1315⟩,⟨(R Z2237 u111 111),Z6486,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3196,(R Z7787 u46 46),Z3196,Z3196⟩⟩,⟨⟨Z523,(R Z4650 u112 112),Z523,Z523⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5714 u106 106) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6820,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3428⟩,⟨⟨(R u65 Z843 65),(R Z4797 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),Z5823,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z7128 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z5131 u112 112),Z1125,Z1125⟩,⟨Z2042,Z6206,Z2042,Z2042⟩,⟨(R u57 Z2948 57),(R Z7663 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4393 u112 112),Z334,Z334⟩,⟨Z1339,(R Z5549 u106 106),Z1339,Z1339⟩,⟨Z2266,(R (R Z6554 u30 30) u46 46),Z2266,Z2266⟩,⟨Z3237,(R Z7832 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4672 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u1 Z1666 1),(R Z5751 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z6862 u64 64),Z2608,Z2608⟩,Z3505⟩,⟨⟨Z908,(R Z4841 u78 78),Z908,Z908⟩,⟨(R u53 Z1879 53),(R Z5846 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7172 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4018 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5169 u124 124),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R u57 Z2102 57),Z6286,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3002 57),(R (R Z7696 u30 30) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,Z4510,Z387,Z387⟩,⟨(R u91 Z1392 91),(R Z5573 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2342 u111 111),(R Z6650 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3331⟩,⟨⟨(R Z620 u15 15),(R Z4714 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1738,(R (R Z5775 u106 106) u120 120),Z1738,Z1738⟩,⟨Z2661,(R Z6981 u64 64),Z2661,Z2661⟩,Z3589⟩,⟨⟨(R u4 Z980 4),(R (R Z4860 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,(R (R Z5869 u120 120) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2807 53),(R Z7292 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4048 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R Z5369 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R Z3078 u64 64),(R (R Z7753 u30 30) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z450,(R Z4596 u112 112),Z450,Z450⟩,⟨(R Z1472 u30 30),(R Z5680 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2407,(R (R Z6700 u46 46) u64 64),Z2407,Z2407⟩,Z3380⟩,⟨⟨(R u79 Z745 79),(R (R Z4761 u78 78) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1803,(R Z5800 u112 112),Z1803,Z1803⟩,⟨(R (R Z2714 u120 120) u124 124),Z7042,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3633⟩,⟨⟨(R u68 Z1016 68),(R (R Z4876 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,Z5998,Z1973,Z1973⟩,⟨Z2878,(R Z7397 u64 64),Z2878,Z2878⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4881 u78 78),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1981,Z6022,Z1981,Z1981⟩,⟨(R Z2885 u64 64),Z7533,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4161 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5387 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z6453 u30 30),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7759 u30 30) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z464,(R Z4608 u120 120),Z464,Z464⟩,⟨Z1497,(R (R Z5690 u112 112) u124 124),Z1497,Z1497⟩,⟨Z2418,Z6722,Z2418,Z2418⟩,Z3390⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R Z4785 u78 78),(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨Z1815,(R (R Z5811 u120 120) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7095,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1107,Z1107⟩,⟨(R Z2025 u111 111),(R Z6130 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2936 121),(R Z7646 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z264,(R Z4286 u112 112),Z264,Z264⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨Z2242,(R Z6494 u30 30),Z2242,Z2242⟩,⟨Z3204,(R (R Z7795 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4659 u112 112) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u23 Z1568 23),(R Z5729 u124 124),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2573,Z6837,Z2573,Z2573⟩,Z3446⟩,⟨⟨Z869,(R Z4817 u78 78),Z869,Z869⟩,⟨(R u68 Z1854 68),(R Z5833 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z7141 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z1132 23),(R (R Z5150 u106 106) u112 112),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2056,Z6226,Z2056,Z2056⟩,⟨(R u57 Z2953 57),(R Z7677 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4410 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1374 91),Z5557,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6602,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3261 u111 111),(R Z7838 u46 46),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4682 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),(R (R Z5761 u106 106) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2618,(R Z6877 u64 64),Z2618,Z2618⟩,Z3534⟩,⟨⟨Z916,(R Z4848 u78 78),Z916,Z916⟩,⟨(R u53 Z1888 53),(R (R Z5851 u112 112) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),(R Z7234 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4024 u78 78) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5177 u112 112),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6362 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),(R Z7723 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4546,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),(R Z5582 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2382,(R Z6669 u64 64),Z2382,Z2382⟩,Z3351⟩,⟨⟨(R u79 Z640 79),(R Z4726 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5783 u106 106) u120 120) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,(R Z7008 u64 64),Z2668,Z2668⟩,Z3596⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R Z7349 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z6054,Z1986,Z1986⟩,⟨(R u57 Z2918 57),(R Z7577 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4170,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1291,(R Z5397 u112 112),Z1291,Z1291⟩,⟨Z2215,Z6457,Z2215,Z2215⟩,⟨Z3158,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4621 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1533,(R Z5703 u120 120),Z1533,Z1533⟩,⟨(R u16 Z2461 16),Z6740,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3417⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4790 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u4 Z1825 4),(R Z5815 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z7112,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R (R Z4902 u78 78) u124 124),Z1114,Z1114⟩,⟨(R Z2029 u111 111),Z6150,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7650 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4302 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1332,Z5530,Z1332,Z1332⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨Z3208,(R Z7802 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4663 u112 112) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5736 u112 112),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2585,(R (R Z6844 u30 30) u46 46),Z2585,Z2585⟩,Z3471⟩,⟨⟨Z885,(R (R Z4822 u78 78) u120 120),Z885,Z885⟩,⟨(R u68 Z1862 68),(R Z5838 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z7157 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4009 u78 78) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1146 23),(R Z5155 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6250,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2977 121),(R Z7681 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4485 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1378 91),Z5564,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2316 u46 46),(R Z6618 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7843 u46 46) u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨Z1720,(R (R Z5768 u106 106) u112 112),Z1720,Z1720⟩,⟨Z2639,Z6889,Z2639,Z2639⟩,Z3542⟩,⟨⟨(R u91 Z952 91),(R (R Z4852 u78 78) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1907 117),(R Z5859 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4037 u78 78) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5187 u120 120) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2152,Z6378,Z2152,Z2152⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7736 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4566 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1423 91),(R Z5656 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6678 u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3357⟩,⟨⟨(R u16 Z653 16),(R Z4752 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1776,(R Z5788 u106 106),Z1776,Z1776⟩,⟨Z2677,(R Z7015 u64 64),Z2677,Z2677⟩,Z3616⟩,⟨⟨(R u68 Z1004 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1964,Z5978,Z1964,Z1964⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7369 u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z4889 u78 78),Z1088,Z1088⟩,⟨Z2004,Z6074,Z2004,Z2004⟩,⟨(R u57 Z2926 57),(R Z7633 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z228,Z4184,Z228,Z228⟩,⟨(R Z1311 u30 30),(R Z5401 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2224,(R Z6477 u46 46),Z2224,Z2224⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7775 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4626,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5710 u106 106) u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u1 Z814 1),(R Z4794 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R (R Z5820 u112 112) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z7123,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,(R Z5108 u112 112),Z1121,Z1121⟩,⟨Z2034,(R Z6166 u64 64),Z2034,Z2034⟩,⟨(R u121 Z2945 121),(R Z7657 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z316 79),Z4378,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1336,(R (R Z5544 u106 106) u112 112),Z1336,Z1336⟩,⟨Z2258,(R Z6538 u30 30),Z2258,Z2258⟩,⟨(R Z3233 u64 64),(R Z7817 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4669 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5748 u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2602,(R Z6853 u111 111),Z2602,Z2602⟩,Z3493⟩,⟨⟨Z895,(R Z4838 u78 78),Z895,Z895⟩,⟨Z1871,(R Z5842 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R Z7168 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4014 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1182,Z5163,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6270,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,(R Z7687 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),(R Z4502 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1389 91),(R (R Z5569 u112 112) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,(R Z6638 u46 46),Z2321,Z2321⟩,⟨Z3317,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z608,Z4703,Z608,Z608⟩,⟨Z1734,(R (R Z5772 u106 106) u112 112),Z1734,Z1734⟩,⟨Z2649,(R Z6970 u64 64),Z2649,Z2649⟩,Z3568⟩,⟨⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R Z5865 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R (R Z7287 u46 46) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4042 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1253 57),Z5352,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2160,Z6406,Z2160,Z2160⟩,⟨(R Z3073 u64 64),(R Z7743 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4586 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5671 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,(R (R Z6690 u46 46) u111 111),Z2403,Z2403⟩,Z3375⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4758 u78 78) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1789,(R Z5796 u112 112),Z1789,Z1789⟩,⟨Z2683,(R (R Z7033 u46 46) u64 64),Z2683,Z2683⟩,Z3620⟩,⟨⟨(R u68 Z1012 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,Z5986,Z1970,Z1970⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7391 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1100 u30 30),(R Z4893 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2013,(R Z6086 u46 46),Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z7642 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z248,(R Z4274 u106 106),Z248,Z248⟩,⟨Z1316,(R Z5405 u124 124),Z1316,Z1316⟩,⟨(R Z2238 u111 111),(R Z6489 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3197,(R Z7788 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4651 u112 112),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1553,(R Z5715 u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6823,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨(R u65 Z845 65),(R Z4798 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z5827,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R Z7132 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3977 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,Z5140,Z1126,Z1126⟩,⟨Z2044,Z6210,Z2044,Z2044⟩,⟨(R u57 Z2949 57),(R Z7666 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4395 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,Z5551,Z1340,Z1340⟩,⟨Z2267,(R Z6562 u30 30),Z2267,Z2267⟩,⟨Z3244,(R Z7833 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4674,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1680,(R (R Z5754 u106 106) u112 112),Z1680,Z1680⟩,⟨Z2609,(R Z6868 u64 64),Z2609,Z2609⟩,Z3527⟩,⟨⟨Z911,(R (R Z4842 u78 78) u112 112),Z911,Z911⟩,⟨(R u53 Z1881 53),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2756 53),(R Z7187 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4019 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5172 u112 112),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u121 Z2121 121),(R Z6290 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R Z7704 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4526 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1393 91),(R Z5574 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2344 u111 111),Z6654,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3333⟩,⟨⟨(R Z621 u15 15),(R Z4718 u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1741,(R (R Z5776 u106 106) u124 124),Z1741,Z1741⟩,⟨Z2663,(R Z6991 u64 64),Z2663,Z2663⟩,Z3591⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,(R (R Z5870 u120 120) u124 124),Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R Z7333 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4126,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1270 121),(R (R Z5375 u106 106) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7754 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z453,Z4598,Z453,Z453⟩,⟨Z1476,Z5682,Z1476,Z1476⟩,⟨Z2409,(R Z6702 u111 111),Z2409,Z2409⟩,Z3382⟩,⟨⟨(R u79 Z748 79),(R Z4762 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1805,(R Z5801 u112 112),Z1805,Z1805⟩,⟨(R Z2715 u120 120),(R Z7052 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3637⟩,⟨⟨Z1023,(R Z4877 u78 78),Z1023,Z1023⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R Z2880 u64 64),(R Z7500 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1056 117),(R Z4882 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,(R Z6026 u64 64),Z1982,Z1982⟩,⟨(R u57 Z2914 57),(R Z7538 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4162 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z5389,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6454 u30 30),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7760 u30 30) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4610 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,(R Z5691 u112 112),Z1498,Z1498⟩,⟨(R Z2423 u15 15),Z6724,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3412⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4787 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1817,(R Z5812 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2722 53),(R Z7108 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z4899 u78 78) u120 120),Z1108,Z1108⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨(R u121 Z2937 121),(R Z7647 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4287 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1329,Z5521,Z1329,Z1329⟩,⟨Z2243,Z6502,Z2243,Z2243⟩,⟨Z3205,(R Z7796 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4660 u112 112) u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5730,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2576,(R Z6838 u64 64),Z2576,Z2576⟩,Z3451⟩,⟨⟨Z877,(R Z4818 u78 78),Z877,Z877⟩,⟨(R u68 Z1857 68),(R Z5834 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z7144 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u23 Z1135 23),(R Z5151 u106 106),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6230 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2954 57),(R Z7678 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1375 91),(R Z5559 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6606,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3263 u111 111),(R (R Z7839 u46 46) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z586 68),Z4686,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1703 65),(R Z5762 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6879 u46 46),Z2623,Z2623⟩,Z3536⟩,⟨⟨Z917,(R (R Z4849 u78 78) u106 106),Z917,Z917⟩,⟨(R u53 Z1891 53),(R Z5852 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),(R Z7237 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4026 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5180 u124 124),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2131 u106 106),Z6370,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7726 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4561 u106 106) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1413 32),(R Z5583 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6670 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u79 Z641 79),(R Z4727 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1763 u106 106),(R (R Z5784 u106 106) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,Z7009,Z2670,Z2670⟩,Z3613⟩,⟨⟨(R u4 Z990 4),(R (R Z4866 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7352 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1988,Z6058,Z1988,Z1988⟩,⟨(R u57 Z2920 57),(R Z7587 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4174 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1296,(R Z5398 u112 112),Z1296,Z1296⟩,⟨Z2217,Z6462,Z2217,Z2217⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4622 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1535,(R Z5704 u120 120),Z1535,Z1535⟩,⟨(R u16 Z2463 16),(R Z6744 u46 46),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3418⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4791 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u4 Z1827 4),Z5816,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z7114 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1116,(R Z4903 u78 78),Z1116,Z1116⟩,⟨Z2030,(R Z6154 u46 46),Z2030,Z2030⟩,⟨(R u121 Z2942 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4306,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1333,(R Z5535 u112 112),Z1333,Z1333⟩,⟨Z2250,(R Z6518 u46 46),Z2250,Z2250⟩,⟨Z3209,(R Z7805 u111 111),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4664 u112 112) u124 124),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1611 32),(R Z5737 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2599,(R (R Z6847 u30 30) u64 64),Z2599,Z2599⟩,Z3472⟩,⟨⟨Z887,(R (R Z4823 u78 78) u124 124),Z887,Z887⟩,⟨(R u68 Z1863 68),(R (R Z5839 u112 112) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z7159 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4010 u78 78) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1151 23),(R Z5158 u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6254 u30 30),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2979 121),(R (R Z7682 u46 46) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4486 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1384 91),(R Z5566 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2318 u46 46),Z6622,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7845 u46 46) u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨Z1723,(R (R Z5769 u106 106) u112 112),Z1723,Z1723⟩,⟨Z2645,(R Z6900 u64 64),Z2645,Z2645⟩,Z3563⟩,⟨⟨(R u91 Z958 91),(R Z4853 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1909 117),(R Z5860 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R Z7271 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4038 u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R Z5189 u120 120),Z1235,Z1235⟩,⟨(R Z2157 u46 46),Z6379,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3060,(R (R Z7737 u30 30) u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z427 65),(R Z4568 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5660 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6682,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3359⟩,⟨⟨(R u16 Z654 16),(R Z4754 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1782,(R Z5789 u112 112),Z1782,Z1782⟩,⟨Z2678,(R Z7021 u64 64),Z2678,Z2678⟩,Z3617⟩,⟨⟨(R u68 Z1006 68),(R Z4870 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z5981,Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z7373 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z4890 u78 78) u120 120),Z1095,Z1095⟩,⟨Z2007,Z6077,Z2007,Z2007⟩,⟨(R u57 Z2927 57),Z7637,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z237,Z4186,Z237,Z237⟩,⟨(R Z1313 u30 30),(R Z5402 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2225,(R Z6478 u46 46),Z2225,Z2225⟩,⟨(R (R Z3183 u30 30) u46 46),Z7782,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4638 u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5711 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨(R u1 Z817 1),(R (R Z4795 u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1834 4),(R Z5821 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2734 53),(R Z7124 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,(R Z5128 u106 106),Z1123,Z1123⟩,⟨Z2035,Z6178,Z2035,Z2035⟩,⟨Z2946,(R Z7659 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z322 79),(R Z4382 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1337,(R Z5545 u106 106),Z1337,Z1337⟩,⟨Z2259,(R Z6546 u30 30),Z2259,Z2259⟩,⟨(R Z3234 u64 64),(R Z7822 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4670 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5749 u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2606,(R Z6855 u64 64),Z2606,Z2606⟩,Z3495⟩,⟨⟨Z897,(R (R Z4839 u78 78) u106 106),Z897,Z897⟩,⟨(R u53 Z1874 53),(R (R Z5843 u112 112) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R (R Z7169 u46 46) u64 64),Z2753,Z2753⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4015 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5165 u112 112),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u57 Z2089 57),Z6274,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),(R Z7691 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4506,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1390 91),(R Z5570 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2328,(R Z6642 u111 111),Z2328,Z2328⟩,⟨Z3319,(R (R Z7851 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4709 u120 120) u124 124),Z609,Z609⟩,⟨Z1735,(R (R Z5773 u106 106) u112 112),Z1735,Z1735⟩,⟨Z2658,(R Z6972 u30 30),Z2658,Z2658⟩,Z3570⟩,⟨⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R Z5866 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3763⟩⟩,⟨⟨⟨Z175,(R Z4046 u78 78),Z175,Z175⟩,⟨(R u57 Z1254 57),(R Z5356 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2161 u46 46),Z6418,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3074 u64 64),(R (R Z7744 u30 30) u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z436,(R Z4593 u112 112),Z436,Z436⟩,⟨(R Z1470 u30 30),(R Z5673 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,(R Z6694 u46 46),Z2404,Z2404⟩,Z3376⟩,⟨⟨(R u79 Z742 79),(R Z4759 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1790,(R (R Z5798 u112 112) u120 120),Z1790,Z1790⟩,⟨Z2684,(R (R Z7035 u64 64) u111 111),Z2684,Z2684⟩,Z3629⟩,⟨⟨(R u68 Z1013 68),(R Z4874 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,(R Z5990 u30 30),Z1971,Z1971⟩,⟨Z2865,(R (R Z7394 u46 46) u64 64),Z2865,Z2865⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R Z4894 u78 78) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2016,Z6094,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R Z7643 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z249,Z4278,Z249,Z249⟩,⟨Z1325,(R Z5408 u120 120),Z1325,Z1325⟩,⟨Z2239,(R Z6490 u64 64),Z2239,Z2239⟩,⟨Z3199,(R Z7790 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z526 79),(R Z4656 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5718 u112 112),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6825 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3441⟩,⟨⟨(R u65 Z854 65),(R Z4814 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),(R Z5829 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,(R Z5141 u112 112),Z1127,Z1127⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨(R u57 Z2950 57),(R Z7672 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4398,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u91 Z1368 91),(R Z5552 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z6566 u30 30) u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3246,(R Z7834 u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R Z5755 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z6870 u46 46),Z2610,Z2610⟩,Z3528⟩,⟨⟨Z913,(R Z4844 u78 78),Z913,Z913⟩,⟨(R u53 Z1883 53),(R (R Z5848 u112 112) u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2757 53),(R Z7214 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4021 u78 78) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z5174 u112 112) u120 120),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R Z7708 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4528 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨(R Z2345 u111 111),(R Z6658 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3337⟩,⟨⟨(R u79 Z637 79),(R Z4720 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1744,(R Z5777 u106 106),Z1744,Z1744⟩,⟨Z2665,(R (R Z7000 u30 30) u64 64),Z2665,Z2665⟩,Z3593⟩,⟨⟨(R u4 Z984 4),(R (R Z4862 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z5871 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2809 53),Z7334,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4134,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1271 121),(R (R Z5379 u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2195,(R Z6434 u46 46),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7755 u30 30) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1481,Z5686,Z1481,Z1481⟩,⟨Z2412,(R (R Z6706 u64 64) u111 111),Z2412,Z2412⟩,Z3384⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),(R (R Z4764 u78 78) u120 120),(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨Z1808,(R Z5804 u124 124),Z1808,Z1808⟩,⟨(R Z2716 u124 124),(R Z7067 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3639⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R Z4878 u78 78),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R Z2881 u64 64),(R Z7502 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z7566 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4163 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z5390 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z6455 u30 30),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7762 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4612 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1499,(R Z5692 u112 112),Z1499,Z1499⟩,⟨(R Z2426 u15 15),(R Z6728 u111 111),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3413⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4788 u78 78),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1818,(R Z5813 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z7109,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R (R Z4900 u78 78) u120 120),Z1110,Z1110⟩,⟨(R Z2027 u111 111),Z6142,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2938 121),(R (R Z7648 u30 30) u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4290,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1330,(R Z5525 u112 112),Z1330,Z1330⟩,⟨Z2245,Z6506,Z2245,Z2245⟩,⟨Z3206,Z7797,Z3206,Z3206⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4661 u112 112) u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1592 91),(R (R Z5734 u112 112) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,(R Z6839 u30 30),Z2581,Z2581⟩,Z3469⟩,⟨⟨Z879,(R (R Z4819 u78 78) u112 112),Z879,Z879⟩,⟨(R u68 Z1859 68),(R Z5835 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7148 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u23 Z1137 23),(R (R Z5153 u106 106) u120 120),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R Z2078 u112 112),Z6238,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2955 57),(R Z7679 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4418,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1376 91),(R Z5562 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6610,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R Z7841 u64 64) u111 111),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4689,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R (R Z5765 u106 106) u124 124),Z1706,Z1706⟩,⟨Z2634,(R (R Z6880 u46 46) u64 64),Z2634,Z2634⟩,Z3538⟩,⟨⟨(R Z941 u27 27),(R Z4850 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),(R Z5854 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z7247 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4031 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5182,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2140,Z6374,Z2140,Z2140⟩,⟨(R u121 Z3039 121),(R (R Z7729 u46 46) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4562 u106 106) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),(R Z5585 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6671 u64 64),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3353⟩,⟨⟨Z645,(R Z4728 u124 124),Z645,Z645⟩,⟨(R Z1764 u106 106),(R (R Z5785 u106 106) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,Z7010,Z2671,Z2671⟩,Z3614⟩,⟨⟨(R u68 Z999 68),(R (R Z4867 u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z5966,Z1961,Z1961⟩,⟨(R u53 Z2820 53),(R Z7357 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z4887 u78 78) u112 112),Z1076,Z1076⟩,⟨Z1995,(R Z6062 u30 30),Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R Z7615 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4178 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R (R Z5399 u112 112) u120 120),Z1302,Z1302⟩,⟨Z2219,Z6469,Z2219,Z2219⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7768 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z493,(R Z4623 u112 112),Z493,Z493⟩,⟨Z1544,(R Z5706 u124 124),Z1544,Z1544⟩,⟨(R u16 Z2472 16),Z6746,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3420⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z4792 u78 78) u112 112),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R u4 Z1828 4),(R Z5817 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z7117 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1119,(R Z5081 u112 112),Z1119,Z1119⟩,⟨Z2032,(R Z6158 u111 111),Z2032,Z2032⟩,⟨(R u121 Z2943 121),Z7655,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨Z1334,(R Z5538 u120 120),Z1334,Z1334⟩,⟨Z2254,Z6526,Z2254,Z2254⟩,⟨Z3211,(R Z7807 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z554 4),(R Z4665 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5742,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2600,Z6850,Z2600,Z2600⟩,Z3488⟩,⟨⟨Z888,(R Z4824 u78 78),Z888,Z888⟩,⟨(R u68 Z1864 68),(R (R Z5840 u112 112) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z7162 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4011 u78 78) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1153 23),(R Z5161 u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6262,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2981 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4487 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1387 91),(R Z5567 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2319 u46 46),Z6630,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7847 u64 64) u111 111),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z606,(R Z4698 u124 124),Z606,Z606⟩,⟨Z1724,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1724,Z1724⟩,⟨Z2646,(R Z6916 u64 64),Z2646,Z2646⟩,Z3564⟩,⟨⟨(R Z966 u87 87),(R (R Z4855 u78 78) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1911 117),(R Z5861 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R Z7282 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4039 u78 78) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z5191 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2158 u46 46),Z6382,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3062,(R Z7739 u30 30),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4574 u106 106) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5665 u106 106) u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6685 u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3372⟩,⟨⟨Z657,(R Z4756 u78 78),Z657,Z657⟩,⟨Z1787,(R Z5792 u120 120),Z1787,Z1787⟩,⟨Z2680,(R Z7026 u64 64),Z2680,Z2680⟩,Z3618⟩,⟨⟨(R u68 Z1008 68),(R Z4871 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z5982,Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z7387 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1097 u30 30),(R (R Z4891 u78 78) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2009,Z6078,Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R Z7639 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z242,Z4258,Z242,Z242⟩,⟨(R Z1314 u30 30),Z5403,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2236 u111 111),(R Z6481 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7786 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4649 u112 112),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1551 u78 78),(R (R Z5713 u106 106) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨(R u65 Z840 65),(R (R Z4796 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R Z5822 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z7127 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,Z5130,Z1124,Z1124⟩,⟨Z2038,Z6202,Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z7662,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4386,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1338,(R (R Z5547 u106 106) u120 120),Z1338,Z1338⟩,⟨Z2264,(R Z6550 u30 30),Z2264,Z2264⟩,⟨(R Z3235 u64 64),(R (R Z7831 u64 64) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4671 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),(R Z5750 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z6859 u46 46),Z2607,Z2607⟩,Z3498⟩,⟨⟨Z899,(R Z4840 u78 78),Z899,Z899⟩,⟨(R u53 Z1877 53),(R (R Z5844 u112 112) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2754 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4017 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1186 23),(R Z5168 u120 120),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u57 Z2095 57),(R Z6278 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),(R (R Z7693 u30 30) u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4508,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1391 91),(R Z5571 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,Z6646,Z2330,Z2330⟩,⟨Z3323,(R (R Z7852 u64 64) u111 111),Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4711 u120 120) u124 124),Z618,Z618⟩,⟨Z1736,(R Z5774 u106 106),Z1736,Z1736⟩,⟨Z2660,Z6976,Z2660,Z2660⟩,Z3585⟩,⟨⟨(R u4 Z978 4),(R (R Z4859 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R Z5867 u124 124),Z1924,Z1924⟩,⟨Z2806,(R (R Z7291 u64 64) u111 111),Z2806,Z2806⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4047 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5366 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2162 u46 46),Z6422,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3075 u64 64),(R (R Z7747 u30 30) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z440,(R Z4595 u112 112),Z440,Z440⟩,⟨(R Z1471 u30 30),Z5679,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,(R (R Z6698 u46 46) u64 64),Z2406,Z2406⟩,Z3378⟩,⟨⟨(R u79 Z743 79),(R Z4760 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1802,(R (R Z5799 u112 112) u124 124),Z1802,Z1802⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7036 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3632⟩,⟨⟨(R u68 Z1015 68),(R Z4875 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨Z2872,(R (R Z7396 u64 64) u111 111),Z2872,Z2872⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),(R (R Z4895 u78 78) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2022,Z6118,Z2022,Z2022⟩,⟨(R u121 Z2933 121),(R Z7644 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z250,Z4282,Z250,Z250⟩,⟨Z1326,(R Z5409 u124 124),Z1326,Z1326⟩,⟨(R Z2240 u111 111),(R Z6491 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3200,(R (R Z7791 u46 46) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4657 u112 112) u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1557 32),(R Z5721 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3443⟩,⟨⟨Z859,(R Z4815 u78 78),Z859,Z859⟩,⟨(R u68 Z1851 68),Z5830,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3979 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,(R Z5148 u106 106),Z1128,Z1128⟩,⟨Z2053,(R Z6218 u46 46),Z2053,Z2053⟩,⟨(R u57 Z2951 57),Z7673,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4406 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1372 91),(R Z5555 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6570,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3258 u111 111),(R Z7836 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4678 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),(R (R Z5757 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6873 u64 64),Z2611,Z2611⟩,Z3530⟩,⟨⟨Z914,(R (R Z4845 u78 78) u120 120),Z914,Z914⟩,⟨(R u53 Z1885 53),(R (R Z5849 u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R Z7226 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4022 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1197 32),(R (R Z5175 u112 112) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7719 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4538 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1407 32),Z5576,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2346,(R Z6662 u111 111),Z2346,Z2346⟩,Z3339⟩,⟨⟨(R u79 Z638 79),(R Z4722 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1760 u106 106),(R Z5778 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z7001,Z2666,Z2666⟩,Z3594⟩,⟨⟨(R u4 Z986 4),(R (R Z4863 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),(R Z5872 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7339 u46 46),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4150 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5382,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,Z6442,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7756 u30 30) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z461,Z4604,Z461,Z461⟩,⟨Z1495,(R Z5687 u112 112),Z1495,Z1495⟩,⟨Z2413,(R Z6710 u64 64),Z2413,Z2413⟩,Z3385⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R (R Z4765 u78 78) u124 124),(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨Z1813,Z5806,Z1813,Z1813⟩,⟨(R (R Z2717 u120 120) u124 124),Z7087,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3641⟩,⟨⟨(R u53 Z1030 53),(R (R Z4879 u78 78) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨(R Z2883 u64 64),(R Z7511 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29839 ok29839)
