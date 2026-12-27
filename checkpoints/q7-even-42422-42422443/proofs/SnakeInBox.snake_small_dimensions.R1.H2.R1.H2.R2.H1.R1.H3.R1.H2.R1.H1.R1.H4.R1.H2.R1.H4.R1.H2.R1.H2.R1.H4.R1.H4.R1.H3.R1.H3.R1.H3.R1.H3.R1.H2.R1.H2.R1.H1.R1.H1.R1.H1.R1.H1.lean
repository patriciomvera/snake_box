import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27744 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 139647037456462) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 9371954915616207143002) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133264076869) (lf 990868890009960460) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 8560289131788860375062) (lf 1859795) (lf 1859795))) (node (node (lf 13624369291) (lf 136350985551916) (lf 13624369291) (lf 13624369291)) (node (lf 134152566636692) (lf 1022405086275698708) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332555767885) (lf 8560009904213916385294) (lf 53332555767885) (lf 53332555767885)) (node (lf 1148555360443678910) (lf 936836688792485920) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 963853893275631750) (lf 9150422830154240180278) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1441952) (lf 124805576065060) (lf 1441952) (lf 1441952)) (node (lf 123709957996704) (lf 999883789604470804) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309881) (lf 936845484885508144) (lf 3309881) (lf 3309881))) (node (node (lf 11476967587) (lf 117653516222542) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140365) (lf 7010402336126691033100) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 720660612841209878) (lf 811051) (lf 811051)) (node (lf 3391851) (lf 999903577189843006) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 14362402902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 9371981942711529554020) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 999876089399148556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523817079) (lf 855775199000772646) (lf 8523817079) (lf 8523817079))) (node (node (lf 9597698182) (lf 13690830894) (lf 9597698182) (lf 9597698182)) (node (lf 9076653868811560468630) (lf 1022438071625023508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 855761998687174670) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 8191345248612301635616) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 123157516910646) (lf 10805780629) (lf 10805780629)) (node (lf 125907840344261) (lf 124806381633584) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 8117306064141126238228) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260743) (lf 5906071608) (lf 3260743) (lf 3260743))) (node (node (lf 125906229502117) (lf 15435874382) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960629901) (lf 8559955859918876213260) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 720658409657204758) (lf 7584194661) (lf 7584194661)) (node (lf 3449251) (lf 8560289163674697580624) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (node (lf 97318323159184) (lf 124804905664524) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526963769429) (lf 693636815516778510) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783927) (lf 114359544709180) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715085) (lf 17046683694) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 1130524462816133142) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 8191237152325639897102) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178789) (lf 990882084149493796) (lf 3178789) (lf 3178789))) (node (node (lf 6241296397) (lf 981886979388637242) (lf 6241296397) (lf 6241296397)) (node (lf 1646665) (lf 1022424880303865918) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 882786895388934164) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 999913472794427448) (lf 3473749) (lf 3473749))) (node (node (lf 1384489) (lf 123152819290196) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 999883789067599884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 8117360108436166410262) (lf 7449927727) (lf 7449927727)) (lf 8926117934))) (node (node (node (lf 1253521) (lf 810742494416715820) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 124804905680910) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439131) (lf 84671925288974) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905708437736) (lf 1044949473094860880) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7748434236364146507923) (lf 9150548929844295155764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 124809469182046) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800609) (lf 675621311992741908) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506479) (lf 999890383050080294) (lf 3506479) (lf 3506479))) (node (node (lf 1288081172622131214) (lf 963882476215369804) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1044949476249747652) (lf 124808529117264) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915945) (lf 8117423157731438084116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539291) (lf 999906875724562492) (lf 3539291) (lf 3539291))) (node (node (lf 15637815465) (lf 8265123247394833252438) (lf 15637815465) (lf 15637815465)) (node (lf 1008921229187940496) (lf 792710504258076684) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974899) (lf 8117423158830949711894) (lf 974899) (lf 974899)) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 688133) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 136354072559706) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632900) (lf 7674701295563557027852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 855771900465889312) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 98961684070446) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 1022413882368851988) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977997) (lf 747675607227482126) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523817073) (lf 7674701306558673305632) (lf 8523817073) (lf 8523817073))) (node (node (lf 1677910037) (lf 12214452278) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 124805576327204) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 720657308266528788) (lf 811075) (lf 811075)) (node (lf 3473723) (lf 1044931877553012784) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 1035945568885194830) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939107644646129676) (lf 5534689831825006821388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941731) (lf 855768601662570518) (lf 1941731) (lf 1941731)) (node (lf 3285391) (lf 8191246189211708604484) (lf 3285391) (lf 3285391)))) (node (node (node (lf 303109) (lf 1026943869403299936) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169870) (lf 139653278580836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653068487) (lf 5903624714399380570126) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 855780696558911536) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 119852807913518) (lf 3288473615) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 124804905746454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909938767) (lf 999877188910514190) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 792723698397610020) (lf 3293449) (lf 3293449))) (node (node (lf 102264984453258) (lf 9150620988537844842550) (lf 102264984453258) (lf 102264984453258)) (node (lf 1026932878448541828) (lf 124807320944696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 7674593213570546450452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457357) (lf 936853181466918968) (lf 3457357) (lf 3457357))) (node (node (lf 8412526040113556504708) (lf 1144050653250650190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132620) (lf 7010438364923710062604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 738672806019235862) (lf 7315693613) (lf 7315693613)) (lf 3359103))) (node (node (node (lf 335897) (lf 1089648) (lf 335897) (lf 335897)) (node (lf 3959873587) (lf 792710506875322380) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584173080) (lf 675618013457858574) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 9372063017957162926262) (lf 127553684439100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14027071633) (lf 7896026217641687826484) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998013082) (lf 124805711085606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139653010940122) (lf 8117504219226196017166) (lf 139653010940122) (lf 139653010940122)) (node (lf 3309861) (lf 8117504231320823922724) (lf 3309861) (lf 3309861))) (node (node (lf 1279072875734794252) (lf 119859250413626) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 5436416069) (lf 990896378270679102) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 1044916484390191124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473751) (lf 999920069864292408) (lf 3473751) (lf 3473751))) (node (node (lf 7046766631) (lf 125351842578516) (lf 7046766631) (lf 7046766631)) (node (lf 44535523155985) (lf 7305631306099873546252) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 855766396733685782) (lf 17114718439) (lf 17114718439)) (lf 125353251864622))) (node (node (node (lf 1646745) (lf 98967589650476) (lf 1646745) (lf 1646745)) (node (lf 31339638464533) (lf 1022413881966198798) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 936833394418515982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 999920073890840668) (lf 1007707) (lf 1007707))) (node (node (lf 83418980840614172431630340) (lf 8486529193584326639668) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341879) (lf 1022413883174158368) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 8117243013746342936596) (lf 6510288977) (lf 6510288977)) (node (lf 3309873) (lf 8117423167627042734118) (lf 3309873) (lf 3309873))) (node (node (lf 1288081174635397134) (lf 117661435084876) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 6107553867) (lf 124809334456408) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 8191237155624174780436) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375461) (lf 990906273405468732) (lf 3375461) (lf 3375461))) (node (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 1008921229187940496) (lf 792710506137124876) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395718072385586) (lf 8117459187627968741398) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 963882479503720524)))) (node (node (node (node (lf 1335431) (lf 1008923973335646294) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 125359358771296) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400518164) (lf 7305793435686459179020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 87971265708064) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891447050372) (lf 1116992771199516718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730988573316399126) (lf 1022421578950361108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15034196172) (lf 7674593210272011567118) (lf 15034196172) (lf 15034196172)) (node (lf 211114689232992) (lf 8191237162221244547104) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 2214797333) (lf 1035927976699134006) (lf 2214797333) (lf 2214797333)) (node (lf 46734412161093) (lf 124805710315558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 720657310145576980) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 8117504237917893689392) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 1008926169741606990) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793849485) (lf 666609714423037964) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 84672462389270) (lf 2056431) (lf 2056431)) (node (lf 3539313) (lf 1044942872669519940) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1351813) (lf 1035953267681312868) (lf 1351813) (lf 1351813)) (node (lf 62125695688749) (lf 139653412798566) (lf 62125695688749) (lf 62125695688749)) (node (lf 999917328870719638) (lf 666610814203101198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 1044931880908816432) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 123152819290158) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 1022421579084578838) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 990869989521588238) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 8560081973902582349860) (lf 3473693) (lf 3473693))) (node (node (lf 981886983751221386) (lf 9372062982216054931510) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98530627489893313900199942) (lf 124807320944700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 792714902304587796) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 1044939574134423608) (lf 3457359) (lf 3457359))) (node (node (lf 88858040197222780681601030) (lf 1035945568885194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523106831) (lf 720660612170121228) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 747680005542428694) (lf 15906480301) (lf 15906480301)) (lf 3473791))) (node (node (node (lf 1187975) (lf 16644087928) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 1022424876948422668) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357961290) (lf 7674521152677973508110) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131097) (lf 999903581216423998) (lf 8121131097) (lf 8121131097))) (node (node (lf 10403094675) (lf 7896044232040197341236) (lf 10403094675) (lf 10403094675)) (node (lf 4094124077) (lf 104463940214846) (lf 4094124077) (lf 4094124077)) (node (lf 6510338141) (lf 999877188910776334) (lf 6510338141) (lf 6510338141)) (node (lf 3440941) (lf 91263492096038) (lf 3440941) (lf 3440941))) (node (node (lf 4228128783) (lf 126456320278586) (lf 4228128783) (lf 4228128783)) (node (lf 7047094345) (lf 124807723810884) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 936830091722719252) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227993) (lf 891817184522125372) (lf 3227993) (lf 3227993))) (node (node (lf 3825606697) (lf 1117019159478976596) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192781) (lf 8191075021639542636556) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161873) (lf 1044917583901818902) (lf 7584161873) (lf 7584161873)) (lf 1105966))) (node (node (node (lf 9597722763) (lf 112161729380396) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 1022431474152505358) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956382669815962) (lf 1044919785475604494) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056379) (lf 738678303845810208) (lf 2056379) (lf 2056379))) (node (node (lf 98966046916740) (lf 9150620987438333214772) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 1022425977802244128) (lf 17114325175) (lf 17114325175)) (node (lf 106389051217826615441096736) (lf 747682210471264276) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3408183) (lf 999890383050309670) (lf 3408183) (lf 3408183))) (node (node (lf 794657) (lf 1035940071998275660) (lf 794657) (lf 794657)) (node (lf 13758980235) (lf 1044959922884509788) (lf 13758980235) (lf 13758980235)) (node (lf 1117020815994978472) (lf 936830092259754004) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506533) (lf 127550328864828) (lf 3506533) (lf 3506533))) (node (node (lf 12550758563) (lf 125358687682646) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 76969840934924) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 8117504223624242528278) (lf 2007251) (lf 2007251)) (lf 117656804573262)))) (node (node (node (node (lf 1597579) (lf 1117010363385823237) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 136354475212896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 936825694213242892) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 90170288734244) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 12482723886) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161190) (lf 1022431474555158548) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701915) (lf 8117360104038119899150) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 8117504229121800667168) (lf 3449251) (lf 3449251))) (node (node (lf 5972959257) (lf 9150548930943806783542) (lf 5972959257) (lf 5972959257)) (node (lf 97926681079912863791333380) (lf 1022438072832983078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 738671706776043540) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293509) (lf 8560280138883256778800) (lf 3293509) (lf 3293509))) (node (node (lf 99517413499043) (lf 1144037459110920270) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301325) (lf 7305577262904345001996) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 6493974572352735019030) (lf 1859755) (lf 1859755)) (node (lf 3473779) (lf 1044943972181147718) (lf 3473779) (lf 3473779)))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (node (lf 11216124826914795094032) (lf 139654620758136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 7674512145478718750734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 120956614574136) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 917550) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751533025091626) (lf 82470016581654) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8523604055) (lf 8191210130727875624974) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 990882084149461028) (lf 3440927) (lf 3440927))) (node (node (lf 4093911053) (lf 963872580610670650) (lf 4093911053) (lf 4093911053)) (node (lf 1035937878814244998) (lf 15234433084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563297027211302) (lf 8191147083631627206676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342673) (lf 936857579513495608) (lf 3342673) (lf 3342673))) (node (node (lf 1035920284480454790) (lf 1144031961552699476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 855768600991481868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 8117315072439892623382) (lf 7584211023) (lf 7584211023)) (lf 1089543))) (node (node (node (lf 1187973) (lf 17046683653) (lf 1187973) (lf 1187973)) (node (lf 12550856883) (lf 1022438071088152588) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002698) (lf 8559964868217642598414) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 66527500640313) (lf 999907979262935110) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 1035926877187457076) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 10335576152) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 5903633724897170210836) (lf 6510338129) (lf 6510338129)) (node (lf 3359023) (lf 1044926379994841126) (lf 3359023) (lf 3359023))) (node (node (lf 6375530511) (lf 9372062984415078187066) (lf 6375530511) (lf 6375530511)) (node (lf 15638012103) (lf 124807858028614) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 1044916484390223892) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 999903577189630012) (lf 3391835) (lf 3391835))) (node (node (lf 11879653543) (lf 917588) (lf 11879653543) (lf 11879653543)) (node (lf 101553901350691461164236816) (lf 7231862344203410636812) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 990874387568099350) (lf 974965) (lf 974965)) (lf 1008906381149601846))) (node (node (node (lf 10403045515) (lf 119858310889516) (lf 10403045515) (lf 10403045515)) (node (lf 134152566751396) (lf 1044959917650018318) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321755) (lf 7674566188674247294990) (lf 6510321755) (lf 6510321755)) (node (lf 115457101795695841518534718) (lf 87964957212704) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5838921751) (lf 1144013269855240244) (lf 5838921751) (lf 5838921751)) (node (lf 1556656) (lf 1022438072430329888) (lf 1556656) (lf 1556656)) (node (lf 123709890896033) (lf 855768601528352788) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 96761050234928) (lf 3522871) (lf 3522871))) (node (node (lf 123156108083344) (lf 13691125836) (lf 123156108083344) (lf 123156108083344)) (node (lf 1679437) (lf 5903597691702104670220) (lf 1679437) (lf 1679437)) (node (lf 1007727) (lf 990873288056700948) (lf 1007727) (lf 1007727)) (node (lf 3457383) (lf 8117459209618201296958) (lf 3457383) (lf 3457383))) (node (node (lf 33538393350181) (lf 14362214486) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569923) (lf 1044912086343680012) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 999881586957287446) (lf 2023635) (lf 2023635)) (lf 9060614222))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133264076821) (lf 999876089398919180) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 792721505682587680) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 9372062976718496792620) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1022407285298987028) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 738668408241160206) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443547838) (lf 87966836293664) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 963870386017198214) (lf 102266795671606) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4765294659) (lf 124805576097828) (lf 4765294659) (lf 4765294659)) (node (lf 123709823778976) (lf 1044919785878257684) (lf 123709823778976) (lf 123709823778976)) (node (lf 3359035) (lf 96762929315888) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 688206) (lf 12013838499) (lf 12013838499)) (node (lf 51132458639373) (lf 7674485122781442850828) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 792718206879268886) (lf 614443) (lf 614443)) (node (lf 3457387) (lf 1044939574134636606) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 14630469637) (lf 1089541) (lf 1089541)) (node (lf 34637904994319) (lf 15301738596) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038389123694614) (lf 8191345237617185357836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 1044926383350677542) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 7516831790) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 999880487781253140) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701903) (lf 891790796243009550) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 8560289137286418513952) (lf 3211529) (lf 3211529))) (node (node (lf 87971199107220) (lf 8486529194683838267446) (lf 87971199107220) (lf 87971199107220)) (node (lf 918844288368394372) (lf 1022438073504071728) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644005) (lf 8560027921910960783380) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375437) (lf 120952453562424) (lf 3375437) (lf 3375437))) (node (node (lf 6641602578041397330052) (lf 1144040757645852750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854109071898132676) (lf 693636815382560780) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 8117288050842128351254) (lf 7584194637) (lf 7584194637)) (node (lf 3187075) (lf 999920069864292440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1022405085738827788) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 6124994650483552600078) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 10335486012) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 6863008549512073887796) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 1022439171270885398) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612375) (lf 8117459183229922230286) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 999889283538452516) (lf 3195173) (lf 3195173))) (node (node (lf 6241624085) (lf 12482936890) (lf 6241624085) (lf 6241624085)) (node (lf 4899528773) (lf 1022431477373730878) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 936830091722686484) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 120952453791800) (lf 3490133) (lf 3490133))) (node (node (lf 2751782949) (lf 15033172052) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 1044919785341386764) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 8191147084731138834454) (lf 8523735119) (lf 8523735119)) (lf 9060335662))) (node (node (node (lf 1384593) (lf 11543101484) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 1022405085873045518) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 855768601125699598) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712122600) (lf 120956614574168) (lf 16712122600) (lf 16712122600))) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 127558583795816) (lf 8523341883) (lf 8523341883)) (node (lf 6510321745) (lf 7010438369321756573716) (lf 6510321745) (lf 6510321745)) (node (lf 3522863) (lf 1044926379994873894) (lf 3522863) (lf 3522863))) (node (node (lf 1288081174635479062) (lf 1026932871938080844) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 1663051) (lf 1022438075651555408) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 8191210134026410508308) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 108857557303356) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (node (lf 114912656949392) (lf 7010555458514021908492) (lf 114912656949392) (lf 114912656949392)) (node (lf 811091) (lf 8191210135125922136086) (lf 811091) (lf 811091)) (lf 12482723845)))) (node (node (node (node (lf 1597573) (lf 1089620) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 139652607492186) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 855760900920426508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131109) (lf 882793498230161440) (lf 8121131109) (lf 8121131109))) (node (node (lf 774698310208405636) (lf 12080021550) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 81370504691732) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034196186) (lf 747675607495917582) (lf 15034196186) (lf 15034196186)) (node (lf 8523817057) (lf 8117423164328507850784) (lf 8523817057) (lf 8523817057))) (node (node (lf 2214797335) (lf 1144014369366589494) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 1044959919126413348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 7010483405318030360596) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 7674728336952530599984) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 1117010363385823310) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 693635715870916620) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941707) (lf 882790199426842646) (lf 1941707) (lf 1941707)) (node (lf 3408241) (lf 936856480538820676) (lf 3408241) (lf 3408241)))) (node (node (node (lf 565253) (lf 1035951068658057312) (lf 565253) (lf 565253)) (node (lf 91277957943850287122137102) (lf 15435956326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976533143) (lf 6051198666989325418510) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 936845489851727920) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 688174) (lf 5435957263) (lf 5435957263)) (node (lf 94300641405253634983526424) (lf 1022405086409916438) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451415) (lf 855761998687207438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 7010555471708161441828) (lf 3326217) (lf 3326217))) (node (node (lf 119857170497674) (lf 126456051843126) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026932878649892996) (lf 124807723647032) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 8117315071340380995604) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490125) (lf 104459510726712) (lf 3490125) (lf 3490125))) (node (node (lf 8412526040113757855876) (lf 17046683726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8707854107422429315212) (lf 675616915825278988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 738672806287671318) (lf 7315497005) (lf 7315497005)) (lf 3383707))) (node (node (node (lf 598041) (lf 917511) (lf 598041) (lf 598041)) (node (lf 3691405347) (lf 1022413881831981068) (lf 3691405347) (lf 3691405347)) (node (lf 103972048137830297584074776) (lf 7010438366023221690382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 936853186433122366) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 9150404814656219037748) (lf 14027202705) (lf 14027202705)) (node (lf 1126002723126591642) (lf 124806382174256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940118) (lf 8191291195521168441358) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162407) (lf 990882084149723172) (lf 3162407) (lf 3162407))) (node (node (lf 2214780943) (lf 123157785346106) (lf 2214780943) (lf 2214780943)) (node (lf 5973286981) (lf 1044959920871243838) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 855765297222090772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 1044956066809086008) (lf 3490135) (lf 3490135))) (node (node (lf 3288670245) (lf 1117018059967332436) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412361) (lf 7674566187574735667212) (lf 53331750412361) (lf 53331750412361)) (node (lf 17047609574) (lf 936831191234314262) (lf 17047609574) (lf 17047609574)) (lf 126452763508782))) (node (node (node (lf 1646761) (lf 9371756731943835041836) (lf 1646761) (lf 1646761)) (node (lf 33538661720085) (lf 1022424877082640398) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 84671925518350) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 1044956070164627548) (lf 1007675) (lf 1007675))) (node (node (lf 810731505810817156) (lf 1026919678603984948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341871) (lf 124805307629600) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 8191029990041315360788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 8560145025396877279270) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 119860458373196) (lf 1318945) (lf 1318945)) (node (lf 5302214667) (lf 124809468690520) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 7674737328758622568468) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391845) (lf 1044949469739221052) (lf 3391845) (lf 3391845))) (node (node (lf 11611234467) (lf 9371954913417183887446) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 8117360102938608271372) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669)) (lf 13690830853)))) (node (node (node (node (lf 1597575) (lf 1026938371845161046) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 1035951067114553440) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 8191237151226128269324) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 990879889287249952) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828891648401540) (lf 12214255662) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015642841239) (lf 1130507970007253012) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 792711603769704462) (lf 1826911) (lf 1826911)) (node (lf 211114286514272) (lf 8117459193125526880288) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 3825410069) (lf 1116992771199762486) (lf 3825410069) (lf 3825410069)) (node (lf 55531042054213) (lf 1022421580158320678) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 8117288049742616723476) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8191291214212866113584) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 14630469710) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510062301381) (lf 666609714691473420) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 990876590483931158) (lf 1958091) (lf 1958091)) (node (lf 3359091) (lf 8117504250012521594950) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1613957) (lf 125353386180708) (lf 1613957) (lf 1613957)) (node (lf 62125695688745) (lf 16643981424) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 7010429358823966933006) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 10335256632) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 15033172014) (lf 3288604689) (lf 3288604689)) (node (lf 33539064487979) (lf 1022424877619511318) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523604059) (lf 999877188910546958) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 90163980468260) (lf 3490077) (lf 3490077))) (node (node (lf 2214764557) (lf 139650191573046) (lf 2214764557) (lf 2214764557)) (node (lf 98531217821732469624815622) (lf 138001460478012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 7674638249566820237332) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490127) (lf 107758045659192) (lf 3490127) (lf 3490127))) (node (node (lf 88859811120682653817520134) (lf 117655261069396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232238784527) (lf 792718206208180236) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 7010510428015306260502) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 1253511) (lf 16643981319) (lf 1253511) (lf 1253511)) (node (lf 12550840499) (lf 1022425976460066828) (lf 12550840499) (lf 12550840499)) (node (lf 12765696389844770185298) (lf 675618015336906766) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8121032793) (lf 1044939577490210878) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 124807724351556) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 8560280120191559106574) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 855775192826708006) (lf 3457325) (lf 3457325))) (node (node (lf 6375612431) (lf 12483166266) (lf 6375612431) (lf 6375612431)) (node (lf 7047159881) (lf 1022438074846249028) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 81369766526996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277145) (lf 936853181466918972) (lf 3277145) (lf 3277145))) (node (node (lf 7046832169) (lf 15435874388) (lf 7046832169) (lf 7046832169)) (node (lf 101553310987325458780586000) (lf 6493992581253686394892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161841) (lf 855766396733718550) (lf 7584161841) (lf 7584161841)) (lf 12080685108))) (node (node (node (lf 10403029131) (lf 11543363628) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593222676) (lf 124804099932174) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810525) (lf 6493974567954688507918) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 747685502832132128) (lf 2089087) (lf 2089087))) (node (node (lf 98966248267908) (lf 126455917625396) (lf 98966248267908) (lf 98966248267908)) (node (lf 140200551866551) (lf 1022431475360464928) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025212113) (lf 792718206745051156) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 1044926379995103270) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 9150621000632472748108) (lf 6509830169) (lf 6509830169)) (node (lf 14698504387) (lf 1044959923018727518) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 8117504222524730900500) (lf 893003) (lf 893003)) (node (lf 3359079) (lf 999920069864292412) (lf 3359079) (lf 3359079))) (node (node (lf 12550758539) (lf 9150621006130030886998) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 936825693676175372) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 8191291199919214952470) (lf 2007219) (lf 2007219)) (lf 119855827861582)))) (node (node (node (node (lf 1335443) (lf 1117010364392734806) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 139653010145376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 8117504218126684389388) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 999889287565262884) (lf 16443547829) (lf 16443547829))) (node (node (lf 79174434898054) (lf 1144016568389681198) (lf 79174434898054) (lf 79174434898054)) (node (lf 1107989974220161174) (lf 81370504953876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338139) (lf 8191147080333092323342) (lf 6510338139) (lf 6510338139)) (node (lf 3482023) (lf 8191291205416773091360) (lf 3482023) (lf 3482023))) (node (node (lf 5973155865) (lf 117659958689846) (lf 5973155865) (lf 5973155865)) (node (lf 97926681115941660810297348) (lf 1044959919260631078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598382910851810972958756) (lf 7010501419716539875348) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162439) (lf 8560289146082511536176) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 125351842578510) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323533) (lf 666609716570521612) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 720658407509721110) (lf 2056395) (lf 2056395)) (node (lf 3506547) (lf 990906273405534288) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (node (lf 11216124826914660876304) (lf 1022395190134030348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348821) (lf 666610816082149390) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 122056126218296) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715087) (lf 139646433361966) (lf 10805715087) (lf 10805715087)) (node (lf 11585104750433446281258) (lf 124804636803094) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8523604047) (lf 8560145012202737745934) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 855774093315112996) (lf 3473695) (lf 3473695))) (node (node (lf 6241394701) (lf 102262098214970) (lf 6241394701) (lf 6241394701)) (node (lf 8486466154191170060422) (lf 124809334456380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726957799) (lf 8560081965106489327636) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375445) (lf 990900775847247928) (lf 3375445) (lf 3375445))) (node (node (lf 8486322021408760414342) (lf 1117012562409111636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364581849158054887438) (lf 936833394284298252) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 8191102048734865047574) (lf 7584210991) (lf 7584210991)) (lf 11543814188))) (node (node (node (lf 1253509) (lf 17046741118) (lf 1253509) (lf 1253509)) (node (lf 12282388643) (lf 1022439170599796748) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350227) (lf 720660612304338958) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905708437736) (lf 114359544774736) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161207443) (lf 12080234548) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 15234973784) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 6051207677487115059220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408175) (lf 855775192826740774) (lf 3408175) (lf 3408175))) (node (node (lf 6375858199) (lf 139650460008506) (lf 6375858199) (lf 6375858199)) (node (lf 14027399365) (lf 1022438074980466758) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 7305766418486741418004) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 1044939574134423612) (lf 3440987) (lf 3440987))) (node (node (lf 15637749927) (lf 16643981396) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556937) (lf 7674584201973245181964) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 999881586957058070) (lf 958515) (lf 958515)) (lf 100064618741814))) (node (node (node (lf 11476787339) (lf 123156845821996) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751380) (lf 1044913187130769422) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398294605) (lf 720654011610693646) (lf 51133398294605) (lf 51133398294605)) (node (lf 140204310257855) (lf 87966836260896) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (node (lf 1556640) (lf 1022439171941974048) (lf 1556640) (lf 1556640)) (node (lf 123709958095056) (lf 936833394821169172) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211577) (lf 990888681219227696) (lf 3211577) (lf 3211577))) (node (node (lf 2617548835) (lf 136353133035596) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 6493893502061884063756) (lf 44535388921925) (lf 44535388921925)) (node (lf 909387) (lf 999880487445659668) (lf 909387) (lf 909387)) (node (lf 3506535) (lf 8191246185913173721150) (lf 3506535) (lf 3506535))) (node (node (lf 26941055082509) (lf 136353804124246) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 855760899175579660) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1044917583902081046) (lf 2023603) (lf 2023603)) (lf 638981))))) (node (node (node (node (node (lf 1138821) (lf 123154362794068) (lf 1138821) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 126458467762266) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933972254741) (lf 1044912086343712780) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 87971265445920) (lf 1728691) (lf 1728691))) (node (node (lf 5167751181) (lf 139649520484396) (lf 5167751181) (lf 5167751181)) (node (lf 34638441930791) (lf 747678908648046612) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321741) (lf 7674584203072756809742) (lf 6510321741) (lf 6510321741)) (node (lf 1148555359906676926) (lf 990879885126238240) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 963870385950048390) (lf 112162400469046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13356277955) (lf 1022424878559035428) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 6051252713483388846100) (lf 827491) (lf 827491)) (node (lf 3391803) (lf 990888681219260464) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 1008923970718318670) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 639588118806249484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 84672462127126) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506539) (lf 7674737355146901635140) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106501) (lf 14630821978) (lf 106501) (lf 106501)) (node (lf 34637770711055) (lf 136354743648356) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976631495) (lf 5534689832924518449166) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 96767358468144) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 639022) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813337) (lf 1022439171136667668) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338127) (lf 936826793187803150) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 747687702123823140) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 9150611981338590085174) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 1044959919931719728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 747678905762365460) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 122052099407928) (lf 3391821) (lf 3391821))) (node (node (lf 8412490009117514285188) (lf 917582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8117504253868195217548) (lf 6493929530858903093260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 8191075027137100775446) (lf 7584194605) (lf 7584194605)) (node (lf 3219847) (lf 1044956066809086040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 204817) (lf 15436144742) (lf 204817) (lf 204817)) (node (lf 3691421747) (lf 1022407284762116108) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584173128) (lf 6493929531958414721038) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577781943) (lf 120956614574140) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 819754093462863924) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078634) (lf 1044959918186889238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269373654) (lf 8191246159524894654478) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227941) (lf 1044925280483246116) (lf 3227941) (lf 3227941))) (node (node (lf 6241624077) (lf 963872582355566650) (lf 6241624077) (lf 6241624077)) (node (lf 5436416071) (lf 104460249137214) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 81369766494228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 122052099637304) (lf 3408215) (lf 3408215))) (node (node (lf 3288670247) (lf 1144037459110920276) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412365) (lf 720652910220017676) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 8560081966206000955414) (lf 8523735087) (lf 8523735087)) (lf 117656670355502))) (node (node (node (lf 1646737) (lf 810742496564248620) (lf 1646737) (lf 1646737)) (node (lf 33538930286629) (lf 1022407284896333838) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245066907) (lf 882790198889971726) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712106216) (lf 122056126218328) (lf 16712106216) (lf 16712106216))) (node (node (lf 5704458261) (lf 119858847760436) (lf 5704458261) (lf 5704458261)) (node (lf 4228309039) (lf 1022407286104293408) (lf 4228309039) (lf 4228309039)) (node (lf 53332555735073) (lf 7231799298206673846292) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211569) (lf 7674701309857208188966) (lf 3211569) (lf 3211569))) (node (node (lf 1288081174635479054) (lf 13690896460) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 5302231115) (lf 1022439175163199568) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 7674728321559367811092) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490145) (lf 999907975236206652) (lf 3490145) (lf 3490145))) (node (node (lf 3154485291) (lf 9371927891819419615318) (lf 3154485291) (lf 3154485291)) (node (lf 123159329734800) (lf 7231916387398939181068) (lf 123159329734800) (lf 123159329734800)) (node (lf 811059) (lf 8560145016600784257046) (lf 811059) (lf 811059)) (lf 12483338298)))) (node (node (node (node (lf 1138823) (lf 1106004) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 8486529217773582450784) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 8117423153333391573004) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 891800697484918816) (lf 8121131093) (lf 8121131093))) (node (node (lf 918813498284261508) (lf 963870381587218478) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 124804502323220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123160135155916) (lf 7010510423617259749390) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523751521) (lf 882793493800976416) (lf 8523751521) (lf 8523751521))) (node (node (lf 3825410071) (lf 963870381587464246) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 1022413883576811558) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 7231844334202947633172) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 8117450194722365145136) (lf 3522875) (lf 3522875))) (node (node (lf 55528357437477) (lf 14362001486) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 5903624713299868942348) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 891797398681600022) (lf 1941675) (lf 1941675)) (node (lf 3457393) (lf 8117504248913009967172) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155205) (lf 15033475168) (lf 1155205) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 136354877866086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068439) (lf 6493920524759159963662) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 990888685380272176) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 14362001454) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289750265880) (lf 1022408384944848918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376087639) (lf 936826793187835918) (lf 6376087639) (lf 6376087639)) (node (lf 3195149) (lf 8117360116132747804708) (lf 3195149) (lf 3195149))) (node (node (lf 119859250946194) (lf 12214730806) (lf 119859250946194) (lf 119859250946194)) (node (lf 1630279) (lf 15234433080) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 8191102047635353419796) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408207) (lf 990896377800671288) (lf 3408207) (lf 3408207))) (node (node (lf 1368103) (lf 981902372551442516) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 8117243009348296425484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 7010501420816051503126) (lf 15906676941) (lf 15906676941)) (lf 3408255))) (node (node (node (lf 598057) (lf 1106032) (lf 598057) (lf 598057)) (node (lf 3959840803) (lf 124803965452300) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297449857048) (lf 7231799294908138962958) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147481) (lf 104463940124734) (lf 8121147481) (lf 8121147481))) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 15234973752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652943790294) (lf 8560226076996030562318) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260711) (lf 8191147093527231856678) (lf 3260711) (lf 3260711))) (node (node (lf 4228128791) (lf 9371954898024021098554) (lf 4228128791) (lf 4228128791)) (node (lf 7047028805) (lf 1022425980218163268) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 882786895388966932) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 1044957166320730168) (lf 3539287) (lf 3539287))) (node (node (lf 3825541157) (lf 15301640276) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192783) (lf 720652912099065868) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 990874387568066582) (lf 7584194665) (lf 7584194665)) (lf 376837))) (node (node (node (lf 7379454317793767374980) (lf 100067101294636) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025198314593337364) (lf 882783600545136654) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 990876589947060238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089211) (lf 1044957169676255326) (lf 2089211) (lf 2089211))) (node (node (lf 83572884127876) (lf 9150611980239078457396) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325111) (lf 124805307662368) (lf 12819325111) (lf 12819325111)) (node (lf 6510288929) (lf 720660612706992148) (lf 6510288929) (lf 6510288929)) (node (lf 3424565) (lf 8117504232420335550502) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 123158993305676) (lf 270361) (lf 270361)) (node (lf 13758980291) (lf 127558583386200) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 8117459186528457113620) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424613) (lf 120952453791804) (lf 3424613) (lf 3424613))) (node (node (lf 12550774955) (lf 8486529212276024311894) (lf 12550774955) (lf 12550774955)) (node (lf 5839167571) (lf 8191147079233580695564) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 8560181045397803286550) (lf 2056437) (lf 2056437)) (lf 13691297868)))) (node (node (node (node (lf 1204363) (lf 1035945571099918422) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 126458870415456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 891789697939456012) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 999887088542007328) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 102262098051118) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 1022424877485293588) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 7010555459613533536270) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 12214501430) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 1022424878693253158) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 8191075026037589147668) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 990888681219489840) (lf 3195205) (lf 3195205))) (node (node (lf 95119098552483) (lf 1144034160575987790) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912724033677) (lf 7010429357724455305228) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 999883789738688534) (lf 1958059) (lf 1958059)) (node (lf 3391859) (lf 990900775847395398) (lf 3391859) (lf 3391859)))) (node (node (node (lf 122887) (lf 1117018060974129252) (lf 122887) (lf 122887)) (node (lf 62125695688721) (lf 1144050653250650224) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108003719927611542) (lf 7231790287708884205582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114800375) (lf 114359544709176) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 15301640238) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 1022425977131155478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 7674701296663068655630) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522845) (lf 855774093315080228) (lf 3522845) (lf 3522845))) (node (node (lf 4093911061) (lf 112162668904506) (lf 4093911061) (lf 4093911061)) (node (lf 127008023044291) (lf 124807723647036) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 792714904183635988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539279) (lf 990899676335603768) (lf 3539279) (lf 3539279))) (node (node (lf 127005875298467) (lf 1117010363385823316) (lf 127005875298467) (lf 127005875298467)) (node (lf 43435743043599) (lf 84671791038476) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 7674593214670058078230) (lf 7584211047) (lf 7584211047)) (lf 3539327))) (node (node (node (lf 1384583) (lf 16644104312) (lf 1384583) (lf 1384583)) (node (lf 12148170915) (lf 1022431474018287628) (lf 12148170915) (lf 12148170915)) (node (lf 12765696389844770185290) (lf 8117243010447808053262) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 8121032761) (lf 990899680496549956) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 8486421107193269551156) (lf 14161191059) (lf 14161191059)) (node (lf 1423171021246464044) (lf 124807858569286) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510338137) (lf 8560289127390813863950) (lf 6510338137) (lf 6510338137)) (node (lf 3506477) (lf 936839987327336486) (lf 3506477) (lf 3506477))) (node (node (lf 6375858209) (lf 1144016568390123578) (lf 6375858209) (lf 6375858209)) (node (lf 13490512069) (lf 1044959921273897028) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 990873288056471572) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293529) (lf 104459510726716) (lf 3293529) (lf 3293529))) (node (node (lf 7046897705) (lf 1144040757645852756) (lf 7046897705) (lf 7046897705)) (node (lf 101553901283135817486237712) (lf 738667308729532428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7583965233) (lf 891795194289553430) (lf 7583965233) (lf 7583965233)) (lf 100064618463286))) (node (node (node (lf 11476770955) (lf 11543412780) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 1022438071222370318) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555817045) (lf 720654009463209998) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523800639) (lf 747685504979615776) (lf 8523800639) (lf 8523800639))) (node (node (lf 1237015) (lf 1116991671688364084) (lf 1237015) (lf 1237015)) (node (lf 139650796044470) (lf 124805307891744) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025212065) (lf 84672327909396) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473719) (lf 8191345251910836518950) (lf 3473719) (lf 3473719))) (node (node (lf 15100813465) (lf 126457528238156) (lf 15100813465) (lf 15100813465)) (node (lf 14698504331) (lf 5460875833932270125068) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 8191291198819703324692) (lf 892971) (lf 892971)) (node (lf 3408231) (lf 1044956066809086012) (lf 3408231) (lf 3408231))) (node (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 76971719983116) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 8560226081394077073430) (lf 2056439) (lf 2056439)) (lf 123154362794062)))) (node (node (node (node (lf 1597587) (lf 14362001413) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 9150621013826612281444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 8560226075896518934540) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136355885383860) (lf 91269800329254) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 79174434898054) (lf 112155823800366) (lf 79174434898054) (lf 79174434898054)) (node (lf 1107986125593821334) (lf 124804502585364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001999) (lf 8560081961807954444302) (lf 53332690001999) (lf 53332690001999)) (node (lf 3514795) (lf 990879885126467616) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 9371909859828724056118) (lf 10268893333) (lf 10268893333)) (node (lf 125907571876035) (lf 1022424879364341808) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076771388835266596) (lf 7674584206371291693076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 104457765879864) (lf 3211591) (lf 3211591))) (node (node (lf 125906229436579) (lf 15301640270) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 8117234002149041668108) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 720658407778156566) (lf 1663147) (lf 1663147)) (node (lf 3539315) (lf 999913472794493008) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1171591) (lf 126452897808486) (lf 1171591) (lf 1171591)) (node (lf 11879686313) (lf 1022398488668962828) (lf 11879686313) (lf 11879686313)) (node (lf 66526426882133) (lf 8117234003248553295886) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 104463939911740) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 16643981358) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751532957909034) (lf 990874388038123542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195735) (lf 7305793436785970806798) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490079) (lf 936838887815741476) (lf 3490079) (lf 3490079))) (node (node (lf 6241624097) (lf 12482887738) (lf 6241624097) (lf 6241624097)) (node (lf 1035945575462789254) (lf 124809468690492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131407277777095) (lf 81367887446036) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 999907975236206648) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981128999046) (lf 14630469716) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465358) (lf 84671791300620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 7674638250666331865110) (lf 8523735143) (lf 8523735143)) (lf 100064618266670))) (node (node (node (lf 1384581) (lf 17046683655) (lf 1384581) (lf 1384581)) (node (lf 12282388627) (lf 1044959917515800588) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 792718206342397966) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905708437736) (lf 990906277566316624) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013756563) (lf 963869282075836468) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 120956614631516) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 6124994653782087483412) (lf 6510338081) (lf 6510338081)) (node (lf 3440943) (lf 936839987327369254) (lf 3440943) (lf 3440943))) (node (node (lf 6375858191) (lf 1117004865827618892) (lf 6375858191) (lf 6375858191)) (node (lf 15638012101) (lf 1022439174492110918) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 7674701299961603538964) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473755) (lf 107758045659196) (lf 3473755) (lf 3473755))) (node (node (lf 11879653541) (lf 1144050653250650196) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556881) (lf 8191093036038052151308) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 7674701301061115166742) (lf 974947) (lf 974947)) (lf 12214255621))) (node (node (node (lf 13624270987) (lf 126455380754476) (lf 13624270987) (lf 13624270987)) (node (lf 1098977826827436180) (lf 1022399588717477908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869909) (lf 8117288046444081840142) (lf 6241869909) (lf 6241869909)) (node (lf 140203773386943) (lf 999887084515164192) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782161559) (lf 9372062981116543303732) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752126112) (lf 1044959918857977888) (lf 12752126112) (lf 12752126112)) (node (lf 1013431976714698912) (lf 84672328171540) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227961) (lf 999895880608186416) (lf 3227961) (lf 3227961))) (node (node (lf 2885984291) (lf 9372062994310682837068) (lf 2885984291) (lf 2885984291)) (node (lf 51132727140421) (lf 639588116658765836) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 1044916484390453268) (lf 909355) (lf 909355)) (node (lf 3539303) (lf 8117504245614475083838) (lf 3539303) (lf 3539303))) (node (node (lf 33538393350157) (lf 139652339056726) (lf 33538393350157) (lf 33538393350157)) (node (lf 981902380672499858) (lf 936825693676208140) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 8191345243114743496726) (lf 2056419) (lf 2056419)) (lf 1089614))))) (node (node (node (node (node (lf 1204357) (lf 9060614228) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 14630649946) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132995510293) (lf 7305766414088694906892) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 87971265478688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 819754091852234798) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 1022408384810631188) (lf 34638441930775) (lf 34638441930775)) (node (lf 6241820749) (lf 8191093037137563779086) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 999887084515196960) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253401) (lf 963870381587415094) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 1022425978070679588) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 720657307998093332) (lf 843875) (lf 843875)) (node (lf 3440955) (lf 999895880608219184) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 1026938369496236110) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 8117206980551277395980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958125) (lf 84672462159894) (lf 1958125) (lf 1958125)) (node (lf 3539307) (lf 8117459212916736180292) (lf 3539307) (lf 3539307)))) (node (node (node (lf 172037) (lf 14630469639) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169894) (lf 9372063007504822370404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976631447) (lf 693635716005134350) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 96767358500912) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 139646433083438) (lf 2214731791) (lf 2214731791)) (node (lf 66524279136309) (lf 1044959918052671508) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 990869989521555470) (lf 8523620447) (lf 8523620447)) (node (lf 3260681) (lf 792723698129174564) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868939) (lf 125356540198966) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026930679425286276) (lf 15234203704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 7010510426915794632724) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440973) (lf 127550328635448) (lf 3440973) (lf 3440973))) (node (node (lf 8412526037914533249156) (lf 16643981390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 675616913946230796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 8560009908611962896406) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 1044957166320730200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 917509) (lf 598033) (lf 598033)) (node (lf 3959857203) (lf 1022408384273760268) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 675618013189423118) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577650871) (lf 122056126218300) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879587985) (lf 819754093865517108) (lf 11879587985) (lf 11879587985)) (node (lf 1126004372998078618) (lf 124805308432416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621479638) (lf 936826793724870670) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260709) (lf 8191210142822503530532) (lf 3260709) (lf 3260709))) (node (node (lf 1279072875734892564) (lf 117660227125306) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 5973286983) (lf 124807321157694) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 990873288056438804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 127550328864824) (lf 3424599) (lf 3424599))) (node (node (lf 3825541159) (lf 1035953265466703956) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 7010483400919983849484) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 82467399073814) (lf 7449731119) (lf 7449731119)) (lf 117656804573230))) (node (node (node (lf 1384601) (lf 8264952087519248678956) (lf 1384601) (lf 1384601)) (node (lf 33538930286613) (lf 1022408384407977998) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610245001371) (lf 891797398144729102) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 127553684439128) (lf 1040507) (lf 1040507))) (node (node (lf 5704687637) (lf 123157382692916) (lf 5704687637) (lf 5704687637)) (node (lf 69823216672815) (lf 1022408385615937568) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321697) (lf 7674521155976508391444) (lf 6510321697) (lf 6510321697)) (node (lf 3244337) (lf 855775194571587622) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613844475918) (lf 8486466156383682871372) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 6107537483) (lf 1044959922079203408) (lf 6107537483) (lf 6107537483)) (node (lf 1117020816129425608) (lf 8117450179329202356244) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3514795) (lf 114355115524156) (lf 3514795) (lf 3514795))) (node (node (lf 3959791659) (lf 8486511197877514797142) (lf 3959791659) (lf 3959791659)) (node (lf 123159329702032) (lf 7674638245168773726220) (lf 123159329702032) (lf 123159329702032)) (node (lf 679987) (lf 8117450180428713984022) (lf 679987) (lf 679987)) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 981902375571374166) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1026943867859796064) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 8191210129628363997196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131061) (lf 936836693758705696) (lf 8121131061) (lf 8121131061))) (node (node (lf 7527046280383705464964) (lf 1008906378532012078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855638) (lf 124804502355988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832845004) (lf 7305658328797149446158) (lf 14832845004) (lf 14832845004)) (node (lf 8121098337) (lf 8117450185926272122912) (lf 8121098337) (lf 8121098337))) (node (node (lf 5972893719) (lf 1026920777310175286) (lf 5972893719) (lf 5972893719)) (node (lf 55531042021443) (lf 124805710282790) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 7305631310497920057364) (lf 1859779) (lf 1859779)) (node (lf 3244349) (lf 8117459201921619902512) (lf 3244349) (lf 3244349))) (node (node (lf 55528894341157) (lf 1144031961552699470) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 6051198665889813790732) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 936833394955386902) (lf 1958115) (lf 1958115)) (node (lf 3482023) (lf 8191291225207982391364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 15033491552) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 9372063008604333998182) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 666610813934665742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 999895884635029552) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 14630469678) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 124804636540950) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451407) (lf 78071231643662) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 8191147092427720228900) (lf 3195157) (lf 3195157))) (node (node (lf 119859250946186) (lf 136351656640566) (lf 119859250946186) (lf 119859250946186)) (node (lf 56630687948871) (lf 127558583386168) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 792714902036152340) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440975) (lf 999903577189630008) (lf 3440975) (lf 3440975))) (node (node (lf 56628540203047) (lf 1026938369496236116) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784583) (lf 8191029985643268849676) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 747680005273993238) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 79791760605869320014184452) (lf 16643981317) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959840787) (lf 124803965485068) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 7305586271203111387150) (lf 1794139) (lf 1794139)) (node (lf 8121147449) (lf 990896381961666622) (lf 8121147449) (lf 8121147449))) (node (node (lf 10134659219) (lf 9371765743541136310324) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 15234973756) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 990869989521817614) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8560081975002093977638) (lf 3375405) (lf 3375405))) (node (node (lf 6375612439) (lf 125356808634426) (lf 6375612439) (lf 6375612439)) (node (lf 5973352521) (lf 1022431477776384068) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 891794094777925652) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178841) (lf 882809985133166652) (lf 3178841) (lf 3178841))) (node (node (lf 7046766629) (lf 126451354222676) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434513) (lf 8117288045344570212364) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 999881586957025302) (lf 62129722499121) (lf 62129722499121)) (lf 1089582))) (node (node (node (lf 1006739467) (lf 102266124582956) (lf 1006739467) (lf 1006739467)) (node (lf 93091568007182266614972436) (lf 1022425976594284558) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224362949183415074970) (lf 999883789201817614) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 738678303577374752) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 1035926877858742324) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325179) (lf 1022424878290599968) (lf 17114325179) (lf 17114325179)) (node (lf 6510223393) (lf 738675011216506900) (lf 6510223393) (lf 6510223393)) (node (lf 3506485) (lf 8191291208715307974694) (lf 3506485) (lf 3506485))) (node (node (lf 270353) (lf 125358016593996) (lf 270353) (lf 270353)) (node (lf 14698520779) (lf 1022439175968505948) (lf 14698520779) (lf 14698520779)) (node (lf 1117020816129196200) (lf 8191246162823429537812) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457381) (lf 122052099637308) (lf 3457381) (lf 3457381))) (node (node (lf 11611234443) (lf 9150611998930776129622) (lf 11611234443) (lf 11611234443)) (node (lf 6107603027) (lf 8560081960708442816524) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 936831191771381782) (lf 2007267) (lf 2007267)) (lf 13691314252)))) (node (node (node (node (lf 1335435) (lf 117656804786262) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 15033303136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 8117459182130410602508) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 1044923084815794208) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 1116994970222805038) (lf 3154255887) (lf 3154255887)) (node (lf 855784546461073558) (lf 1022425976996937748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690034767) (lf 7674638246268285353998) (lf 53332690034767) (lf 53332690034767)) (node (lf 3416479) (lf 936836689329520672) (lf 3416479) (lf 3416479))) (node (node (lf 3825475609) (lf 1144014369366638646) (lf 3825475609) (lf 3825475609)) (node (lf 97926090784102505085681668) (lf 124805710544934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 6493992585651732906004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260741) (lf 999895880608448560) (lf 3260741) (lf 3260741))) (node (node (lf 99517145063587) (lf 15033172046) (lf 99517145063587) (lf 99517145063587)) (node (lf 130306960662733) (lf 7231790286609372577804) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859787) (lf 1044919786012475414) (lf 1859787) (lf 1859787)) (node (lf 3424627) (lf 999907975236354118) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 15301640197) (lf 188423) (lf 188423)) (node (lf 11215841098488869093392) (lf 17046683760) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568553853078) (lf 7305577264003856629774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 10335486008) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 15435874350) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751533025091634) (lf 1022431474689376278) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376054863) (lf 8117423154432903200782) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 936838887815708708) (lf 3408159) (lf 3408159))) (node (node (lf 6241394709) (lf 102260219166778) (lf 6241394709) (lf 6241394709)) (node (lf 963880284776317062) (lf 124808529051708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 8117360107336654782484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 1044942872669356088) (lf 3244369) (lf 3244369))) (node (node (lf 819747502366670982) (lf 14362001492) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 52232104501263) (lf 84671791071244) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 747680007421476886) (lf 8523751535) (lf 8523751535)) (lf 3309953))) (node (node (node (lf 1646727) (lf 1144050653854679160) (lf 1646727) (lf 1646727)) (node (lf 12148170899) (lf 124803965714444) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388745191374922) (lf 8191029986742780477454) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8120901689) (lf 990900780008177734) (lf 8120901689) (lf 8120901689))) (node (node (lf 10403111059) (lf 112162266251316) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 124808529657936) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 693636815919431700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 990883183661088806) (lf 3522861) (lf 3522861))) (node (node (lf 4228046863) (lf 136351925076026) (lf 4228046863) (lf 4228046863)) (node (lf 14027399367) (lf 1022431477910601798) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 999880487445430292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359067) (lf 990896377800671292) (lf 3359067) (lf 3359067))) (node (node (lf 11342766245) (lf 136347495825492) (lf 11342766245) (lf 11342766245)) (node (lf 101553901350691461298454544) (lf 7010501415318493364236) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111225344864161882050265136) (lf 82469278154774) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 100064618512438))) (node (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 99517749035156) (lf 1022439170734014478) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332555817037) (lf 720654009731645454) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523604031) (lf 8191147090228696973344) (lf 8523604031) (lf 8523604031))) (node (node (lf 5838675991) (lf 12080513076) (lf 5838675991) (lf 5838675991)) (node (lf 12819243169) (lf 87969185333280) (lf 12819243169) (lf 12819243169)) (node (lf 123710025113761) (lf 84672327942164) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506487) (lf 8560280133385698639910) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 1117004865827897420) (lf 15100813457) (lf 15100813457)) (node (lf 981896882577490058) (lf 693632417335984140) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909411) (lf 8560226080294565445652) (lf 909411) (lf 909411)) (node (lf 3424615) (lf 8191237178713918963774) (lf 3424615) (lf 3424615))) (node (node (lf 26941055131685) (lf 1117010363386036310) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 990868890009927692) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 990874387568328726) (lf 2023651) (lf 2023651)) (lf 8926396494)))) (node (node (node (node (lf 1597603) (lf 14362386518) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 126459138850916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 990868890010189836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 91269800362022) (lf 2023543) (lf 2023543))) (node (node (lf 9664848006) (lf 981896874993221678) (lf 9664848006) (lf 9664848006)) (node (lf 1107989974220062870) (lf 81372115566612) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701911) (lf 78069352562702) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 999887084515426336) (lf 3547567) (lf 3547567))) (node (node (lf 10805780631) (lf 119858981978166) (lf 10805780631) (lf 10805780631)) (node (lf 125907840311491) (lf 1022431476434206768) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 738671708655091732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 114354578489400) (lf 3227975) (lf 3227975))) (node (node (lf 99517413531813) (lf 126451354222670) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886822541) (lf 8191020978444014092300) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 7674566193072293806102) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3252619) (lf 8560280156475442823248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 1117019160485757030) (lf 1237127) (lf 1237127)) (node (lf 11879686289) (lf 1022399588180606988) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 8191020979543525720078) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 107762474844220) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940559) (lf 1144050653250650158) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276699) (lf 1022438071759241238) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 7674728318260832927758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522847) (lf 90165859549220) (lf 3522847) (lf 3522847))) (node (node (lf 4093812749) (lf 963872580610719802) (lf 4093812749) (lf 4093812749)) (node (lf 1035945575395639430) (lf 127558583386172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777063) (lf 855765297222058004) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 990906273405468728) (lf 3424597) (lf 3424597))) (node (node (lf 1035927981061849222) (lf 1026943867054456916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929432590) (lf 990876589812842508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927759) (lf 792716003695263766) (lf 7449927759) (lf 7449927759)) (lf 112159112134702))) (node (node (node (lf 1646725) (lf 17046757502) (lf 1646725) (lf 1646725)) (node (lf 12550824099) (lf 666610816820346894) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 84671925256206) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712122612) (lf 999913476821074000) (lf 16712122612) (lf 16712122612))) (node (node (lf 14161240211) (lf 12080283700) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 124809334964316) (lf 4228341807) (lf 4228341807)) (node (lf 6510321753) (lf 675621311724306452) (lf 6510321753) (lf 6510321753)) (node (lf 3457327) (lf 990883183661121574) (lf 3457327) (lf 3457327))) (node (node (lf 1288063580436086798) (lf 13690847308) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 15638077641) (lf 1044959921408114758) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 855765298966937620) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490139) (lf 990899676335603772) (lf 3490139) (lf 3490139))) (node (node (lf 15637749925) (lf 17046683732) (lf 15637749925) (lf 15637749925)) (node (lf 123159329734856) (lf 7010510422517748121612) (lf 123159329734856) (lf 123159329734856)) (node (lf 974931) (lf 855766398478565398) (lf 974931) (lf 974931)) (lf 12214902838))) (node (node (node (lf 11476885643) (lf 11543642156) (lf 11476885643) (lf 11476885643)) (node (lf 1098977826827436180) (lf 124804905730068) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869901) (lf 8191075022739054264334) (lf 6241869901) (lf 6241869901)) (node (lf 1148555360443678942) (lf 855771894291857440) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 819738705199775878) (lf 139650057355316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12752126112) (lf 1022408385884373028) (lf 12752126112) (lf 12752126112)) (node (lf 123709958095008) (lf 990876590349713428) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277113) (lf 855780690384879664) (lf 3277113) (lf 3277113))) (node (node (lf 11208532131) (lf 139651667968076) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 639588116927201292) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 8191345242015231868948) (lf 811083) (lf 811083)) (node (lf 3359083) (lf 990896377800884286) (lf 3359083) (lf 3359083))) (node (node (lf 59927477755949) (lf 123159932829786) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933972369477) (lf 76971720015884) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 8560280124589605617686) (lf 2056403) (lf 2056403)) (lf 1105998))))))
set_option maxRecDepth 524288 in
private def p27744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ba833c03d2169413e337904ea05301048144fb580663ed234ac2eb09724292001c6950005026e05b834520cd01f604d807b00fa167a85bc45f02590c2619d850f0612181a7b3c59903e607c43038e8387ea0fdc0104e819ece3a042748e829ecf13bc2768f669f5f16f429b47338cce170c1de86791f5e1cca85ac0bf216142ce1838338a16301f404e50af8cd219ac4a450ad897612e44c650ab8b52063c10150a9894e12cc4ff50a78cd2199c50550a58b8218a433c44a38a0a141c50f449fa14a128c24f898ca14b265c25a89e8a14703f414e46658c72425421946638cc617ac3325097a12e259423e896aa14304cc5df509fa136006c06b81b90541356e6198d5d0762356a84ecd75187e0ec46b7509b807e01041505099801a003c0955097890e11fc4de47038a0e170431881af0a6d1a863508702a12b17c432f4eb3835e3b6a752ceb31b560a2475246d38f1e1b4a849c5f30cb93eee0f48fbaa12308bc11347318f1e1cc2847ce07211b04cc5db508b81f2207a844c66b03d20b6415a50878dbe1c22393c7270bd1405e2e08631035e405c11546d98f561b62842c5ef0bee1972841c1c3163542061768298a0ff0bb414d507d8c7619723b7c78f0edd41ae2de85348d4b1e7c352804ea0cf0f5c4f0d067009d1e56027906b03211abe3d387950bd112ae20c87f089531e9435744958952125424b8499131d12a62558999095227aa255c4ab095e26124c8c991096a278223bd07d08ee25b423d89c288ef11d423b8964a0fb27fc240c96b090226f211cc239055a1bf4373507b813226aa83cc2d9118141de47284af11b541d6123824911991bce3d086f2a0e7184c3cbc7a10f2e17a2838d065141626ac25489fca0df1de4384441d8c5e107480685348d5b1e943565065a0de12ac832506f93c612d44c9506d819201b239dc73b081541ae36186a2a0d31134353c04f0d4e1d4a833d0670d491d463a890678f3e1cda362c79f0d8904be3378671025b04bc00a812ca0cb12bc4c6506385721ae422c50618396064282fd04f08de167c1fd83f903de07ac010505d84c2097c1b847478cd2092415e84530d731c343898760884341741df84e909de10840b387470f421ae282ec72f0e621e843c787470d7610842768166a0b719b431e85c90d014136319904ca0b31e843a3503da07a1a0282bc7670e654156389870ca0a71bd43bcc78f0ef1403e283900ea0a302f404e504f8b2e1804237504d81f20a42825c32f0a694126338825905da0b32823c35d00d941163388fab05963eb412f82612049410e353804e9f5719c42ce81f103e63eaa37ec79f0df941063aa87018ec61c0281fc3f1083d1a8635086cea07b17ec16247838f061612810c6710c0a097c130902108e140ee338846b0c0a0b32818d0310e8d1d5e3d587569f9b19c409383751f9a40e633881f3024e0b2a81bc065206b01a40bc4765813232e234ec69d0ec940ce06b8104886f10ec20f4431886e17e421850318f421eba29cc5070a7140be31f867ea05b303c09f8f58a057076c0eb8528a053143428881b88eff1a843bf85848dab1cac3b386d48ebf1a743af50278f4e1d62812c3752041408e040812520430dcc010437186e20db401043e587ca1d6280fc01d025540762a78536a0371ddc3d750198a1e144401047298f1e1ca2382c5a5078e0d9404283868dc716c47f3469b87de11ec22846978a1616bc7f343b58a0e1c1438486970d361b6c3ba8783045a14e41da85848d3f1a7c37150178a6e405636e87778f421dda809c1e9044d40460f28231044d16462ca859105891e063c08584a01f0cbc29c500d8ef21e3c3a4500b8b0a1d743c78782a01307a412482bc8e470e1c39187568f531ea4391c7ab0e453c6e2ea85d11e351b7e3c786dea00f199c0f482e1045a19e4802c6df0f1e1ec2801c0a1013e00540308100836f01040db5001855a013c37f86a78f121a9a7ffc30506713ff6020853f03710a0601881d702fe069a13bc2770be60a027fdc04103b206da7fcc3f308d5034e06a80d30c0d3fde12982c49feb03fc32381009fe7094414d4ff1805e18640794fef8bf618142174fed82fe06940d1861b04f53fae7f3859f0cde04c27f4c1d903ae085a2b4c569067a0d541ab83a29fcf19c40f6859e81d703440754fe583a20aa2214c4670b3d109621484250c0d3f8e1ab83e69fc3010c1ac806c9fbf022c04685b1042d022e016808a8d871e943614fdd808207640de471b8f461c6a7edc3db00d93f6615e81691faf1c143d386b69fab0b7c04c81648413063c16982089fa7199c31682e90cf11db61af806c8e4f1e5c3d087068d33033c07841e78cce0b8c0f38fbf0cf1082624383150c220214282851d0eda1a6436887270412160c1c447858e56161434e87849fa30fcc337847106e60ce27e7c7ab0e050f9634b87ac87bf0f7c03283e49f9b18142384fa99f5211c27e5c67103da0b22104c5ab04113f26129827e8a4f142c2934fc78c8e181a7e2c66f06de11ba0f3c66705c60b440f382b89f8703e40b14fc1863e00827dfc7ad1f7b1e9c3824209810a08227ddc24705693ee61ae856e9f6f16143d687818f4e1e027dac30506aa185c1934fb38cd20ae27d8c7ab0f513ebe34e87b29f5b11bc30282ca9f5711bc7d4c3f907f600822b4c307067d159e2b3806b0ad1) (q (ReplayFast.packedGroup 6 0x45a631a8682a2cf01c4010514f85de453c342516583d244e28b1c6370a9545862de91430f5e3f4a8afc63722a145668ac8a06a2bb18e48a85159a2b211cc4968a3721ef26948ad836921ee1eb251ac62d0c4e28d2451cfd322b61714451515b8b863f4a8acc48b08e624b42608a0713f2269407c863307e20da4228875b0de64164211832d065e28ac31e905b0b92152c16b82ef035a254c1248290a2af18d48a8515581f2107e21e841ea2a710f420451518c32197a8a7c5951fed453607c832f0845452e08e80fea293094c16551478d1628ca8a2c1a10a51414e31881af0e06414c14651438a0e18c43cb514184a60b1a89fc2db12a940f62e3903ca27b07cc164513b81f2377a89cc0990b8e08a289bc24920994406880841ea26b03e4319843787da10da899c59d043544c61b480990b8e0ef244ac2e505b62252897c1650d7e1d82896c8f7059e254a895c3f103d21d1a894c06300ce05e2893c5eb0be61644340512591ee0b4c43f512384a609ea890cdf90296334288fc11f01fd44760d0911b8b5e14ba88cc5ad064d445e0f682c493c3094c30343d593c20f5288ac07b0141444e0f68ff6a22301d404550cd86de4332887c47f08a9441631b9104a21b18f42e4867ea06318543cb4737a062107a389c7130e6d442e3b78516a20b156c88251098ebe114a882c5450a92161c8159104a20f060c0d15105836e05fc2945103860a0cda880c74b0f2543fe2e4863d0a9615140ed8570a1fb076c0db4ff581ae3fd287dc3590cb543e62d683210a4d43de8138454a1eb007419c50f383da0b2a878c36907e21d643ba50efa0b21d6a374c6e90d5143b6171870d217543ae70684191c2143a603c80a0a1cf034c07750e58aa241ae2d3906a9e9b195c3298f4c9f4f3e9c7a24e67834209e271bce370caa399a871c61904f5420631c80670cc6420432f50e180f2414286fc0790139437606b8128a1b718d433f50d98a9a198a86bc2470579435628b840921a71d0c3b850d1817e027a867c7310eb93e9e32a8fa6a19b122423450cb83a24002864c1e10ad5431e1f790c586d21142861c23f047a01b2860c7390eb542fe19c90bd803a03fa852c4332147035c07f50a18d521ba411d509f886210bc1fb80fea12b12f41f98468a11b0784840c6170ad541ae18a8516a0c7031c0bc506183d20af282fc1e10add412e05e809ea07b07943b15017860a0cea34dc3670d3510862528420876b171c1da409b8076026a808c66f20bd402633590629fb319ac7ec407d807a01f212ec25d213d1076283841c8e8f0b6c3a34fa98cde3ea27f6c0311fd93f7e0168fdea00f141c80b50038c5e412a7e8c66d20793eee2e290068ad3010c2b44faf80863f427d6c6711f591a5633386948f6f141c7d747ab8cce42923d3c63921451e962fc90948f4704dc85047a1826a42323cfc66b1f751e76283906a8f370964840478f8c7210d23c6c02920c11e262dd90108f0700fc801477383da3fa23b5c2d920111a6e334869a857319ac15c45178a0a145a29ac5070a69064e0148192832300a40c8431980560c6218bc02b062d0c6e015831a810f009404340e9804e03a20d9c039036506c601c81b0866700ec199433180760cc229bc5070a6d1c963d387248e7b1e9c39e47678f4e1daa355c7ab0d551c863d587728e2f1e2438b46cd8f121b32363c7890d8d1c7e3c487208e271e7c38f46f98e261be236bc7130dad1afe38986be8d6b1c4c35a474b8ece1d2a3a1c7670e851cae3b3872a8d7b1d9c35e46b38ece1aca3b1c78f0f051cfe3c7878c8ddb1e8437647398f421cfa388c7110e711ba63b186e88d931d8c36447998ec61eda38ac7a50e29000e3d180028d971e8c36545e98f3a17a23c9c79b0bd11e1e3cc85e88d571e4c2f445858f0e1612027c6ab009d1aa6354804e8d471a8c027470d8e1a1c4c3da8678a03b16d4283901ca17712cc17182b70bce199c15c85830bc215f433c90b98f5a1d663d3875908b10ad633582b4857b19ac15e42b78cd60ada15dc66b057519e6333867888ab19a422a44598cd21162228c66908a1114e334845288af19a422b45198a0a146228dc5050a351476282851c841316ac10450b3808642ca858c03d2161414601e9050a05f19b48174ff5807e3fd27fec1d91ff942d60eb81b6a057142c8154fff80863ffa819c03f20653fe63378ff89fef19c47fb40eb805e03aa0dcc041037106ee02081ba837f01040df433b80860cea19fc043067d0ce60218338866f010c19b433d80860cf2341c66d0d051a0633686808d0b19b4342467f8cda19fa343c66d0d0d06f602081bc834b00c40d2446d8cde11b2235c66f08d50b3633882cc88e319bc23844698cde11a2237c66f08dd02460168090811b00b404641898a220622185c50f061503c601780f081db00bc07640a1807a02822a5c50d0a951a660178698820300fc0804105807e0412081c03f0205027e01e809e813b00f404e408f805a023a049c02d012503be01780ee81ff00fc07f40f3805e03ca294c50b0a5114b6285852c8a9314342a445478a1a151a2a2c50d0a89068e01881a2835700c40d541a78062069a0d4c03103510c960198324864700cc191432980660ca2193c033064d0cae019832a858b19c416242c78ce20b1a164c67105910b2e33882ca8a57142c295452f8a16) (ReplayFast.packedGroup 6 0xce421a526fa4de194c32a8b2ca4df2cbc32b8b6c89cb49bc27584e516d149be5b184e116c149b6936926ea4f3160c22b52778a16144493ac1df034d43562d3831521a949ce577840515e949c6285850f064d49be57984e915e949b627684ef16c10e4e1c9835b064949ae1448aaaa4b300bc92c526996162a9c1348b2ea4cf0d6c193526586b603141ca83e8a4c71eb47de82b6a4c31ba411b525f96ce175459250fb818a0f824c8c5f70bde43ea24ac673092a2642561cb5d16d61064561525d83b206e204dc3b10135496e5718b71026e04ec5538a5d24b303440399018a4af01a4033856aa4ab1d8482a82b6a4a70d7c928c0cb07cd451630d91448d4f1a9c223471f8e3e1d4a927c5af0a4d493618283268637111c18d87178e2e1d4a925c17f0345492612f81f1058943f62a590fd0a89491e29781df0a4d49162d8821ca3fb049c89e460b8c1647f2921cc031d8607ec78352418176437a91fc36f091211b2810c605204148f62ce81f103e63ea291dc3f108b148e618a9212a46f03fc21852358c760a6a801c507200548ce08f8100a463181422d84651f560b32917c2ef0d0148b631f8682a457130c343522985de1a0a913c2ef22d140862388375204148961f9842ea44706648ff522188ca411290fc5af0435487625e8ff8a43706e414c46e5897a4332356c6ad0dc948663bf86cea42f130488652158ede1d72909c517070a48463958770a41f12fc33f520d83be06aa905c35d06554826197841ca40f0944303520583be15aa7e1c2e91f85480e2fd8278a40312f421751ff84a609e28fec5570a2d45162d79144a2ff19c48bf51fb8e0606bc3be86f9052147e600d801501f63a0a8fbc0d323dd47d606d80d90c0d47ce2c38593074d458e2b591630ae10eb61d6858b07490e861d083910b3d47c612f81f1059547be09080eca3db16bc29451eb8b1a16741d451e986b2150c19c51e786b20cf28f2c5870b260ea24f9c54f13e50e363208682853f0e341cd859e852f0a7c2fd8296a3c70e540628019011947863bc8786a3bf037430341838306069a13ac1df0036034c13a91dd8a46069a8edc5250ae1476606880ec9cff342c09f8e7ea3af149419351d580e60232365c07f025506ce0d986cb0d8126ce4da89b90d1226ca80bc305202e156c19351d380e202e404e51d18c0617dc14e51cf83ba069a8e6c63b0531411e0199046a397149419551c987e610ca8e3c3f107da26f28e2c34f16cd470e5ac8b170a662db28e0c41716c93a0e7418432a37717ec3028432a02f0d5480b51b982f606428d3c20f0349451e16f81e91faa3f5c15c4fc78c723f1a7f3c32d08453f1e33882530c320b2c2cc86068d3b19c412c8fc684771ebc8d841678476117c8d38167097a1a72451c3b108451a7651b89a513f246a449688b905d2456c07c84f181321ecc21bc6bd02d106a613082ca82cf08ec22f91c102ce285c4fc862b235224b445c91b10f5e416407c843713b1059e0b38171142d059e50b91c1228e470411d845f08b611748d38639235224b445187b30d7a1ec439882e908e612444d288b913b2170c04c816701ea06a434e84f08353213442486390ce20b2c81c916d03da07c405086190c2e21fc89288f7144606a48dd44f1909a2124301825304c2097c47b861501ce46e489285b11fce13c42e5469d89d210d419683be89e316c43d9869d0f5e1ce4278841107860c341d3808900420cd418551c1a34e28da8dfc0c1012546f608f8102a377063c64151b981ce03c46188d09236f02ec04f51b580e604aa8d9c079025508ee11d8a06a3630bac8d7c5c50cf146b6073826ca34f08ec8d384bf140d46ae17791a2a34f0bbc8d3845f2345469e8d384c4a353096417682c6a34f130c24551a587da45528d1c2c7059217ec2ca8680a343096417982c6a303169c8c0438986ce0e228cfc0e7081d467606f83fd003204aa8cdcf670589466631d9150a32f035c080425d84ba06e400b812aa32b0914147519383ca44e2139c18b04e5464603080eca31b0b3c85d518784b20bb41625179831e184c28c50f7848a1e5a11dc23b21ed45662c182bca1ef11cc8bc4fb385da0bea11dc44f1f66132426684f521ee254c4258847134a08ec45c50f7889e43dc3239159146e0bac45c515985da1d7436f8a37134a170c3cd81ad05fe22e4117809904553ece8c38283089e456211dc76120aa462c2f282df03d23ecc35f875d0e621b7c3348369047644e40ff903ca30f24b432082f10d0216cc82d918708e645e43ae87610d7e41548c68952a31f188c3cb518d8e621b7c334884b108e22e451589a505be07a42838369013208ec7d9876303fe08a212dc25b0371462e16f9060a313094413c423b85be07a41b485c7013244c47ea83c1227205a411680b5068a071411d810b0dd1461e49682f30c821a042ca892d230b0964162518387de114a8c0c3150a3945fe1298f671fed45f61968434a2f70da42e383c0a1ef43dc4968a0712a619a423988b90ed61c2c3af917988aa0da44d250f7925a45648bc8a37140e11cc87b517985de1a0c34288b90bf6165417282cd0ecb43a43b289a4a2ef06bc82651758df217a28b9c09906ca08b48b8c69f0b0945be37386fd055d399e30d8e668e7b1cf43d6516d9ece0b2a2c8c6830d0a17ec2c851058c2e44128b5c57f08a1))) (q (q (ReplayFast.packedGroup 6 0x4c16062839923a9475e0d2801f23ad31260a98c488edb07843b65303810201fc2cf53018196078412052c9818a4b22815d02b03714bae12a8020974f2e9c0a08ce0a0db3ea409280208e2f047c83643178e2e0c5a4f0c67113c10e161b28384a56318e43d2842ea02f143c28686010bee10bc808c357067111962dd8228874b11941d289c29adf11b423783f309951486668841919890e96232904308e64c044ff83a508d20fcc4f48521096e265a290c465260211cc82189ff01aa0e9423485f10c0a14841f992b113d240dc6bd8ceb080210f420c8d69143235bc80b92ea8a43039c13d88e6874b11cc2329301208627fc243896d074a1484808510385d643fe04c8c32a023286c7ccca190f1f1a2450b4521943220bc416903722524bf44f4843d206a1e3c2909103066e4c1c1d18019260914862e4863d0a1a19bc2a590ff0a8a16b41d183a90b3e0c7c29080c100ea022c0c2901123be00823c7ca17132e27a450c8a15067a15bc19785551f310e9623984652602410c4ff80d5074a455c45988e7132e02640738a17206e44a481a86350cc6197c2f8861708de15ac874905b18720bdc2ea8c2c874b119482189ff090e25b4417882d260211cc1d2878f09953f0e9818fc2a613094c87153038d7e1ed47e952ef8cde0e6c039904f25711e3e08f80610cde0fcc31c878f08de4bbc81a9309024a049c9818c94a5df018400c8305206a325697783a2874b286c4179037225205e438e83a50176032406383a9260e00741fc92fb142e16c443d8997099618e421a80ff05da3254459530d85de449a985c25905da445a1d2d037225205e438e80c907494ac608f92b102020fec23443a5874a44641d45309a61201940609306a61305e403483390a1a4c1c039808b025216c48ef8fb507454c1e1d283a90b5a4932982c5b125a14c0e80c8fb5060a181c12f8020a603410c24389ff06de25b2232c48308c941fe12c907ea5db4bb40b252ff8a1e142c0348326a563047c958919708dd4bf61f984c308d14bb635e87b281ab048407691d901aa11ba232d04308e605ac4de848512ca0dbc23292ed05ae0bc41778915128622ac33582490ed61c1c38586f30d7a4bf4234910d07e6274c8bb89b6a5fb124c7ea8982a5f7006400e83f9025211ba64ac09905d608c464a52f98be60a6a978c2cf056d4bb697689de88cb11cc82189bd090a25941b7846508de137c4c189d9206a0f3497852f781824bd6039808aa5e3260c87488ab0132331a232d043137a12144b2836f101a202c23983f3136e4bc44ef898313b20f3497a84652462250c81a8e4b05be22aa81ac0c9206a0f9a97ac983094211b48b489db21d222ac21f92f381323342978c3f907f612144b2836f101a202c23992f1246211b4093924900414bc61f989b7094219bc30085f90be247dc4a182e325e2137c72652f187f604a40398465181e05046b1504388f2410a7cbccd11f3a0ec47cb52ef8b62022c1d652ed8d1a2762975c5f90be2196a974c18f1d51107619785510839410e23e89c28ea7410c3a9844a91c3196413488e0a3bf037c8ef52e7814a2f82972c29f01194b8e27b8178a537031494d52e186be16bc2b852df84d20aba10fc0150139085610a858d043d0c6e22f848a809b00540454049809a012418d47178e2e111a96ec35906714b6e1ae8326a5b30d6419d52d78346493c0d343d98ba20f6296ac359066d4b4e060808ca5a3030404552cf860a0d5419152cd868a0cc2965c1c7055902e603880b901194b261ca808ca58f033c08052c583be3f82961c0731fbd4aee95d80eca583034c07652bf81920f8295ec6af0eea14e295dcff101a54ae603a80770b3d41062269041055d475e1ae91d6a497075c92552b78172022a38ec02d018201b238ac7150e39476e1ae91daa56b13d40bc42a98d521c0415452b3803e069a958c42701b60402957c35522051db6065876ca55b06e400b809c8f431e845c552ab959e04e452052a9842e0874061808ca53310645624fe98a321d9e3b38774964f3fa40dc44d796da135c5b94a8f95b613ac56b49c78b32271a546ca8f16022c9c1358a8ca507029c53849c7843a4a8410d49779502045457a49738aaa271a4b8c50d12e24a0c18a89770a9e25ca4b8c5570aa225c418a89ce91db142c28688e911da15544755083a532420c58552a784d646e2952c11902222a72951c07101394a862858511239d27de05b80a914e127ce285850d13ee27cc4f748f5823a033c07648f191ea23c294fc289118d2a3e94f8a8f04ca2a0a94fc26704d22c0a94ecb1104ce2a1a94dc39901194a660e781c915fd1e560bd8794a52f2b3c09a8a7ea52b02b405a8a54a5270e74194528f935e26d2527d28f149e04cc547528f826a4a3a948d27f01d94a3e09c8a3ca51b4a3459281c516354a360e981c91619136e26d8af515f6134c57944db89b62d8426b8b6489b713ac26d8b6aa5172a742758a98a5132a5c20c8a7ca50f1d8c38482ba954b10145524a91952210145a05285824203ca359c2b7028e1acc38552838a1614344eb89cb9396153c4e84a1381a203c247ac54f11e9283e075805324b128365078a0d0aae284a507c5510aaa283a940cfcf0dd549fe00a808ca4fb145457750a1816642824d8c03b006e2ad24d7c50b0a1a26c42a889aea4f717dc300850d0a1e) (ReplayFast.packedGroup 6 0xbc4340868320b6285c2d98493142a15544cb900b275627a41f6843d2411402e178905b142a141c3208681132e16cc50b88b313fe19a41b4939b12964c2c43d81e50b4a4ebc8058da6a73727fc32082f1132e416c50a8a172786094414c93af035a4e6c6d353c385624f0a9e5c0e304ed4e3e1b4938e898b19042628682a66f165410d502ba22609647f68ff70bd6191492482c7266e163413d902b11ea0a5a9e4c31f06153fb698582591fe60a6447a8feca78f026461f53c5848e07a415d53c3a15e18344ff894b11ce265c50a83ef048e4d8c8c7875aa783031c9dfc1d904814ef68059362a777023410a53b98b264ec29dbc63f0c0d4e4e12490ed07da4e4c3a253b587da4ece8a18706a7630fcc2618470a4574bf42c993a484ff00c4017827e8d8318fc915424f8bf61a1a126c64322d9000e127824d00061b040c8516ba04e45aa9c9c66b1f7a4e4a1f2c1d70371021e1f290c480df01bc0528086a75f410c4ff53ad86b210c21fac43308620fd419c53ab8c7e4ea62618682a74f239c2d58920a5034a0495e53a5898640ba9c9d3930d5d4e8e04c84b719a144ee21e913a9d1732dc6f0814b1d154e861ad832aa73f06b429b539d827e2ec29a5d34b21f94e6e3ae87790a6d125e23a84968a8b17242a247858f0a0e129ccc033006214ba863c63f085d125e24b90c6a6e30fb49b8441f87da107a9cbc36f0751463e283918ea72b083c13b4f678c8e3d9a9b3c3a926ce0eaa812c25520494e4e2c085e5056937b631c91c8914703e431988a302d12d1e2a78dec95232a445a3539186961d4a9c7c5c70ec54e3602080430a954e2e2ce8218a71302646504da787de369a3c4c1af0f1114de2da85550c4614da9c3c63f24494e162d68526a6e7141c9b9527f80c249fa3a1c0d301e11bbe3a186eea7070f1c1c25211880a3a721c4d21107111e4e20487430f254e0628385bf0ec53fb67f68276a6ff0fcc303447b897a48921c4c47b0711454e1f691528c170c54305537d802a03b23abc06900ce15c222bc75708ad4dee383845726f315fc3cb53779c72284c6a352a983424c7400c92a8a6eb10f44fc53738c5e1e5a113c227202a14da9b8c43d0815421e8439138a6af19ac3ad87610f2e4154878c58105793cd623d93569d47153c6a0d0f1200531d663a8d411e69369e1b4845699033a8c64081591b4d4dbe2c5859d04394db6018802d04294dae25f923ea6d3006400e8128883f189420f536787b60c9a98ed11d228a0d7419150f78b4616844b74e85803a04c22d5c62721ed081e04285ab040d023e061808e9803355460081331d0939f621e89fc9b9f44e49b190270db536766d0815918f531de63b8d9d02b23a1a6cdc13f02823a1263acf350806101c7994c4998ea31246ed4c75829e052c6594c47988e31d26a0cd410802351263ace7d1b36056463a4c47a63a373c0a98c46a6cb336468a8159185145260f69148a6c70fbc258936186d211629afc4b10d3531160a98c44a6bb15548035021a47a4084165419d8c3606729adca3326b3288c2a88a2a873f155c516438f871e0e7c2cf535787de0d9c22b5355a57202329a9c6e502554d4635587688a53030c049419d8b5a149c0ce8528a03f006480f534f809e1c441e9534d8a5214b41aa83050b5a0c8a9a5c043066a0082510c55514414d26040807307513cd67a18d47080a3cd29a3d0fd0b260c2a9a2c27b11ea3fca9a1d2cf0a4e0d64923503ba0761674236534184be4c9c1665247a48e15bc293533f8b4a081a29cc5bf065e43c429c533d8cd20fbc3574fc1a47a4084166419d833a3f0299dc7790a714ce60398090a66f094c99b80d104f54cde12991ff034a019c076827aa66b1b7c37a52038bd6480a03dd0e9014201ec16550258c0a095c8128470a6670fe41b98468a6630dbc3714fdb87ba3f6a8b8c36922e244e2997c1ed042d4cb699391f0a65707a42e092878cd64a1a855c1e521554ca62a88702a30b07b48c252ed8b8a12ec04c92ed0cf11b961f986e4a39f16c492291cf04354c9e00b801b02554c9633385c503d20b843b187090eba0af42f38456a43308c40f29219040d4c7e00b81eb25513fa62d0854f1fd24bc62a78702a57b091c97849738aae25ca12ec25d037945ce2e39172a443141c95e5041823641028b6c67122d9466e338919a862f0d2c18b50f1896243c28aac63322a9458633391609ecf19c47b3430980860c227e1c4b91f8547e602d91f8a3f718c48fd51a588b64882876c63323493e9e25990ec9e9b3d347d3508180d242027f6c1d71fd94c462e4931e8e2f00fc38b52ef87324bba97dc37325f54a9e0e192a682cf124c0b352c783be4c428eec1df23b9047608e92c6a3b7077c8ed51b9838646e2305c5a10c15271e2c489c6a00716fc80151a783ba469a8adc4bb22b51ede31487b68f3b18a43ce53238c761e6a3b5c66b0ed54ade03892b6a64304848ec524d86aa493288ec61b223942d60bf90b49fff0d547ff531f8c7a43f298ec14b029e32a298dc2f323094bae12b92eaa00b401489c5131896244c298cc4af08a94c5e1288e66889307740d1444586be07842b8404b888a012c224471f818a024a198c41509a60cc438f8446866310541d78330a62b072428a819382f6064a989c0bf21bd472e1ae91caa62314940d3530f81864bd2983c0c902f1)) (q (ReplayFast.packedGroup 6 0x502450594090c4e092483c84ae957b4e942c990948f2708bc0b583008f0f18342828793062a169c3c345458c7a151239dc2db25010ade12482b70f1e1a3c220873b1712455416d8171157a22b43b587090e0e1c2c3bc86f30d7a4fc44fa910d09263f544c65155a2aa0dbc26193b121d2269445c84a525e545564c988af21e305c4252876b1fae3f525c4c2b70f1e183431383ef08ea4dea39dc2b70e752af61f6915501f212843a686bf02c51cee3c7940902e223043b5870b0d7a26ac2528fd4856f2e24a079441056e0fac1f6943d13c50ade5c4940f2882183431382490cd60adc24984bf13c60b6c87842b78c1a2e24a079441049219ac1588283221a510ca22936b0912433481985f907f61a0c09482d700e603e439d8abd056e4e4c38384b7231e2682a22c66b140a50fc45754438c1a092433588ad13ea4ecc3b554418dca1304817910d0b660b6ca14540f8c1a189c1f7847d26f52e2630694090c4e092433582db095e282c37289fd07da2e2424990f09713502416d82490c4e12bc50586e513fa03e424482b1050648fc866903307f604a4039873b157a4e4c25b89aa957b12241b781450286503c06a8b888e7703e41f6860d0c4e09243358abd175a17a439d9055027e4f928f0c3ed23c10aee3ad87610f2e41542c082baa7270b6c3068627272550fe28390e4a87b12fc866543b890e25faa1cc47d13c543c687687451f7a43c2a1bc47d141550b6034942ca86b42d49a6543383ba0c02475c5550aa223aa8aac4a122a94fbea1893ef2502222aa18d28111e54ffe9d582d70c9625e445c8a2b0ece4a0451188f7263f186c9ff52a99f7a1daa89dc3b50ed50cd6954931d03424fdc98f8595066a44eaa17c32b06151e161b28784a85b01841f153e584920b6c15b5329835e4f94994542b8b92151c2a281ad065a08b41df90570dc150a65038a05132622bc04c93e103d206bc9f254278cda18fc7f78606a6f70b6c9bd508984924222a12c1e9056943c687886aea84707ac0db51599f7a409c8ac443f887e26da438c5a310e11ab63568236a8430f344bc541f826a33a28acd15908b1507628285a724f319ac2e281e90ec512be335860d24f1021ea0a84af010d506e07c8876a83303e44f1540985625022885c55520051e1e3c386532215505e3448a06a82b170c2578678a827170c25a8678a5034a049fdc60d04924feaa05c5c528155046167888aa81f122427f54098d12502416e822f049222e40f482bd0e121b7c89c89a4a81b195c7aa54098ce60a0ca04540b8b862292a04c2f505f1501e7fd8300a3c3141c8f08702a80b1de4381540385ea0bea3c9c505062a1e4a8c9c23123254f7e2d6837127be008290fc1ed243d500632184329973026425d8cb8a7bf0c7c1d153b985a64d460f28231040d402e805878f12414cfe04c917aa58f04d482f5195854e4652877d3b927493ee6306850526a12b6623e83ef0c4e10f4877488fa55244747dc81eb259e4c42350c1e905a2021411882b50d424cfa3c7c88f258e223c30682d70c4e1e3c56c940112964f7c4ff5401929a2804335824924f30fbc23e935724f14ffe261910d26864e1a56cc88f15b24b1e177920895b3189c44782d720161834904894b0cd64b1c56c88b2a58f0924261910d11661dac38487070ef21bcc9f88a1495b327a41f6843d01f243949638ad8a7fb3f3c3cf53fb854e09b607382cf04d9439612486270c1a0fb43cb87070ed51d9e994876721c94f7e12483ef0cd2189c30688b323164f7c3838493231e443450a537b849219a49ed9279a6f649e29d3c49321d94dc625693dea58f0924819876b15721c9a8d1c1eb258d223e805888f1241417e3069370911f223c904900b0c1a416c2c891a3224e124c82f93af116627fc50a866907de460c283875b27f64e9a82fc88f2412468c9d5905f11654fee447825304fe4824417905f0c7e45fa82fc2e520bd4fe60308240a777039c6bf513b8c8643f282fd00b206644ec4f44fb9a28a4aa498e911d034207bc18e8fb920be018c9dd5351a6a2182a9fbd11d263a45140d08fb90032018c0f093baa7eb06bc38386f305194fae3d78678a7cf006c09446ab81ce1aac9f349e7897243b2447c9e712964fac805888ea7d7279c16d894a911f0b7c447533ba6761d225a2c3f308e24fac7fc49e7a0162d144a5920912424eac82d89e70cd61834313824913d228541f686af0de21dd445993f18c4e4fc29f9c70d05794fc60d787030caa0a329f7c55527db1dac8378702a7d70dbc24850afa3a64c4c1d443e186be0f825a4c1e9035e45ca5a2d0af27d6252c9d7848b1692402c306892113fe189c1f7879726ae1c1c93c49e78a0e2d1421e89e6a7d7402c4908249129549e693c82bca7d3284c0788261058d4f9e375826ca1df03e4256903f21de114a872c60d21c94f9680a822ca7c7076c0de53e1835e14da9efc2db049219ac1f793db08b24f762c1857f0e4e0af29edc2db04924d5a29ac5550a694f662598452a7af04840bc53d58c8a0f960bf83e4a753191c17893a8a7a701cc969502b85da40aa931c5c305c612ec9318678a7a3063c1698d18a79f189439d53cda60604a239dc60d07da10f4355873a88a31e5c3ad8450a787102c8608450a737094414c53798cd6462c9ab870726f21162805d00b24131e3c50d500b8c82) (ReplayFast.packedGroup 6 0x273c4ab80f713b61a3450c82e30b42214c42786670a0a098c30485170a321a84187897b0dca27ec4d3862b07da1e1c3d887af0dbe1e5c45e81e92272464c93c823306d6000a2c2c3bb0c3217ac5198783141212d44e7895701ee1a3450c82e30b6e168433385050ba622f40f489a722721a7c3da85850f0e0d9488044b58c320eec519868d14321e0c50484b513f61b944bd892f134e0ba431683c706ca12ec8c7c7332303026445e44b58776186449789a7096a0ba48ad80f90f661af445e809902d11b1e36386fea2f34cec2115155887627ea880c97b0dca27ea863c47d23051e0e30c89db077603dc28286191466269c2d0878312ae0da42dc93630cce1d743af87630f66078c8ad9187125d1e0e1b480f70b42141430c93630eba49e445e472587da10ec86346878f0632ea1ddc3bb22f218645198725141245544d385b90d0d431e335824901f218cc88046878c3217ac4d385f1287a28644ed85f3117a02648638957139e0b14163807b125e165417286870906117c65b50c78c3217ac4d380990be250f450c84a505be07a4863892f1fe64e6c07a81ad045a10dc37051558c3217c43928a0905de0bc44ab88bd125e269c863d43d21e22862751c0f91fb11c9607b85a10c32276c28285eb0cd2269c2dc8369117a1c94177895703d24ef2392c5a10a0a1c9450c868320b613045168ea313f51c962dc91548777186445e861901ee45e42f889a7146616ec4ed897b062a16841e3836501321c941de83bb092612dc19690c713f51c963968725090e4e0a2f2c5e526bd45ee06583e2a2f3186451c51558cd20da424b875d0ec6078c7fb8957227707a445e50e586b2077c2b8500986de11c27f6c75d0e6245ea4ebd04509ea40824e7c2ed1fd927362448fc481ef186c30c89cd144a03dc805868f144525be1e684970bcb433c89845cf8ef24e7a07bc61b133a22d430d8619144a03dc51486210b9e253c17185c3097619e43d986bd139a0cd449385f30bd602647dd8169035a03d414e45cf8c36186451280f7145218844e685f10b9e179450190cd12de40ac49388b505d2267404c84bb06ca1ccc1e38a2290771a2451145e58c4211f425991830ebe1ecc8d888b48b9f124c30d8619144a03dc5148621139a40ac49388b523621ebc3d69059204e43b44f884bd14064d8c4ce40f78c36186451289cd01ee253c8a784c1097e27c45018ad92056249a07bc61b139a186451282b7124e22d42f5899d0c1203dc0ffc2f10d0503de0f482df0b8e026441b883b0926130425f89f114060fb4312866906d24d8c6e790090eba1d6c3b093570dbe1cc482c86bf0bca08b489883c1083e3f549c781c5068a03dc0ff85cf2141272e2dc85bb114d27264e489d70aa2273a4b9c973139542264ec89db0aae273283cc5550a9e2892835c06900ce15ac3314fb986b243d2262c2f109893e4631d865e9e6f07646f6c185036d366e39883c08f2b070c3ca4b49820603fc31c91f481d704840754add81224ce40f982ca86630d1c1984ad18266366a4b5c1f126811e3e02991f88f0f18aca0947858c22460239dc4bd1bd91a86308906a8b0316a48bc44af80c615c2251c8ad116e0cbc45242b7866a12bc15b84a3097e1e3c24883df0d1e11042418f9b12f20f144d244a38b02128c19a82b70c1a192c124910d0e761e143c382d912d650c451593f70d4221f23c3c2490cd622b445b93b527c91e1619a910d0b02128c15b864b0cd60b44167878505b21e1c9fb8add287e50c23c3c5810c1a189c124866b10fe21f443b855523c11e1643193f711151cee19a910d0b020adc3358975114250fc4b446ef878e1e122c0c4a3066a12bc15b864b27564e9416b85870b924c7c9f793fe89470adc31382490cd61bbc251878f0d1e120c4bc8a230b0227e2377c335095e130c37744a3895e0cd433584bf221a128c377873b090e1e1c45a90e513e11e1e31382490cd61e1c1f689f50ece22b239dc2b70cd6228487289688ddf0adc19a910d0c96159c257862705624eac9d283f305ae161c2c9847127fe4da487b83290dde1cec251866b116a287c5a4899c8e770c542ab8f370cae3e42377c66b12ea22844af81e9035e44ea2c0c3ed0f0d0e1e3478a36866b502415b897f090e183431382490cd628dc568833513fa0fb421e8fb914521bbc47f93e50e0e1ce43cb84090b020c341c3911d11091bbe07393fb0dde417a1c3c0850b461c2438387290da61e5c103857f0baa0e1a19acad128120adc4bf8a37090e192c14193e50e761c2447f876f0e52182c5148335110a1c144d54ad1a81228dc15b897f0c4e092433582b105060b3c16888ff110a0b6c83c89fd07da3ee4514931d11820bd49b48ad121c941e6a0482d1110a0b3c47f82b70c960a0c19a9409056e25fc51b8a290c161da47e7876b11810cd62d7833492d7189c844896b0e121954a024add8e76238a4b5c24927ea4222447c4bf0b0e162c393d20f0bf211a2257d40f095e0adc124888f140e25ac34785a320161c9c2f183ed13c613044c988af221a0d949958a048e4f0adc2479097111e183431382490cd60ac409693e515ba1c9a447d40f095e0adc31382490cd60a0c16782d1111e0fb450389e30d1e402c4c984c10b720b6c88694288e571cac9c14b89898240ba447c64b212e21e4472896b0f0e280c2d7888e895f)))) (q (q (q (ReplayFast.packedGroup 6 0x5262a590e50a8d03de31e85c90a8a50d42a340e585e20e32001c003056603dc30d900b0d1e113c19a841301ca052426284b481ef03dc4c985eb01ca03dc1598003029224f415b890905e21a0c4d284bf0d1e402a0ffc2f11fe507de6a984071eb903de00182b3066a10f41f680e501ee19340fb900b093a1a3c20e895305de07fa326c00305660cd421e83ed01ca03dc15b81f720161274347841d03fe0bc449641ffa0b628aa0fbc00305660cd421e83ed01ca03dc2f581f70c9a107424981fe8c9b193425f81fe8c9b1044502461b8c3607da20ec5bf0839186e07285eb05660cd41f680030c4a10f4178939b1fe6104434181ad01ea124c81f87490e8a1de481393610887269429b89a083ef03942f582b3066a0fb4001843d01ee052422181f71212240c25b85c703d20b7c20e892b0b92483c48f82bd0f26373a30cc22f060107de0a482b3066a000c15b893d05ca03e404c84b7083e07dc3a6460b8bd61a0a19ac33505660394001860b261a1022305c0e5066a0acc00186190d1e402c260914f0bd6039400182b3066a03dc30586190d1e402c260868305ae17c4347900b098244342ab861b056e24f44a8809927c21d9c803877b126a175482b943d2262252230dc5bb0b42141448189090cd607a41e5891f287a2af44828473062a1bba30cc2b301ca000c98684b48c170cd422144098812246a25ac92d056e254a221c2b301ca000c44982b7261a2262204c2b7128d00060e582370dce1b143528001032106ce0bd81b323710f3e01c8794866b03941788334879719ac1c4433581ca000c15983cb201617ac34184bf0982124c07b8505115a278c4fc898d0cd2168419a902b128d0f2e1e583cf0812000c34789f88813039400193ab0d1e281a1e7c2f101c90f2e001868f01ee211c42588b9205626940b9895287371544801422b845611621c4c4b1066b0da41c487090eba0c4e189918a85670524072861b0c3217ac4a182b311560cd448a82df08220bc47f98567071a260c84484c101321a1a19ac1491286092445582d90006189c0f482b301ca03dc30485eb1306171c04c932913a61724886920f092613044de89b7238e4de20b9c4a502e50ace4e180030d1e27620b9c2df06d20af40b987090eba0aca189c5e708b105ce0b980990b8e0da416f81e90cd6141436f87310712057c89c822d226216840e283cb21410af61b48fd50d6e409c7de82b388b2179c830422b8ec207de35f816882934c34072c0e50292277a0bec0991b4e12c47f6414981ca26ac0728149146d057e282931e82930394394800301ee186c2f985f10bd61a3c80581490e9205f40af866b12b6273c03d8933118207dc04c897f14f60c549058a6c82bf05f40a4874900061a3c80580e501ee168439485f10bd6057c4ad89cf126607dc4bf943b0d420c54395877083ef1b9486693a713f9057e0728003118205f40a487410e121aec347900b01ee1684304833505be07a449982b9057a179c0af813d026a103c82f831513fa1b944bf415f83d20b7c04c80e501ee14142f985f10bd6057c7ea80f509260a7486681ad22e625fa0bec1490eba03947e7414982fa429c0a4417d81ee168439486090ede145c18680e50006182c4bf85190e7e1a3c80585b90be21b9486689cd13fa10f40be80e5110a17c44e6848901ee1684394818d03ee12d41d641f787860e6c2eb81fb03f22ffa0c6c48906de279c1d583dd25e905f6244836f0b62279c85788c109ee026463d8caf027a333a0a4c76f01ca3f3c3ad87390292039450583ef0c1203dc39485a10a32062ca1b8ff6829303942dc80f70a0a168450583690ec6078c7e787610d6a1d6c25883ef0c121ca43b785190316145c18980030c1625fc39f87310dbe216442e82630886193420084050f2e07dc2eb83cf02fa070c0c68885248a020c0a488c1056602644ad8409045505f60be885910ba098c35186c3032240f446041f78b7217540e581f7077a1b0c05486a283ef072c0fb817d03213fde9e5840a9f9f282ca1b8da693cf0dbc24483a2935b1b7c809499592b60cd44994729800603dc2ab80e5146d1566252899488230bc482d440985ae3fda072c00301ca12ec34489a4879312cc25c89ac870b24f4a048908851b110480540e58006188433380f70a0a098c3048fcf2276402c8fc86891096211c4a9902b117224b417591b10f621ebc3d6876f0e521ce43799059204e279c4fc932b12f2169c18a86a10f0a156432a8653090e104420489a501ca179c1b2903d070a0a341e48794a6571b9450389a507de4d8298fc5a9207948062f885eb240149e604c88aea3f3000c89d8fcf2016502431085f30bd61a2449692790f5e41648fc88b913f2107c07a829d1f7706b47dd92f381322692940c16b02c549e60018621236222e28fcc7ad204e1ec407b88b9134a4d8c50386e512f20d94a0e5165845e45928f0c5b1074544ee00191018d1227627e7c68b00053c1616f82b8989b12ec33c48979e0a32c41108ede8f0711c427a846e8b0b123c27d42dd91220b7444b44b5a5ea05dc28143bb880a352a1c4c1e9271d0dae18a8c4c861f18cc9b84233862a0e243c240038c3217ac25a89cf12ae44ec00187690776186451985b71f9e3ec42f584b5139e255c17182bd0bc219e425d89a6800716141dd86190bd628cc3c18a09096a) (ReplayFast.packedGroup 6 0x29f45628ab5156e2aec01381150ba20ec405583d48213163c2fb86010a16143c07a927106524b6c0328069068240dc1bc8435256a421459a920f1682042454c8b6116c6100c20c89b2821300d405583b1169a2a745b68027021217441ea4b4d883226325a0d085152e2d645af8b5b0806194c4ed4b358bee163c266922f02592cae285850f25b5267e155899b965649c21eac50b0a1a266c4cf855307a92cae1ae8afd15ea2bcc2fb85ef16392bbe1558a9581a22a524f9cb71157e194c20c89f295a7033c21a4a95a4e201a40764a5187660edc5ab42ab95a6294457782ab26422a5258ec65b162b194c2e88a32960b17dc300803f008610d2564c03d22cd2ace060817894a30aac54a88f514a129ae1cc849094a32acc1558a9502962b4c3638a6a8dff048498346cd8a16143450642ada6fa022a0d8c10d051206c415686cd0dfd28be1cc871e91970304045801523dd1b1e01e8a2e86771434287833a85572b2436382ab163a2cac2fb85ef160a2d4c0a18b348d8f1b1c52880c11656038c2fb86030a1614442f7912902f240a408f8b1504f62acc8e88b510cbe069c144865711952c1627c8b4f16a2197c2ea865714650aae595850d0a222b24155925d16291516288850f005a1512573c5a724252b26577813516691b1e09f8b3485572b9c56481ad0bee180c2f78b0d0cba4b745aa850b0a1a24a4510892483230aac363819091972c1430185ef152a09f413488ca961b17dc285850d0bde4b12038c07101460272573c28505ee2d02566c6030bde09ec9504ac98cae2d42558c201237106c60e3828903612abe05380b314d120ee41d8a24944315442a78a3284c7098c510931904c60b5c2cc860305892aa61458aae84c7098c510ca2112652a1e286851103b206ea42bc85715d528be01785110a1e01e40688020941f23fc4eac2cf12b5098e13188c0922f2b2455482891599226e5948b1305122ac242bd26b15cd098e2868511144206fc2cc86030b12226c48b89d5161a2c4418082cb141e086c58786030b320b2c13185f70bde197c58b865710ae23f492c9122941f2c3c2fb85ef25ee291c0fe865f162e195c44149d5835e275248bc89b0a1a245c0d78a30922f14342888a21037e16643018b1305ee2c441658ae721c2299c0a58aad026a033c543489b922e14342888a21037e226c5898a2105e9098e1318a0f2539245e2f785f70cbe14345108b4d145e0adc48b4b4d8a1a144451081bf05620bd4589489b92a206bc44d4995932a277a517ca2f126206bc45f4353969a2bc21a8d1c506a60d445b051c5a38a2db21c9c50b0a1e0e4a5a6cae70a662bf250dca1b0906277a583cb4d0a2a2c1a541cb09080a2a0a995ca5114ae101451e5273a4e62a02994c405154d2b965728afc95132a24590531f92664c6646082d912b527562868a30922f27540d78916a61b2214168895aa3ff142c28891fe94c32aa4530814b158d4bb60ec9028a5bb0bdc14c527d83b606e23cac3690f2949de2fb85ef0cbd488e1ca832495ff2bfc28a8b14a0fb1434288925d23a12b9693e8ae4944317bc51b907d0a9a288283ed22320fa098c2fb86030a1649dc14d829905021a64934527785da256c911907d059e2cfa911d07d04c6488c93b8699151941f683e88ff0c06488c2f792dca0fb17bc83e926f1471288683e8a20a5bb23d413d49a38b6a16e44d152c58cbe159a911d22323a12a2654484051639488e0ed9028a413143428792dc9443143451085570a9e28ba510c50b0a1a288451351ff83ba06928fcc5970a161624287835b22ff0ea41945173a4de28ca8a7c1d905fd452e13382691d811c5638a8318a27b191c1798c4c93bb23f407389dc9d333a6427784ed1f3544ee89d8a3320f228b289dc68f26b13a6674e84e91d3144de47f80e713bd09fe001827f22fd440688089daa21f0e1c8878a190d1a28ca887c68b24110e1e51c8387221d402e80589c2a21f402c4e25043a086120c4de41b5803e06d419c50af85a61f4a852c635241d428631f83f3128942262e4863d271940fe1d88c54a06300c4962493b927640be51b84bb13493fde07a873b1465251601f804308711fde3fc87f7004103de30b855b01ed24ee8188ff7092624ec25b89450c7e0fcc178910d205e164c9d89369270e0ce403490a4a0630bbc7fb500fa03219bc001860707f2488c0104ff79fee124c2c84ff79fee4eac4a24ff7896e24ea7f9c45f098d3fb617191b11f7e41827e7c2eb25d9033e067914a9ebf0ba41758890981b3d5c606813f1ac13c16826933504591b069d885930d813a8e1248ea28473074411c4d679ebe35542028f6c995f0d9c88746ab8cd20fbc30a86aa98f7039c6b34c4d89821a0a5ffc2db226d1c5638a833297bf04cc5fd4abd813a437c89e4a7b83ba0902536cc0b09aa303a4e7c0e7062a353219dc35706751a1e317868690bb18a433c484b87de40c23cac4b108a91e4e0f48f048adb1434285856c8ee3416c0dc47678c5612e433c472b800642d413c472983be0692386c25f03e20b32377c00323fd1aee670814b18611ad664f814b1b8d1a960d78bde8d0f16fc807464d86d24c62138c61501ce09c20d4c0f1142606a230dc2531ccd15160398020893b19bc9bf443d83161e1220ec5e70bbe0b843869060871b0b8c626433588fa4eea159c00304f1)) (q (ReplayFast.packedGroup 6 0xc962fb8601072610d2146c04f0a162a0c202828d154e4a2428a89ee808f013c2f785f70cc2142c28683c915060c948e1804716d90f2630185ef04fa142c286890f1222231c0e79268864b013c202828d25122462023c5151245011615580b1009e0c342fb85970c02142c2c4850d0a1e011421a84330982098c0e4833924120e9c5b3899109c9011615580af0166013c1928439008e0f240228aab09ee13e44c28485157d0f26027850d15ea2c8427b84f903764bb44c28b6923860e0c4b34047809e0c342fb858f0b2e16241d584f909e61224574867f0376098c8428afa808b133c05780a501660114023804f0a1614341e48ae915e206ec976830308320d4c199896713da1c6c18a874f088d0f2602785f70b1e165c30084f709f2261433f846904c612145b78a75009e0f2427584050d8e2a82275c04f0792100456f443985560294058843914e112161c1840112c110e605190df15ad0c96286850f067d0aae1558a5307b229540558a3b0556294c1928439090913964b8883a890b013c1868a5b147e17dc300850d0a1e295c219841725b2297452086c7265626ba21cc0b31486028c27b8a55015628ec86f8a4087b30cec1c9c35724f50c961558a530166290c286850f206e0ce2155ca3f05562904192815914750c96059924114850aae155832514aa02dc52592ed148e28f451f804f061a180c2f78acd149a41f49958a4504fa09a494f4325864a28ec9898a40864b296c1558a3d009e28fc0598a43061a165c2c480ab0152295452584f70376297419283d907260eac52c84390a2a2b345224439809e101c28589bf090a258a1ecc1bb14ba28f42fb86030bde01a493d8acd149a09f43308a5711c229121c9c0b31486028c95a42ab947e0aac192c41914ad0aae1558a5501560c9451d42ab8166290c1928a3b0152292c15581bb14ba28ec19685f70c02142c2868493076e10e44c389890aa249dc4c5435182424b8a192c6c714810aae37f8a5a816702b405980a71476434494a40b3816601c453e40b38a2202cc286925d014e01c453981c914de013c05981bb14f2144428591a714ca14542fb850d0bde299c29982ab0cb62872155c1bb0ca629e20e7c04f061a2c1c2998afe83931434287901083770d7c56a40b3955e474c059404f8556142c28792db009d04262858511251a469c841404f85560c94285850f03760f64027929314b9013e155832503760f642fb85ef0cc20424554839306a2142c2878329249a0de41ce8a5314ae2954526803b0cb213ac05a81c911ea28f4013804e8393294c01d8a570bee180421a8a3f083220643a941bb8b32142c2c4850d0a2207040dd81d5039e07245808b0f164e06920ddc1c10a1a144459781d1038e07345928b1b161606ec56688f520f90f661ec8109055604cc5538a9515c50f66272810915520aac192839306a2154c08480ad004a0aac285924d0726142c2879271065201a41bc899f009e00ec4d888f5152d013e027871107b1267e54c91d915ad154e099810889cb0424155832507261394099928a89cb04241558325072649c403491d9151d0c96155899f0556142c2878589064a165c8bf432582120aac19284e5016a2d8c09e8b3689cb0aac595927100ae142c9268b29064a0424019925b09ca2b7c09b8a7e89cb2cb4952860106a213942fb850b0a1a0f5421a89b116a627c44fa881d0aa615443a94b53965a4a2409b8aee965b2da409b8a9c935f17dc2f789af0cb626d2595cb2b23b22cb25a8c50b0a1a155c2aa8830969f469c13c4b2d82122b3e56f813d159d2cae97f82aa96532cac15540b3816602b4525410b8232042c55d4b1588321a9a577cab516b52aa608c8117165929f605a928293672db494c8b5e93372c3c5548b2891e3245c48c48ef8a16144489481a691db143447688f11442155c477410982120aac4d9899f133526ce15589b305562c5453e85f70b1e1804285850f09ea19fc1318b2b210a0ca492690cd085e2bea53ec50b0a1e29f496d8aee94fb02ec9518a7c969b174492f4a7d8b12165c53e48f18a1a23c44764b4189d22862366c6cd14312cd608f8178962b267c1554afb8a16143441d906516d62dcc3298a2114592bbe53c908514e62c545384ae18ca628ca56dc5f70b1e0bdc34046ff89ee1bfa56ac50b0a1a4322561c4c102f129f61d48a7c956b2da420c8abe881f0fb420749c78c0617bc13d89c6821304245638109156a0aac561850b24992b0e1558ac307262b5c56a83b124e22b5456d85f70c02019403492b5085e2b8420a898c93e718042fb843516b627cc5b44ab582120aac55a8b2b210a49bc4d34ab5956a0c9456b4ab58a1a3ffc1d88ad494fb142c2878328864b142c287835b24450426155850d02120c9455a8073259229f255ac2ab156a2b0e8fc9270956b0aac286839314fb3ffc53e8a5194a22d941d88b5c94fb0aac2868fff0c0217dc21784db131a26165618985082a105c55a498596b2106c55d44db823e465a192c10915de0aac2fb86010a1a2bec540832515e63ffc1d98af115ea136c21784150a0226121eac03f01ae1512192c50b0a1e0d6c1c9832515f20e541ea4109855604244cfc35b24e10f560a08a4282132bbc155850b133e493408483d5136740dc93843d5806a142c28784f524e20ca496d8057068247e41bc854501ae) (ReplayFast.packedGroup 6 0xa360a881571b3d07160e286e9051913966f583b11be51276021803d1d3631fc1d88e9488731a6c90a86a084fb000c13e43c1868a0d3c60a437b813216ec1e083bf0b06175489c425b804a02c4354418180e6117c095417380ca018c2b7405f852e096c14d405d9ef232dc1d88f7c80b7358c619815919c501661b285b9077100ce00c8e84806302a40578b86805f01cc9a991d4805b085410d8181034d008e89890cf26c5002e93383aa8013161c2ca821c800f2e8c0a58b76800b20643e7805f06f6001c82d805d109200bc0028059013a1f4c3fe87ed108610e441c856b0a9e17943dd88e10fca026416f8cba800f0dec17882ef000e2144272880a800f1f3c01787ed000e016402f849d07ce0dec177802d004600cc29791f3274a1ee43fe882d0fca20940b98838800f017c1bd803105e2016c00380ff0012002c19b93110fbd1276018837b05e2016c00380ff1092127441887df00be002c19c802f00ba1f043df87cb0f8a14bc19780f90f9215ac5a347df80be002c19c8843000a016404e87fd103e026419780f9189d00c61bd82f10fbd00be3fe87cf00b2017c1bc83e3000a02743e9802f0062244404c8c85187209ac6564911878e2122487c59d074d216e2a685d690af08c485548318c6a017c005849d0672016c00380b3098248da24ec0090016017c208849d26210dee1bd885a8e23190417886808daf04cc5d940ef81de3c9c1358d488bcb0164018805d03ea08c40c782411d6115160d78686808f011c65f8cc1075e32f2296c3c70bc9127688684c1066d0dee42487cf06f61a24428805900ba09042a288390a0a168429687ed10321f4c418805b005e001c01986d70fca4c2c3ef880b093a0c5407380ff19ca1cec845449d8fda127401780331016123c38846d78d12214402c805d06f609042a288390a0a168429687ed10321f4c0178033059e273c405452d80b201741208831005a00c401988e10b621f949b783ab08e6122441287fd06d24c921bdc68910a20dec3f6852f107200b401882150f7608c429688570fa642bc974452d800e00143f282d10252389a1bdc81906f64db43dd437b8fa6168c34488510b6e199c0168031006608c485793b9010a1b5c5e98a4917ca48643c8818f06f6175c41c854d0a5923c61c08f0a91df09ac1348bf081df099407748e1805a00c40f69244918f039c82f4857805e00c40018fc88d9b0914366452d8c2e14b2297c617006200cc2d6852e8a8b00c40198544906320b43468848903300bc01882768e230c5463d46ff8cae19547d246cd8a0a41ca363c1fd1d5d1986737826b1cf1196692a84528aa73a3c9088d128a8b185c88d452b822e351228ac63f239113ae23a874689cb1f7c15b87e4893b11fc41244858c22435221cc031006616b49cc852b0c2e15ba1ecc6470006094424e433b817a4efa155c1db06b2150c2b5428d844208da13cc1d905ee0a5a10bc20b222103be1348d5881670bc4626408b8b4e48e2038c4912012122a023c0471f1e0ec47c44047876e0ecc7c24045961a011c0228ac50bee142c28685ef0cba44ec36640478166011455585970c022c34562804707b213dc27c8325130a11a455f9439135d011e0228b0d158a17dc2f78ab7163a2aea022c5970c0201c4077804507b213dc27c8469130a2c342f786010bee197c21a926f136a50e44f94045808a03bc10b871f07324adc02382ab0146022c2c792ef088d011e02280ef042e028c045801525ea01c42858511234e06ec83e8a87064a47bc19d8917008d085e21c80ef00e201142fb86030a1614442f7832506760e945b48b5b156a085c8d381bb04f219845b89285051a4a3a10bc071014616242cc82170c0617bc9eb827b11dd111e82193ae887303bc535804485572c8c0548a7481df011407782aa86a30b1409642ab8146013c18685970c0216241d180b923aa11bc84b8b63015629d2077c071008a028c2cb860101de47542488783091d03be0778071008a180c28585110bde0aac8d3827d06a213d41e4ca8d11be0bdc1c9c5f70b1e19fc131804f061a2a4433b8aa516d50d4603880a302f20aac02280ef0146019c120805300d2180c2f7802d0bee18042fe850d0112122c80c80e108be1e3c184898524ee2c3493789fa8557011405192a3055503be03886030bde4a1413c804500e203bc06880a3002a022c94285890b2e013c186808d074604842fb86010c06142c28685110bde469c0cf9029053a05e427a84330cbe159c9378a3311e22d348e08b6081df0484301850b0a2217bc0e780ef169e0aae4fb8a6901562c7a038c07101662b1a038c0450166013c186850b0a1a14440388af3055615140e780410086298c0548ae9234e06ec572835310610aae059807115e60114068930505562be2038c045016601c2155ca8102862bb2038c0ab00e2298a0e7c02d0a22143c56440458556011405780a514d2028c86f8aca808b10e40dd83250676011405980a320fa2a1c1c981cf0bee17bc33083c915d5073e83e8a870bee06ec2f78661064a0cec1a8926f0a16143449289291232073c4d943c98a1a2bd457e83530cb224a21a8cacd20fa17dc0dd85ef0cc20c9419d926f12320d444c24393a0fa2a1c2fb81bb0bde198442b839324de28641e48289050e0bdc58943c98a16143489d8ac4872741f454382f71335))) (q (q (ReplayFast.packedGroup 6 0x52c66b4b0ba2de08da583c56f211201b21aac04306aa01b2580cc690296363a57fc035189d24a601b892895e7054c0a58e0095e3054c0a58cea95c710ac08245e58baa30721c3c38715c61792575c5d51aed2ba615991a7041e005c9684559893615621d3c5890b2e0e9a047c20f011d072e5748efb03963ae2574c1cd03a23ab2572c26704d63ad2571c4cf0d1a0e1a56bc1cd25bd287612c8a1c8e6f18ac39b495d87de1f8a3d0cad502721e821e8ca3307a20f344ae4ad5a11e33da566cd891c12052c6314acb98b636040ac8e14870332645bd814118590dfe1e1838106fe3e1a1c0c38106fa3042529cd6b1aca294c6944abb835e12dc1978aba9593159c1ac8fff248d1b8e30a919e86e30dc4371445387e212b42294abf8a1616bc2cf47278b3a165425f8726957702642e3904d1e0a1bd42c18d9a81d3043c20c844a819b0434066826701d1046608a81190236341a55bc39d23a92ad6065835f07c52abe49682a714652aa603393f8954b18541874aa18dbe464a54cc3ed09092a5e62e8e030296360a432c8650462222254ad2bd1f7e1d9a548c62b0972079a242c48709092a3e1f6863322992806709814b18d9279671d8d0104d2386a24ac9e5092a27ac2568a0095072f0473481411a0129fe02081db00d929f60b8914694b7483433149119222296a53cc13f0272345253ad2430d8f1b1c0fc820117d91b1e3638bdc948b40b46b1473381321cca420c8411cfe2f1a420ca45026a2102539c4ef09da3e72538d20322a129be6018d5702663a1a534c6370ad5299e7b08d57080a3dba532c06500d60902531c15b1b0d297652e85d50ba6398252ece2b0ba238c252dcebd03f62ff252cc5d31e25279625384a10936279232dc639275a196a52bc02b005200945ec498f894a12844c74a5386860712526c113023635ea525cd95029631ba524cebb1e3a09a46a54a4788c604aa522cbdf1a95290612a81a490bb09245ff91590de10ae60f482e105712166177882c908f355c1348ec29083342c09c8b94907f12949e3483783be09f240ed38d107d202640582b304aa06da3fdc395064515de062820d25724b9222ac47908a911462bd857708a10e462c5859307224ae496947eb8a16185c30347e381261264884449785c246ba0afc2f903ba0aca049c4990f661a3404986790b8a22e2049c4990f6618b42f0868b0d1a28cc0498a2b0e16199c49688b9134a27641b484970eba156c511815f10fe4c2c83089528ab718dc2ad86170cb91f764ab918b11791f3634589a6812716f442e40918122024c00a91908f5703141f1479d80e604a234ad42d09f908ce119884f106e185c34a88590f0b18d432f4737897203e439b851c8e43030c12046959082213c11988370cc61a5440e86170a9a197c31d87dd0b7a14743d887790e061f3234ac6170c72197a343c24520a511ee1738686846708cc42743898c7211ea119c3890466210228ec4b91fa508ce11987dd0a3a1844404451d8b4e00ac014851d0f9a1da4390851ba1b21c0a119c02500522024119878510461da47d887210a36216425f82f122d1146e331854d0c76197c3e6879d065a1a54900881c8713210442787eb0f9a2904411838909261fec42c8629108e168428d87691f621c843d592f1203a0b843ee81ad26461f8a3fdc4c10ff620746a0854f108d0e263e68a41104619a42838a4510b245a43fd82ef108e1f8c2d08388948b1f3452088230a26291440e915d0056009c33292b10d3249342598d68948b29143e64a4194822164372881d148b1a543d887790ff643648014a41805212fc8b482f11012211c3ee86111fd1146e014802b0a9e146a1bfcf9306fe305a002c005201d28fe0028fc093af00144eb4a3d800a4d2a51dc00527bd289e0029020849b00141264a1d800a3d9a0cec005033927de0028fda93df00148124717800a1c5a4f6c00525d52786002906c93bb001491e476d800a1db24e7c00524b5272e0029230937f00148d249b1800a45b24d7c0051d05267e002919a933700148614991800a41724c4c0051f55261e002904492e300148114371800a0dc24b3c0052031258e0028fa892c300147f04021800a0082036c00500d924a60878b1491e324a44788f1106fe3c32478c38311e124a65f58be706fa2f92492c5fb0cbd248e07c836907e202641154917a1c617ec8a84687835e1a1a12dc70104b524460fe81f917b523f610d81ef03da04a216ec2dd05ce0b84480437781020dda470c66d276d1a1e343901b0f0d228e0de81db0cc5220e2828613048a1aba428c5c90371212e16d8ea28e4b128439247cb80061f2a424c6691095210e17291768363071c0d8427f84a609fa15ec2df05790f3e01483ce80b30f1c02c40b38c7e02ca41cc3c3169910762e2841c871b170c1c648318c1a454a0d9c1c3036508ce2d3823284db1854136451589861452416c63f189907fe32081fe904b16dc4e5481f8006448a40cc00313c1202e001918884f7000c13d461d800618723fec4c321411fb600191dc8fcb18f4a1547df896e228a3e9c66922e11f3e16f93788f9709449a247c9803e4d1a3e2c2eb197109b6123826c8f8318548d645ab8c1e16aa3dfc971009d1eee2d193828f73083c98746e991fa277444193d1144d1aa68058a188d370dfc5df45e58d122862297c22119a5) (ReplayFast.packedGroup 6 0x7ac0104ccd89c6139c26f8e9689a313446664ce583320aca66bcfa309da3a8266acea10272304497a8c2299a70da485c9414999b137c2738e9e99831d7c22c4cbf9ac63cbc1348ec6997b24b44a98c7d917243c44d248d991b231f265dc479140d319e178905b00be453c14b4c5f9c2a34040998bc094ab248415388e68707276c34589de86fb013c1c1837d14a931760ab8d92983b361462f814b1c09053660e814d029632da60ecde102a231521a6c04f069a0d0c5af4bfd87de4f0a24bcfbf092d2f2e00b93e68f8309143e04b5792a60b8445c4b45932e1a344d54b2f965e3172565ce0d18ce052c6c64a4b9596292c0a78b568bcb2d1424540b58bca25645fe8bcb0ba202d25fec5d517f917962f28c1c997348ac0964c7781ae46d2624c3f31f8914ae6248c7682230444295495d88ea257256bc11315ad263e253898e81d30d1c07447fb89624cfa29cc62f0a710af625882bc8b370484559439186b61fea0e1c59b0721064e0e1819286db0db49e4485183ae21423f2c5c70fc9071601c81c493e742144f94cb585ca3c12000c02900011f4e2e387d2832307340c84a3d8c8628f264ec68d1385326e499868d124115662538558979f2f3c4554c99992222ca64bc03b006a330a648c68d1181323e06483e698531594905448188f212025bccb79028230a2642c287050a36e25e7c8b308ea22ba52cc345200120be417885e92b33c6c52c8fa0917f3a1c75081431a290b766ab813d1afd0b6616e88bf12b20b6449848bf85ba22fa520cbcf148131969259107053130467238e15027a39a25d8cbb119fe30446764bb19762319409a8e1297632ec46848c111aa92ec66328e4484ab42d40df825505652e660ee81aa95ab35546a382651a41273e4e78afc94832e6409d8d6c8f472b543d18bb1028233b20d5ca410355061600b81851fbd32067e59111059131fe06891b481df03bc0738d2298f7252c16788e6988b260c23e8992816b175478d80b502b23712619c2ef0b212ff60ac8c32963b02b45758141182d2bce5798c80800f04cc0034b15962a2c746228dc28daf2ff42ea86d697fb33ec5fe8e0e97d7186c90286ee97672fac5d94c1d983a36f25bdc5d10baa3c2228bc3150a2d02de05880b701562dea63cc25f004131ce22f8ad095770b9455d4be797ce3a22632c1431822381a36bc6d71c052fae5f58d2f04ca345a3d1c7a315aa04ec5c54bb78282050c5db4c4d98e231347294bc39a0604fc5e14c5b8b62086a626c2251c452c065808e0e988731446528289192131066c78c6902ae392a616c94b0d1e255a58dcb1b12411f3e1f887ce964b2f4c70945e58baa2c92056c0ad0ba6179260ec5d31be92c6e347892e95d72c6c2e98aea982f30b460e4b5996b2382a54bca9718822c0460b4c2d8baa30b2620c5d5152d30ce64b85d3199930b62e88f18983b3c442e98f9e972f3b245cb8d72982f17547074ad595aa384a58fc56100d920e692f88390ba62c7a608c137027a33da604cda302ae31f25f3cc0902663572579caf317ce31625edd333203d243e2c6890e95bb094c56e4bd397a62f6c7224c01828a2ec25e9c13d17a52ffe681813317852ff60998bba91b3236461e43a38b12165c1d14bef8b12165c1d54a4184f6290413b4bed88be12324b3c6030c02259a4f6c9ed04f52fae5d9826b04ce3a9a57fc03715fd2f9e0a78cd4940328046c94be588c2122a428c17f10a12b563d18cfe8f431e8456a939d19d91b5e36b8cf297bf2ed40998cf497bb0b3c4814bdb82762eda5ecc5af248d2f4e09c8bbe979f04cc09b8c1697973c4c64b81591b79060e0ee8183050247325e3c20b0426167a5e2c5890b32086a5cecc9501192e362c59132970f161c99b4ad1973a2e1c5688b8d028a344a5cecbc5027204d409e8b9c978b300409b813b17252b460a18ad1179d2e1e5e28ad11a110ea62d883a891b304cc09b8b8691ab23541e388d8934716dc4d14bb39d523be41348d3096ef24841e6890894a7371c78e828b1da123ae2c5938a8c27294c61c45178c26145c9fe876891d323ac2ab88e887a30f4450c46618cc2341468382651a112dce5bb8b731aa209a475e4b9784d23cfa5bbcb7304ce099468e4a1f81de3b12438c5a510e10e7e83c839f143d2dce75b8d4304d63c7a5b7c03b007200d46474131802e04c25b5c027005600945cb4b67829a052c65a4aff80762bfa0d9c28903652d960138029004a2e3a5b1cb631e5237741448ee496c72d8c6e582851b692d8e143828b1da92d56143828b1dad2b365668b548263006c0984b5d804e00ac6b2405f8c82017a4b3c0e112cd2d4e01b8b5296b331940a58d8a96af054c620428d98a20a346ee43b7876e3ce25aace0918b6055c6c04b53807200d46214b4f808207640364b4d969a36a41358dc68cc3198413382691ce12d3613382691b552d1e2dd89ac966f00d462a4b2f9c52055c6c14a7389ba29ca595c8bd0d1e22ca295c1190a5520be346882e959b2b340a8814d18812ca60cf8276964b17446e24b2383ba09da05acc970ba23272056cbef0ba22f9a053c0a7016a02b2590cb2118f102d605880ab16f102b65e580a518f1029e05680b5014e2e0a590c28d1d112c760a5814f19352c6e69d85d11a652c566398d9902b239da589c8550d12217a585c1d102262c2a587cc2719da)) (q (ReplayFast.packedGroup 6 0x4442529cdb114a6374c1448eda905f20bc4264e83a56225843314e7f879a354208cc1191c21385e344899497ff2ffc70b4e7b896a28ca21ac6390f4a10d273bc6551af939c645e868b11812f965f284329cdf030c7374bb5976a04fc67a4db194a60a1c1428db09747360409c8ba29cdf085c9aa4e618a8649f2026c0f301e201840264c8597f605046a54b5596aa32146e64bf19a7a2fc40a08f22984735fc09f8c229ca704ec09b8b749b6b23046da8898936310cc71186051361393e31c8e0a971705145c54e4d87e610c421986431f5d381670281391769349666f8d25051634fa51eccf5026a38120f9c1f31479354e08d81131aa5392e0898e4a9ad310c421986430671304e60981331ad1392e0868ce088df165c2374d519aa2236a6aacd551e46452c44449af8862010c4d74e238bd617c4219452f8a5e3bda704cf9b1ae610147c64c019c722ed40a08cf497a7245423e891e964b2c945e98c011c0d0d161a783451f29346668c813d026e338268cd41f1bb1046667e81331779045e7118e408223044408c81168053009c0148d18822f39ec08981171a211d461a3834b1f090f4e1a783d30ea23822718c027005635a258fc55f163d322e1a783491eb92e4601c803519152e3e330813502722e441328b8e95cb2b9468d82651a7d2eee09c8bba830b05fc0c247718ee23c82715c1df034538a629e85ca9c47383c09a8cfa8f0f1e1c7244e1b9156224c15b8898896b12d44ec4e0d869e1a9a705c0f30f1e03c2704c34f089522260fb88971111071605481c48ee3354c1348ebe87433dbc20c8dda842f030c10b83a0830f190414b829b030e1dc2701c12121cd00b62d8802c96ef2ddc4964e019f2610646f84deb942603c41fd8fc4878b0f14a104dd791fe1a2c47d4dc5827e3dba2decefd1d5e09a469c441b88363714469441b85a60b3c4374415882a106c6eb42e79c72381409d8bb4852306bc17385bd0a0e09143158deb0d5e4884378841b052122a631588a892f316044ce45dd92f21a244bd408783ca0da433480870bbe178c7db9414810f0da433490c5010e1d742ee903c9beb1a244974deb8b8a0b9c122914327d536f6980866284e7020c0998273043122a63168dbc913f23fc169888490ef236c16988728dab238c16988768da3039c368873920bd081e24386d5040d0aee16782470c2a0aea382d3b90dab1b54382489d913a11fc24388a8913b227c23e889c881327ec20489b6836737647918edf03663b026eac39f26b5372e46088b90d1222f26e3d27d1821371616782d110d1370ea0b8a089b7b188448c4db59126502445e4385870a269a15cc2e10571362e1238d8a882f3d947b184171ba936ae0d6939a9b531a244fd4ae7862a0d941e38ae6892f0b3c24b4d9f934a1a244d34d8b81ce4f3a428c85104f9115e2bf845690931ebc3d6916b1091022e308808a857719ac15d4d6b95520bfa6b3c6530caa3caa681c07108d52f7e5ef8e048f3f290474947879a0604d470b449785c2125c3cf42b985721e1a423c8471e492f562378bc694df039c5754a11942229ba15ccfbf05712f469ca87a0942329e45e88135173d272e50a825f8ab628420c4c1f104be0622237c66f0b16164c1b79354874f013c18683a68883272c237443f887e11048aa443f887e276a5c9c60323fe09f2477cb9311de2f5266ace4f18bb31746364a73809e0c345f748bf99aa29cc45f4cd594e63a7c26c8e96833306647084cb398d639340ab8d90982318ec32f85f3053930261ae8a7e9437043c08a811b19bd2706128827a93333c1c65982211dc11f5e3eb80f9100522fe27484d51d3513462748d9e811f023c107801708910b7606c829302090666726815118d5065e5788c3e8017002c268849e8017132c608800b0996065c75088bf14260b7445f80d11ee6049c999802123b206640308cd4917f35ac7b942dd9ee631fc6d4419983321bba0cbc00b0996134416e8447024e0494999802114361bbc0cb8199117e47640308241060122fe12990e31f310b762658a13133222fc0a182dc8017134424f800b099630424b6c9ef04f5002e09684d1093e2704268800b099630246c58f731d0e04ec60141f783ee359a005c4cb2666134488789c11b1625b424f800a92db45140d0931d0ac64dbc10a92510751002e999896d06de16c400583a892db25b47508f731b5304e461149c189a2127c26884cb18f6284c4e08f731ede100c6ab49eba332500a4cccf731d0e284c09b8d56893f127c4f584b71331302643d82d1129505360a68c091d15366e331865f0c2e482a6ccc199101536365098ad09b1701cc3ce936901a227b26a6c87b05a6239a4e2c63b20fd25b64b6848713850cae033919683ef07dc20084031a990ca6195832900d64aca4e0c9c5193a27026c2c20f17311c7e062871f22220a7a6c1d30f05f935de17090609ad722fc09a8d7e9a5344b43468a0e9a47348c6944d51859e24f2461cbdd118534ce24189d89a5f0c043b68662895f03148ea406580ca12ba694d13f1259348e174892c9a43506c4364d1d8006481a68bc983115626dc48a847b13a5344e74e8df70296333a685c2e305d2240a4cac9951471134626584d09a130b8c175889899af504444c4b6989da2da2666cda31d26106474e44dd999a3a62268c4d119ae135426e8e9c99db) (ReplayFast.packedGroup 6 0x143428885ef008a042c57691a720fa0acc5438039161a49bc079804d00d207d43518413061237544d943cf879e0f5452743cf949e01144bb834924ee1664301850b0b1214342888839234e4c3c13e81f5161a2a3459388ed154e0f3a41cd277009e0c34285850d0ace20e457c89c9158e2a2402f8b39026a2a724e4d2770a1614344e44af9a4ee14342858567167e2a9e57e8135154d2bd622f848e95db49dc285850d0ace20e48b94ae180a601440bc4929880224a2273cae1009d137e2738af509be2be2273c4e716d12b86200840715392b3e9948b6c8d47013c01590830d461d4c3618b09162e4c545b64803809e142c3f48803062a204a1e7cb03079e2c42087c4892521042e085810e8693013c1a4834b16c125de9528976958f013c1869272955b26f44c189d31a8226da555cacf158d2a060ef82b294ef474c5254a5194a212ec53b4a73965a2bd2087caf5021e2aaa01cc039006e2ab2527d297158d29069558ac69477035c3ce4a0d941a28624c8c00f132114ce29988149053286441485511055226e18d8ad08adb015c02a856c837f24b42868511037e01d444d499180a603b22a0c5410acd1d4600d80ec885b10b421388188d170d3c3a8457192661a2c4974429963624b21e8c66f0851005e1e880170c06166452082c487a3293c18d801707a229cc97b93d30b6203046d88ab300a644a481b8073191e443c1779249222e03744c8812b1fd628ec1d292fd0b9215c4354913b087e3e92539c017221e295617782fa87a30f44527c0172356443a521c0c704811a5e5c38215171a1a5c0d346ff9c0a38ca35aca4f14862bb409f8a8087a30c6c00b8d8d01d640dc8948a4114aa031c887905b048215bc0f68fd1191e47941d286b50e260f4437f8e77027e2fda35ac6b517e1295600b82f914830bbc88748d99bb2055c65847139ae604fc60d46b59eda15dc7b4459b9ad604021ebc71307ad11de46c8e5316f1017e2e98ae0802f017c00b847714e50b9e04f86571e4d027e32a86531e41005e02f8699002e29cc11f93d705ce027c8e9866f221e2984566867d17a9027e02f8a73047e4f5c17383e900be4f5c34c910f013e2b341788a4118f6286432b848d8d6a39e2173ca1300bd04ee0e682a880bf295453980c7166a04ec17391d305ee44a4887905b00be06f424642e794e6295409d8bb5018e2cd417b9129206e443c82d809f191e15bc2cd8bc305ce1744620413b94aa29cc0638b3505ee44a4597930f041e443c82d805f148204ec63d8a4911cd2cbe85b8a7314aa031c59a82f72252443c82d805f148204ec63d8b2e94ab005c5e48a551762443c5358117147a0bec2bb82f11c86290463d4a55802e2f243ce80d7221e319c52a4bc998e61e825a0cd870296318259dcd09141d2cbe6428f5694e70be488782f114ab1aa4520ccbd0d1e2cac58d895721e2269a4b3c11f1d25225632986571e61166e2cd8bb49113076c6f6479f873243ea11cc657023608e22cdce411c8615de32b8b40888f2edc67b43ab8f3e29046878141179107ae068879c802f0eac00b80c7166a44a426481eb20b6017c2bb8447025a04ec71e8cf9027e2ee22bbc3ab002e031c59a9129099207ac82d805f23a604b47ee848d9d1640dc6478b1b196631042748c7b14a5111e00b83ab018e4f5a1d5c2fb03d7005c0f5812d041a0bdc264866d0cfa111a0f5c01705ee04b41d581ea88ef2aa407943e99c86384409c8bbc8757013434c801705ee082c8e984c90cda319c33e8699025a122c1d58a0114c20a7c23b43ab825a137450c8a551839083617b87a083d7122c592413b80ea2c6c16d8c2c80eb22544964017802e01d40f5813b025a0c0417c8bb50192443c178820c827704ec0f5438f965e175462042e79466195c65941eb860240dc26481eb00ea005c17c82f1191e04b45da820d825a106c7138e410baa01da03ac017025a01d4246847705ce0e3c3d18e2d019208321c7c13b05cf005c03a8477091a04b40f587a31c5a40dc1f4820d9cba17548968e4483d74f5c1804077955e23da03ac077002e16c40968301171a0e942458e2d1c8a0eac03a8bc30367174c896407780ee04ee03080f280ef1a642d884c90cda005c09693d705fe19f42458a7305ce01f450080770cae137c50c4077977a04ec7084075842a468c10d401780ea166c264866d06020be489492d105e219f400b81b722524b4400b81a3018244448df92b70836122c1d28b3b071e355203ac1f50b361324336812d06020be4894903701820bc433e8b3503d6123423b808d1cc2005c03b8075036e2afc0d392bf036507ae18080c102f2014c26482f923a62cd433d867d05e240dc89481f50b3619b4096808912ce122c73083a5041a3f7c0f594231c5a06cc9328fe3111243f459585d30ade14ba0d9c12d1c5a305c2b785311d0a44b455781b2841b16c48e9812d041a15dc85a838f1c5a2224742c5d51cb922268968aaf1111305e37f8c171465166e2cd83009cef3a1432b8e769d130054078444797623a24245844715bd3a4e08081030036036490d4e8f830a06da745d12d14a624b25dacbb51c653a2610b848c9d0f2dec7b585d31e012f9631c8be49ce339c44594bff8ca62ffa742cd450ca6352251eca3d1c65393634c8a1301e601a47264e619c7238cc0a18cf4836b06d47304db183da))))) (q (q (q (ReplayFast.packedGroup 6 0x123c28084bd097e080e247845f11ea098c129914901220b2c1f49115074617746cf8167078e2c02053c0c3091e19bc28084bf08be23d439d820313d6500c01c88f501e203cc083801d00d20cdc00a8061013a023457f80a70c960a0c31d827514ae0fa437f868b200207345808e19225a354441283c7067e283a101c039091e140425f845b08be124c47a873b079e098c40c82532292187c31b809123ce0c041179039058e0b2c159905105ae078c0c581671602268c101820593560f1c4bf420390e219e415c87b10da60f541018205174604e487543d590e621b4431847b10f9098e247845f11ea03cc0788061002a027413181a903da2aa21e7c8f51389030e24780c3097a14021e4c4bf0a010e4e25d84b9120d0c9607384b9010a2e7a15cc969078e2632061c2b9091e140422f84bf01862f2419289c11cf60e9c5e88528864b452456e40c3891e117422f866f1792030c13ec03901720c0451e827d0a522f1c2d9839284fb283c51c86571c85030e01c80b9091e117422f866f23520c9413e852903c2030c5e38b59161e048c03685cb0aba038489b43a7817209f454b43a3947239f44ef43938bba372c6cf809906fa0f1c634437d93f2254c02288f686c32aa4825810315990d4e0b386d7064b02e41924309817209f452542b985721404247845f0f410ae615c83010427084c29442b98a9a123c33784730a02117c25f84bd06120d4c17d83010a52083c53885b3022e0ae48968a0f1aa20f1c19f43538b2a123c22f835185960d362f989248693175489242b985ae16cc17a85cb233218ec2ad865f0c120ae44bf89df146e28a446088ff12b643dc28b42b9867e0ae41a4895285730ae41a687930e1241543b787b50d421d9c4f8434d9116011445642b9930626dc15c88aa8693253c4a18ae712790cfe4b48935008a235a192c27d04c50c2601c8e6f060109f6081927f0209098e54b8166839f110481d41c9894244d20dfcb5d0c25001612980048377099c585410b8af21142084c62f22f1035625b8a8e809f11e43f1404d9c46196a022c2e3152900e60e48039074a011201cc04d008a00e4027830d0bee163c1d184f70cfe073c131404d8072072402285970c02425c827846901aa4f4c27b84e706fa2592022d2770a1a013402080430ada01141a98844808b01344c8804d008a00e413e84e714e61384402404d8072011493b850d0a16013426f8a0c809b2c3401c89ce808b06fc267827d007249dc2b68043008200fc027830d0bee163c0dd810b17de0424022804d16a210048e1881c808b0d34022804f00562db4562892916bd09f658292770ada010c020803f007214345b88b1916b62bbc29941cfa4ee14342858567009e07240e784011baa2db20e7d2772201072693b850d0a16159c01c8dd516e106fe01c85030392165c28585890a1e06fc0e7936724b22aaa0dfc03909fe140c0df85f70b1e483c26092770a1a142c2b381c90b320c24096931b206627cc273804d139d06fe0e48263037e23d4192827d039f23d40e74309807249dc285850d0ace49bc56f84e7188a26ec02689b51a8227420e7c03924ee142c286856713e649bc0e7427d8072165c28585890a1e4d9c92c904f0999073e4bd848713b506ee01f804324ee15b458288031366142c0e7810a807309f40dd8ae1007109f60dd803924ee17dc2c784f50cfe2c4c08541bb807206ec13e92770ada010c020803f0bee1804285850d128a261440d8811102620542a884d706a509f601c800d04fa4a6c01c8a4105b3117c84c427d837600e493b856d008600fc285850d160a49b440888291365073e5a887bf106906ee01c810b007a00fc93b85f70b1e2c4c907909914c1042e58292770ada010c01f850b0a1a205c419883d144226ca01cc10b007249dc2c785f70cfe443a085c1bb021600e493b8adb221d042e08581bb24ee09f401c85990c06142c28880170566469c52081cf058a42da0e7c1cf0611042e01c9277002e09f40dd86030a16144416c810b148109f601c81bb24ee180c2858511002e1ad48d3827c861307242fb86010b32117c85b84c7230e2b4a0ddc1bb0602048401c930715d90b6601c9259074e2fb20e7c2ef216d06ee01c92770c0609ec00b403980720c240e781bb0b1e17dc279867f04c649dc16c4309807213e452793050d690b6616c8489202e2bea16cc4f30b2e18042478471285a47620e7c03909f20c020dfd2770a1a142c2b3804f22023754567410ba34e0aca070c83b22020c542ee404da4ee142c2868973139100e601c88f501c100e601c80e1264200e427a804d0b32180c16581bf15da47fc17b82b30836163c2fb867f0216098a0dfc5990c060b2c2fb858f0cfe49dc285850d178a41f417b8567037e49bc16c8b4b0ba22d0a070c04d007213d44e38aed172647fc1e4404d8072180c285804d01c21a645748aec81c300e427a80e082172cf433b8b3081c3163c2fb867f04c649dc57682f707264402026c0390b32180c02693d309120d4417b8aec809b00e427a86010bee10cc02688cb024249dc027830d0a161434287856715da266c19f8360809b18042fb84330b1e19fc13186030a1a143c07081cf067e2614528898c807300e41d3850115ea290401cc3cf0a16144401c8699019e2bb48d3880a80730f3c1a484cf24ee17dc30185fd0a16) (q (ReplayFast.packedGroup 6 0x1afc3ad90590e721d7439884c1032610241028e1b2262065c3b58793057a4b1c48a4193934e26344c18ad9121106062398501092608a43b090550d7e1d6c82c875d0e6213048ab8181031e03a40c99131032e41d48c54197928e240c8e382e50fbd064e44c8cd727ca224a0c7c93d114a35443c94181a2ae18d4239849304521d8435f875b20b21d7439886df05de416c0b381970302063c3fd832d0326246c197892a83270264172919302d2348407c8fcb136e238c9f490e901ce356a0c7c8ad115622dc06a8892830308a43ad86f3131a064c46d88a504322682074c2f105f5021e0c080e900ca12246e1818101d2021c259847304521d843af90550f6612cca058d090cf2178431087dc810f0604074850108e612cc114875f0f66059c6cf868922b624bc98588810b4a021c45e40e9874e18e432581810826019424490a7099e11cc8ae850101d226f4411882711ca264c0738615031e252417182cf048e4af435992630e0e05b40b785df0e721bb4371840b04da09c40e69390831f23944de80e702fa22bc4c985c30926247c7e987af0f621de439886df11ca0ba431689bd0132146c502816723260dec43c832d03da441499691cf0352280c1ce91d30d9a30d41ff8c3a82fb19c447289c526460bb412c930b0f4a23d492582ff10f21fac501818f1a0a346c0a88cef21c230aa074c3a703020194280847302fa124c8ae864b0826133c114875b0ec21d7c39c90550f6608ac12685df0bb21784314867506d209bc95e89431132039c37180e917f909be4458d7711a5093668494148457236c8c6893c82fb1404249915d0912133c23982290ebe1ecc0be42298f2a460c4c1417d8072059c2db8671092618e420984731fa6064c1b4864d0eb61d8439c86bf0452177c2ec86290cea05f44e2932305da4c2c33182ff01ea23d4215896b1ffa0cec10b822b02c62f9c6ad83b10266301a0bec3690926192c48a88cd01ce1b8c5fe889301d30d2c1b4817d01320c0c199822b0e361d3c07442298c9a1d743b785b709263f4c33891b11126096498586630f4a15343f5888b10c6160445a41938ce2236c4c1890923060964985875d0cc61e94439876f0a9a1fac4bc418180ca277c152848914160e9c23985011356369c3ae86df0302256c46080990b8e0b7c0f48619045106067d989df141611cc4d58da70eba1de43ad8369092628e41bc8193126628e451b8181061228c20c9c9330c4e1bb439c89df0c1a282c1f790a711fe44dc2d586e3054e09143668bfd0a120d2c3e0826f06320b4c44f8719265a07b436494070352064c54241818072190c338800304a62064996824d0e560acc21283f721fa06042a491db23e50a96032848914160e9c85384730c72277c1f78413099e457428088ff226e124c4d5861506d2369c5fe875d0eb61d843b787310e72415437182a51266198c32f854d0c2e28a42c088852616256c50793c511810a964ef88ff0c2a0fbc1229143054a256c50793e4854b19c41a5913711fe192c152844b0e9e1c6c1f487fb11810fa61818332854b00e4083816d054a4aec68343a780ca1224266850086c321247e9406587d201921a9ca2d065e27ea101c019003e0dcc4b140a785d622f2032c50100ca123c25e8203216e124c1868473014e0d4c1b08a3313b2254c4fc89a50c420b8c41885c30e7a19e21b0c48f097a0c3423985b70d1217746cf895713f61eec17187a90ecd0d4e1b08a36814f019424784bd0926080c1d38353014e254c4fc892d0c5609247f688b8814f019424784bd216e1104053435380ca0e9c24784bd040642dc51b897f13fa24cc4d580a701f20f1c47a8d8e840701941018500864b276c4bd89fb11f60c944404203891e117c25e816706a6080c1b085dd1b3e0f1c08b436192fe26ac1d183c71cb50d4e1d3844106a611447e5836088a308341a6852904160b2a10cc2451085040606b8ff5244a0402053c065074e123c053835d2416472c191851f04310e9e31d8d9a8433007422881050246266c54b83a7222a0862228c7a10a520e9a220c66306ba482c2928323003a29c407843e98a0212fc24743d58bce04221e7cca1191a0a2462540878b860bac04342e78232195c5ef409f813e0b9c7b843c992fe28a444288ff0412277a19fc28301f240cc6d242758c4609d2184d3e1118108164ab89fb125e44ac45e419785de4c2c8d08c6701ae166a087c54f124d02e60cb936480cb019408780b9040a140215cc8f501e603c4509806104fb005404e8a4a840b28cc247845f097a27640488e368173043c05c8065040a140213ac5b50a69098e1318d9d02a6053c6294263a2423a7a102c8f5091e117c25f826314ba08140cc426391ea17746cf8a5d078e06668258b008173043c13180b90a0227040b38e7a8173043c1318065091e0f24519850108be12f422e827d02ce02e413a8e7a817309f405c81990ca61e1a13ecbff023109d6176848f0cde09f2131c065091e029e280845f014d043e032866281870c2462f40a78f0e174408b40658186029c131848f0a0212f425f845f04ea019408783a307d1043e88085dd1b3e0fa404883c71c822eec7074091a6ea28ca032c091223a01943ab810e84eb23d407980f100c20054046809d04ea2c0460e83e90cae28cc4be83c7135109d62ee8d9f1602170c1e3837c84c7) (ReplayFast.packedGroup 6 0x21a074cdbd0601030e12380e70d6502fe04c84b72746195c65440a388c6407c1bb4065882e10541d0405f8146122403284f300b2039402f90ef21a250b40818a4a80bf01942798059017e028c24480e5285a30cc868910d2146145413180c307c60d7c579805f0ca62c545198a65073e269c51688bd13f6255c497914520ea2aea061c0cb02e6063c58a40bf80ca016427990d1014612248529169285a161c2ca859305e2030c05f87a508e102fe98290a3017d030e55a8662817f45a417791570a56086c20d40a380ca016427990d1014604b452588f5091e0e643d040a389e630ca02cc0e902aa05f4080815502fa030c02c806509e6123c1e1942d0146191c1ce922501e60cb41ab83e3017e03843108d9f0d12177488085c306ca0ee447b873101ce1ec468a8c3f02a219e2051c0a301c312ec6cf40a3a85a123c0f98209144d016603284f312f6269c1b284bb0b86214c4ed884f091e199c1e1942d1466168c10c82830c8e0e7491280f311f60cb41ab92cf0c2a039c02c83e322f61eac0c080e1173e34545518d390e5e1cb40518311010a29e40b687810dda220486581e30b5e09ca10cc365097624bc31682e9231d07ce34484b4818705f40aa80e9018604062448dc28187030c0be815500ca13cca16848f02020ae410c81f308b6367c34485c306f907ce989919722021a240488262820342b4a168fb3094607cc7a6835f07c61eac19b80bf05ce04042254219946627ec47d85b7008a255c22d930b260a0c920f9c9db146625ec4fd89570b6e0b8c548876711021ec498b880b0ede10f451240c382aa03a403280c3091241940f940c380ca13cc0aa817d215a50b424780c304134c148ec8a108187030c51384091cf603e46fa417d82aa0194279817d0432122439d845107120d5c39d83f30cde4574a1683e322f61eac19d90a301fe018c30b84710036069c475827d1306257c46d899d041221ca10cc06502fa13cc8ae86391c160554074848f07ba0e2c1ed83970732264c10c84bb025a317a0bec06501d205540be84890cc60d7c8bd830082fb278c83881f3233218ec4de88e501ce264c0be85c3008a25220f9c9e309e6247c07c81f301860e6462f88f51b2907ce07c930520660cfc5d781391bb505560748a0b02aa019427981f30c8e48941ab839d226e23fc2798e4d091225fc2398a370b4626ac1f183650b7202fc14a895b0792230416f90fe879319ac16b92bd11821c240f4809914be1d8a14ac8ff2616221438288c083e7019427980e914160f240aa899514721224a1681f32146289a0f9c3f303e64c4c225415581d2282c4ef89fd07da0f241d18a39091225fc03284f308e6103c0aa8295274228a418a84850caa3cca0aac9df11fe0ae489b8d111af62a6c54f81551b16357c176895a852b19bc001931704a228bc4428085177a30845e68461029e05541268bab052a302a207c3a3132a289c989903304c50f260748a0b09120194279840f0e760f24228c0fd1a5d0f261c4835722ba1cec1f9866f285a0f8c3d5917b0676428c07f80630c2e11c400d81a711d60f22207c0e9141612244bf89df08e627f422891990c7623fc89b865f0cc6185430b854d14520c5435090d3081d11464fe80e91416122403284f3126603e44d5942d096e040c0618da5260a476422844a3a6d2080a22ec2eb0e650b9e22e88f505cd1176868844a88b727748244451975e04cc675444b84c6195c623427d857212ec62f422ba102428a0f9c47120ce292a0f8c29d024629fa0c7c05f15e506066098e908187030c08e8d9481d3019427983c303020e64074844f025a112c25981f281d301940c083db07ba13cc1cb838b078611cc0c780e903e2112c25982290ebe367c3d9822b22b624b20c7cfb3089e0f0c239844b20ca063c454940b05f60b5c33c87ad204e08a20c7c44f0786112c8328399031e114462f88f504fa03c2228c39914262842225c9df1356008c46043d19cca195c71d403980720f42216c0390859085e01c8216888700e473744418072380a212c039178d0ffe01c871e87d300e468e43d980724f321b8c03906e1070e01c81c2874f00e4470439d80720f6219dc03916910cce01c9426865700e43a1431980724c0a184c03926610bfe01c91de857700e496042a5807247d214fc03923ed09d601c869c84e300e414f407d807201f2069c03901a509be01c859e849b00e4303422b8b6e1a247e9892e843303a40f841f39c2a2f0409c8e4683e300e433886390cc6199495882190a7a2c7c2cf878f03e207ca10cd081217d08160f681a8831f198c8af830117d64c020c0c44f091d03a612c82ed0c8e0bfc14c829b01fa2d3a043c50722ea210a032c18f0302021c0328501091213044f189931292124c07488af123e02640f4884a831f060404380650912140426089e3238e140426089e31326124c177818f20b6247c50294190b7e0cbc08481af115d064e153868681ab03548069002831f25ac12c82f30c8244f48d0905b05320a6c19581b88303021c032848908e6140424984c104521d743ad87610e621de439c9055030229540c9864108220bc40c781970ff60d4c10289f9136e27d44a3853707de188c15d81ad2736238a102c32f12a2274c3c992c70579065e45e88b9116e128c13a418f934e063c6d584428327124c114876120aa))) (q (q (ReplayFast.packedGroup 6 0x8943e14157808600f40ab85208023143c288805105ee004c008800d001e015c28583e3082a1fdc28b81290a3f397c2ea8e2e8a2f05ac0098011001a003c3fb82ed05de1f544128fc310011056021800f001a00f401f8f97082a106407c8cc50132055c72c850702520bb43de450f8a22015c028850b07c6010c01f8431007a1fa43f88817078e143c6654511808600fc2188821096e1ffa285c043007e10c428585110a2e12b425b87f28a2f1fc4258880e8a2300fc01e800d001e142c0958043086239946ca8e5918de10643f8850f81321f1a286cdb106a1142e86685f9247e003c00681290a1648a4255450b8f4a4332255cb1310991276021803f1d2a369474f849d095504660768a10800f00fc01e8a4b097a0144006801300ae12244c88323011a2c3c5ac8119000e10143eb8d808a1313944104507808600fc7bd8de308323e02272c4e50ffd1406021803d0832052c66144fda14a28ca279c03d007e344a277caa10f610bce32082f304b2426a1e7c09905ca0f3a1d7c3af18a1139e197883c89cb0cbc42240a185da0282270c043007a00fc56544df87e619bc26ec6390fd5135e06e8c79025112d66cf89aa8947054c61844858b8a1d9a050c0a10f8911d607c8de888cb1ee4568428d96422d9c14644559a164c7a085c61507de18b4122810a826b38547238135027234045e088f514ed0a9688f91bd0c7e0a92228c6571c21112e06b911e8887047c21ec0cf01fe095c13d443b8a7a479a21cc6390cbe3ed4958441786be29fa183c019060e2e72207c179091204ac09680dd222d0ede07c840e87670ecc6548f4107623cf21d9c3b319460ebc65243b387660eda20ac4e518ad103e12291fa81273d141338d7a809f013c04985df0bce1d7c22a85830af64fca1edc17702ea01b21e6c97f12ea257c45086291f9d0e5e07e843486ef12cc0b141018202277a0c0c63103010ae645382e5121508a620d8e46808f011c84e84051f2d089e4a8893f1282350449b4217807e0104608419989820df20c0c5c1035e089a087cdf31e820a24777409583020e5c1ed810f012a0bdc0cc910d0cc6153492988bf11664fb450a419983020bc4336867d0986085c0c084c307b618d4087809505ee08bc16b865f0c12185c1bb8199045222b20ccc6350986197c304861706ee198c92982490cd608bc31980f90332270c45982b907da07a489c869f0bd1066626e845f033213a41dec4ef1b410dde4c18997131a26742828724845307a4843876a83030f6c04a810f04920c9417b822f05ae08a41bb818103d2462c38486df2272265c4c186350cbe017c30483bd061e26320c0c09506ee0b5c17b82ef05e20c9408783db045222ac459915700be0ef40c04377915e02540f482d7021e0924117837713250ef626084fe845308a44578a070b7607a41178993013244e425283cd0dc21a7c82b8791077a15cc86c85d68453133c117849b081e2f3c455822911720fbc3ae87470e7e15d42be88a50cc60f3442d440f893609240f4918b0e121c2c36f875f227208a423a898287b70b5c17782f1012a043c1ed83f59c3622f21edc22f049207a48c587090dbe44e44d382b713050dde1bb91388793102470d89831576274a1dcc0f902a10e8604c8c42842f033c10b4397897e0c941cb439f895a1f3a10ec5b104e208721cbc2f706f90e2e89c83690eb21b6a087c095064a0bc417b822f05ae24b41c5889303d2043c48f89091b9e2452087c5bb0c6a242404c91390dc21a7c82b8791072e24845bb84a5077a15cc2eb854d0cba1f9430b810f12550e2e1788095064a0bdc11782d70716224c48481e922721b6c8138fbd0626247c1cbc4bf06f90c4e258836906250e2e1788428812b0bc417789030716025431a832505de0bdc117839700be0df432f86630a0612fc26086090c2e15341e189531132253c4a188d3128e25242dd85050b420914319933d0f16175a1cbc3970cc6254c9298943129622fc2618899127a25bc4a443978c6a08bc4a9865f0cc6185c2a68943128e252c1f68633039210ec3a487450e7e22644a788d30b76168444185d709de2bda1c5d157012903a60748502842f40cc10b437d80be13fa10cc1d904310256177822f05ae0254886895112ae22644a9893d01324d7204ac0950cfa0bc406782ef0cda085c85b8cb92065085e17b8bb1041a084e221821704250256177895705de02544a8910d12a60df41c5894886fb12fc1be438ba21a0e2c4a38ad912850e2e4a984c106fb1a3c4a5409585de22641778957035e0bc42988fdd05ee08bc16b837d012a438480386551c390df60d7822f06fa195c32a90071cea052c6db437d9ce632240a58dae864b0bbc3f382f105ee0b5c3f08249211221143e881af0b8207a419283778db63ef4830436180be13f219fc4f500bd0cde0018a1d230d0c9617d830105ae4242188c11d13810b9e0f482df1faa3f5c86b410b82160d8215cc5070a0a272a0ffc1ff0c820bc4388939b04a20474428429580be140a13ec2e9200a456a0f1c10501b2078a139c1af0a6e40543c442638aaa350210cd0b5101108262dc877e83df07bc67641f38be60a620f1c0cf04f5063e7c08f77080a358a0c0c8ad11262264552888a82fb427c1ab9011217a0fd20aac0990dbe1cc489885d508c905463139194820310e451440878c66) (ReplayFast.packedGroup 6 0x8640ba82f7067e0e148a08257236e0ab425f83a999aa2f4c1e78c44855b110c063845519aa13440a1814519f22ee407682ad041e144212bc2f7070a4504001833f088605d406383a901da00542888257013a07741ed83f51b6a14dc5748cd508aa13440a28bb887eb1e141fa43a985ee0e148a0833f09ee110c063891704f609dc59185fb1b6a12fc340904b0482164c66a820f075222721c2c17502d6476448b881f025a12fc25e8db5132a22a47e78384851728cc145892c80eb0eec62080750ba239b463881591b2d134622a8e3c85172d8c14585d100ea359a145c4d1112a195c76c828b1ba114de2b186628a6b44044ef43318cee0b867aa8f531a963d447a7811505c20c0c19845339c8e298c71e43f7a24a227c34488fb05a622021d3ca3311f603ac1fb9249074d0fde0758bcb074f11245b985d1143d0b464a982d110fd0c1e07f810307ee03641d34305860a0c1a05dd1d3017514a62ea8d2281772c9411d80bb043e47ba292cee916aa37841448f2c8a4319bc23585f9053d145e110924118a9144e060802f1565144612b82b28a1f50cc159450b83be14948eb4391a3c60e4227fc1e100a1135e7ac8dd302b232aa1fecf2f02b232821eac1211fe2455c31a84408777394463181591b110b861dd8f4e847739145df813f19fd08ce55d80f9096e0cbc1ea418387960f7a02ec23f069a18ec331805d052a0d7c02f865f0c2e1e948a8841503064bec1f1836f0b6237ac0f8cfc526ce28ec0f841838c76197c30b866300ba0a5402b925708220d3402f84ff03061e9c26641838c76198c02e829500ae017c27f865f0c2e495c20882ab072e133202ec23f047a198c2a6863b0cbe185c2f6834d22a21054267864b02ea4a1417b837100a2258402b84d7030647341198967035a4ab41fe841301664ac4249833f1cc2142c02e889912a218a43db87770475017602e82e31c79017666b8d5105c2356c0a1805c8a17283c7218e1918c238fc7208d53039a00d405593908a1309fc19f803c84cb104c07c9033169a337c1328cda879713e402f4315a50a0a52104c9df0a260c5422783cb041250dc4ad88c1226e07b40d4932d239e474c4d584b1013230f461f833f0915082644288ff0b52141444f8a371182215c0f286cf135619a41b48208879728dc28285a111820f2c4d5431593be25fc18a88ff0a121d6c39c85068a133cd44bf450787de11f43714501895a48ea279c29709db3fd414c410b8966042a273cc231ee513966108dc51af5138e093811889c3039c67f44d78bd64be2268cf471de60a246fd44ab91d223ea049c0931edd12769cd82970c8e047223ac0b303fd116e9a4812a882b4c2c9918fb305da4f0417c43fd823e18ec59a84db0f4a198c32f87eb05560dc4900825c800f001c26b4361800e0d821bec00706f90a56003829487b7001c1ed4337800e0cda19fc007067d0666003819883df001c0f74059800e01621dec00708b5017e003805e8407001c101437f800e25b21b8c007163d0c9600389b0839f001c0e7400b800e002a191c00713d90bce0038370800b001c00242d9800e28fa146c00713ad09fe0038a26833b001c0ce4217800e27da0abc00713dd046600389e080db001c38e4057800e1db202ac00704fd014e00389be80a3001c8234043800e267a020c007133500fe0038988807b001c4c34021800e25c2009c00700410046003806c801f36c48f5400d801a13b4268400d877a37ba003c05100ae001c1f3805300a2001c0bc8055001e090417e800d05de010a007c043001a0bbc007805300a2001c0bc82fc801f003402182f32112014c028800702f200f401f8325051a2b3488b9099001e090c3fe814d0fa2138c40887f510562aec3ec400f85b20042006c007105e4224007800d025200f40298051000e05e401f8013159a138402b848b064a1ff402083e7152d010e003882e8027014c028800702f2003c006812902ad001e19184130232004426681190956085c1918013007e001c2398991109a217c3f0880d0b6e03e41f687370806346466c40078022085c1918013008600fc003845f09e6333428089911a31001e009803d007e001c5004323823200fc2558043086a20820abc991176104668448011097e1304009800d001e04ac28484e08083205c27387f8802700440298051001e0034009805709ea13dc4c881190256055c8448ac307fa213419180410cc642343c24323a11219b4008805300a200f401f805500ae0e3c52e867b160e15ac1a687ea80830034007812b007a00fc04a8cb3008239820abc4ab0022010c01f84350999046600884f709ea05ac25f84bd10420144021800d0026015c25582170232213440687e1090e1fbc0ab836f220a0c9c64a415790be268c7e1411989560144021800d0026015c08c846f173a0c9c8828043007e139423a87e08233004c02b8119075a44649cb41198026015c19187ef02ae04641e387fe82af010c01f8e011f3504664c88043007a00fc40387f90fb6382407c903f06fd010632b88548023010c01f843100a6014402b801102f20f9c0208119117e204208cc4b709421fd2020c05100ae00441f3805302f2010c01f8431093a05c440884150fe900460298051001e0034285808d0a220464285805700a20f8c288850f082a010401e803f0022141c0ab8c571b76)) (q (ReplayFast.packedGroup 6 0x784331400782ea03b4079805d05ee00240778007047a07740ec8043043d001e0048a4307b605d407780ed00ba0bdc27d835b2096001c82d85910d061a147ee85eb0bf2164c9278469025a1442003c175001213ec10b8a4301de03b417b8007011e082c25782c90145001e0ba800901de03b4079805d05ee01d4003924907c9001e1ed800909f60d5c1ad8175042e290c077805d01da0bdc0038fef213e445c2f592d70145001e17b80ed00ba05d4079800901de01d404693330a92445c7e591fd000d03be02b84fa811b425c8388c2280eb14d46e5809f07ea0bac172893080870bdc076805d0b2205d407983f70a6a372c1fa82eb05ca24ca004c0750086002417b808d01de47b430580a281df01d4021800909f205d407680f300ba0bdc30e80a30cda416c152904b1fba0a2c09d80ef013e23ec0ad88468277025c47d84ab112a3e0a077ccd705ca0b7c46140a382ea03b4079805d05ee0f9409d408d80ea010c004817501da03cc02e82f72782087a03ac0c703ba01d4108824080eb010c0ba80ed01e60bdc03a882d09a101d68db8043011a2f2c00f805d237a077417b80a320b61a0c3428a430bf2164c107819b0f0601d2051c04300ba0bdc22a83ba811b010c0ba80ed01e60bdc04685eb0d061342046c0ed0892083c0ee805d237a42d4021800902ea03cc06382f725ae0d5429982e08087028c17b804300ba002415c824d04c2447c21985f324923fec2c880c7157a05d407680f3063a47f4244808d01de11240c7934d058503be17b92490572028c004805d008613e41268261223e10cc95785f30b22031c55e817501da03cc11e92d701de056c194d0ad11fd056e04b815b02ba2d3461240ef9e9a23ec519853516e61744077431d8572028c004805d05ee4924021824d04c2447c21992af0be616440768175018e123c8389385063a3f2c0f691cf00e6103a18ec0ed00123d3447d80a305ee010c02e82b9049a098488f84330b22031c55e924902ea03cc22484ed031e211a161c09f14a61ba47af83f51225093602e82f724923fec338824d222e0b1c162844b0b2a388c2a38a6506790ae615c80a38bf6028a15cc2f7018e2af4021805d24923fec2c8800902ea03b4079842f237a0b8415c8fcb1902063a15cc2f700ba00249248ffb008610bc8de82e1014609842f980c7157a16440ba80ed01e60b0c15c848f025601cc0c7804121f2473a15cc2f700ba00249248ffb008610bc8de82e123fa008408c82b906150b8604f8a5300ca246215cc489018e0bdc8fe808d00ba010c21791bd00122af427c859102ea03b4079818f00820c7419482b91e9a139451984d707450ae602d82e102b6057415c83af189d0b8602d82e90725063e44f86d500b612e47a68f5e8147017417b84f90b224924004817501da03cc88b8449074d010e2f886050bf2010c0c7400980ba05d406382f703c2258400486050bf2427c051818f858e11848ce40a383c2002417b85f90d06031c0ba896109fe13e407680f300ba0b82004c1e107b6031c0ba896109fe13e407680f300ba0bdc051905b0aba090400484550662063a004d2491f96445c0db81a70bf609842a580090f9201cc009433181460bdc82d85488147031c0f0817512c213fc27c80ed01e6017417b8409014646f42258fef058e0b8622a83e5031f0b847ac40a3881201747ee80c703c205d44b084ff09f203b407982f70862028c5298065123a243444682eb0662063a051c409018e078417b82410ace152433892491f96445c0f682610b960bcc0518abe8a9303b41f2440980ba031c0f0817512c213fc07680f305ee20b42c88683209646f412085670bd6446c10784090a6714cc66b82e500b514ce2998cd71aa202fc497453397ba2322204c065081114466ea8e49189a335a276d2f719010e9e1d3889f224a135e6e5868905d6025c47d43a7813e0e9c2998257858e098488f421f883604ec41691bd14a6027c47d889112020b7c04b413b88aa025c78e8f5b0caa23ea04bcae514910176276805d09ae474c10f817501da03cc14182f70a220f6c1a082571b9612741f280291956352c5248ebb006a025c78e81130275095e320825683e717ac0f9449d893a372a288d1d300ba13b407682f7047a076413c92f725a2005420d9233105a372c70f8c61044a38f202ec2f700ba18ec52193c103c2424c8e644ed82ea0bdc8c28259058e290c9e084ed04f1135e10f80ed05ee05d407984d10e220394004833f097e106c0968447888e391210fc17501da03cc17b81dd043e319402e930b04ae13461f285351b960fd424ec2df05d6256a1facd4b1e3a039ca0688fa87cb44b41e7ca0f0d1223ec167895684af20b482d8e93030d087e0768175018e0bdc31d86470c8a19041f282971fea48cc8d4801b043e11241078257067e08ec5db83859716111a12bc2571c7a39448968a0f097236a212bcb3b1c8e057463040ed85ee03b440587cb13824f5424e40ed82ea0bdc221825701da43848ec82770f72207c13d85fb0d06115402dc4d700b604fc6078b8102b22ea2076c0ed05ee450412b844308aa46dc1dd415f800619bc14f837e81db0bdc8a08257088605d4063868320b645a4342904b0bf617e490185870b2609ec0af847101da090400e8e67041e01d62b3838509f201d21c2d367055b425c66a42578886) (ReplayFast.packedGroup 6 0x2be01b803d057e04946ec81b3175a1ee415980f0806f06140f58ce9007a376468c8da3006e02ba11bcd191b4507ae01e81dba6420c020ddc03d1bb2474c5d681b3827e04e467493211b45061601e81271bb20c0499092d1015e33a2071c0d103d623f201bcdc118aa02a401b80271bb207d406093d31b9a044c13381d101c6061415481c505063a3c6dc41859bee0d3c1a58df1072a379a071c5b101c637646e08b29030a145c6dc81db0ee606cc6ff41859bb2370462a80a903ea06ec32b8df680b737640fa8dc118aa02a49908ce91bc2088c14380c127a60a142d88dcd0226099c0e882370dce1bf47f2828300b606140db877319ad0a169908ce922264da4142801506450a1e0578dd8850b37643ce80af827e2eb2037c0af04461ab4037427981c212d425b89fc84ef17744bf4037806e2cda12bc93313fa26ac51488c101f202641b5424d92d2257c4bf8905114211ec4ba422592fe277c4fe8a991451087e1f8885c843b302414e4213a25e48ea105c54b25aa151a0ecc06700d229a433141d59d0a38b20dfc1bf01524b9a0dfcc93015e2dfa0d0cedd1e020884656419b894e3f4a061c2cf0185063e33683d4830f04bc1ec40218042138a027c499009d05e619f831a82c700fc7d640c7818e0be20adcb6f037d04863258e16819b199c14840c7800e0bea047ca290412282a004c7cd1355001e00380c7166a0022020ca0712a60af44d2400985ee001c00480cd0082023c214404185ee033482d87850c2e41ac02040cd8012001c06382f7019a0d340bc811f246a036e64d892c819b001c88740a38ae22482047c279030d023602b866280130024090804080130bdc047924905063fec0478009011a207c06682f70506028c52980db1b920bdc00380c7157a005c1fe40db84ce23ec32b80db0512377a066c34d05ee023c00391172252290a051c44b04ad023e051808d05060bdc04780cd20b63f7476981af05ee416c8259389134103be51580ed942a1a3451840cd811a023c17b8f1d000e443c48b813a811f028c0468283000e0bdc11780cd011e03b412494250e121b7c0ad80ef035a42d480980970b8a16ec47c40ef818e03ba0adc283018e416c7ee80ef966a294a076c28301da416c7ee8eb312a103b614180c711a6025c85a8a531db6047c0d7910f00862542066c0a3011a0024141800705ee03b40778219088609dc48b80cd1b6606bc4a8905b221d03be13388d281db001c0638b35014603b414180ef1fba0bdc82d8007027734a463d40ef814603b41248009011a0bdc077828904ce08bc8308709168e23da077c2671b6603bc6f286550cc623ea077c1c704ce044c6ef8657055e1bec3618d8901de36b49538ab103ea4bdc5d440ef83c2290c107813f175103b6124808d00120a0c00382f70432110c13b8917019a03bc6f28ddf0aee03b46ee40ef82d61954830870b0d7a377c50c84d502c5033613381130512036c50c80ef1dd6075415786fb09520334241813f1c42016c3dc831b14d903be773857716c603b622281a12601036e32b8ee68147002407780db0146099c44540db811a0a0c00382f71666023c445809703ba42d452991bd223e006c06d80d9034e137407640ef811a0bdc78e8cd70147001c48b80ec811b0bdc003808d05d20b9407680a3193222ea076cb2b1171028e8938784811f0a0c17b84430432294a046c2db05ca226202ec68d12b5010e1b886628013002408f8041800e418a004c2f70012028c141804104320bdc5498d3f1e6e001c0638d5f0cae010c331834d058a106c63d84e9216a3f746ae853f043a0f82021c017143213546b1404185ee028c14182f7008249247fd404185ee3f7482d8454801334f46a5828719c1001e06382f702d605d4076805d01e6001c19f84f70012492455e8ffb0082112c021808d0286023c051cd250146349c1448ce281470a1c1428cdc811f050c5e98893097e24cc8818908811b0bdc063817501da01740038009157a0cfc9248ffb09ee010422580f300b62334449891501ce358461e82251a55016e5aa852480870cfc0798a5300862f4c25f84bd011a224c49982eb1a96025c0a087b917f5010e46c8f5680830b1c164828d04c2003c88f82ac8013001c19f80ed00ba0bdc004804119ae2cec416905b097e412c8de8fdd025a0ea2020c009000e0cfc02e80ed05ee010c020882d20b612fc82591bd1fba0ea466b40418012001c249817501da017420d8041225a016c331854d0abe023c5ee88cc811f335c50785bb0c5a19e43d887790e0623cc24b895080b71524004404382ea03b407982f700ba112c5e58007025a12fc02d8043012e13dc7fd8b6308ce002419f80c7083615240208663225a13fc2af91e127a623546068cd7028a1a9202dc007025a12f425f817501da03cc02e82f702d6023402d8096811b23244678887118a01d63158fce80b7001c09684bf1796010e00480ed03ba069c1ed853707c9002600384f7067e05d407680f300ba133c17b80091ea63d5c78e8d4b1eaa0d3c6a984030cae11343aa870115ae3aec71e90b50896294c9658eda80130174003833f05ee1154416905b097e412c8de8fdd025a294c5e98c5c800f05d4076805d05ee001c8b4800907b6290c331834d0abe445c22a80c70cc603bc74191bd236e03cc1dd85cb025e084c02d4009800e)))) (q (q (q (ReplayFast.packedGroup 6 0x49488f826a8003049442c805923de207c42c84bd00b205dc0ba81a50862010c15883cb000e1cec023903106b229fc37292cf07e610cc711940127a604948f7892d127615045ec810f224a490405b814f108e3a9453a89991e0e322c000408b87ae4b32021c08b097a03642c5909500be4c843728043086246ec1f994010b0e4e941e5873b04ee14d405a83590ade20dc0a280e7248212d46e583c7013230e206cc08b00861cec25e86e507e60364a008e23086610c413583cb2686150405ad241000e02d2135c4bd26660fcca008431202213ea06cc4bd06f9022e25e8ff900be12f41f984710b163fe4021873b2802388c2188ac90796001c52e4043897a09bc1e581a521de022c06c800714ba010c13589948087047c25e838906b23ebc0bb804281b3017c137408b84de017c25e80cf04de0f2c0d283f308e643bc1388471223e036408f800714ba15341b182811306022c87784b50baa45740bb838911b640c45d9408b811612d426f899c850312ec1e38e5e84e31b9448286e504de0f2c07a895f05d212ec8ad87b30d7a12f4940836084df12f4372921d08961a54851426b84fe0696225837c819306943a881aa80230d7c064801084bb2a0c2408e6309a6397212bc24905b60fc49ee850107e24f6a127d19700ce097211bcbf91e9605046a4423584e212ba08ec11d1382078a102c187058207d618c8a4704dd07ae0f582230b7907ae6548c3f04d2321a0edc4bf002d075e0358063038f2a04008418183ca06020e2c1df002106fe245800a83770bbc06341b380be42520cfc0d709b6047c2894183815207440c14195a0f623020c2cf3f0282350a0c1c22324c1056e63681591b25053e7258a1b1e4104662738d570282300a083c11b022635e2078cc930baa32b2056caeb015a04fc74340cd8e263da2058d42f0041028e7138e3d0a523902049d14b1d7209ac791404d9a6e34ac1108c3c808f28cc49d8f4c8013031c02381ed00120d4406092c30cc6077c15f932121c61e9498590b5089619949e991d3244e013423780cd08d22acc55b9305020e024c24f84d909aa37bc0ac8cc6812738c40fa80db021e028c04984e9069e270c0738c3f1a5a071469c40a391ce23dc27485d51e2d013633181df057e4c8487190b508961994913932d034e158c1ed848b092a0e947b981b301622332004c0a303da002416585fb2616098488f832504fe0b24177848f0099028e0f68009059617ec9858261223e0c948a486710be6110413f860505920bbc8f880470b620224179932f0026028c0d3831f06da10ec92740a383be14d483881491e9a0e6447d83351411002602380c103da4b0c004819f01d606540eb81df00d6474c9e9930b089630cc8948dcb014603c42378119219903c6039901f025641c406f8d68814701cc4cc81491e9a0e6496488fb17b614d40d9802108fa060c63a4009808e03040f692c327a619c4985844b018e0bbc85a9321103e002400d8125034e028c354817507b6085c19080f120e205243f6855d0c920bfa0a4cf4d12b228ca078ce230862258496b40a38896133c1d2848b099e028c2ac80b08013011c03993d3018e4c8440f82ef23a604ac00480cd82ea085c24484fa80131aa47388dd70706039c41f8008816337f477a82891e91013683890971cd1011e18081ed01e20d3416581bb029213ec23982150cc6077c2a684cf0c9602c462d921f056207d4985818502ea0f6c0bb844b050203ac0d3924100a20dc44b08341009a4cb45b5804713060ecc06684b7136d03365a9909d1f2e29340a7815b04ce06fc8344047849a071c023898d07da268446d88a51212095c30a80cc838f24ec0e3898d06ca0f1c04589f0838f12dc25c89aa837703c40f68b87243e0854331834d03be0b2c985818508960a040d38665003e4b5481b9162829303c433181ed18b60f7c10a8b8d03da316c078921f03be0d7c2b5863702920df20d9cd7f04ce3d220a4c35f257e0f2c32f87a502921fb20c2c301229203c4990930882b7053c8208df91de2334478b810d0389053e0e881c71d9903c60a7881f03da03c42fd81db0595053e0f680f10bf60b2c0a7815a8307239448f82a71411056e0ad81ed01e20c0498585f90162316c158910f02ee06140c184fb091e06cc29a8a6f155d060e0f68c5b171a060c1f1846900d64cb434b41858bf6372c0f682cb2482061404c84b4830b2df4617813f193d056e0f680f10bf60b2c18092412616112c10a921f050202c410d8c5b056207d40ef91db0ace439434b92e10c8606142478dcb0a6a056c1d984b482b706cc55780e702b609e469c415b846a1754673810d02b506ce47d81450cae24ec272418581e217e45c6814988d24cb2078c149040a03c20a7c0eb0601052607881db229104667e6811908c24cca078d30b042a487c5c3881f050205242b380f11baa2fe4793813f1a9103c640f8077103e085490f8b87050205246ea881f042a487c5c3828102920c042b380b101e2051647d868911fd03c68878dcb01e230146ac8b7b02823dac1e58f7481e3099c5e18aeb1a762e8492083cb028a14ba058cb8705de02c205cd36515e230940a780b88163093c88b40af800e017a02dc0b114b100de0dd803d158200dc057818500b6445c8898da30be617ec1958d18815f00dc003814c806f00dc0578007046d) (ReplayFast.packedGroup 6 0xa0c09086890066372c03182e5028a0a0c0118a0b008627f407c811d000a22141188253207214d430680a3006e0dbc244807b02c61534092819c806f14d413b8add090e02145d280af006d01ee129836f091216b40b1819500f60634377850b18b1028e2d28a290aae1bbc0c585190ed21b640a7400584a640e4021861b229228a40928557000a19241d18225061214ec0ca807b18b1008e03180330d12008c4fe8ad90a69008e344803301aa028c4ad81470c3628a42ab8dcb00c6051408085d5096a008c29a410182e6452430d8dcb05ca000c338844f09260cfc25a8195200e28c4321853502020bfc011897f078616c422d417386fa05760038008828f018c34480331b960b94442823103ca14d46e789aa81ab113c031862700661a2447f8245054e14d41f79437028e03543e041478d1200cc03186270146256c47f8245054e05740a38173028905762278535286e44dc003928502ba4ddc67a889f02f200220b9c37d052a124c1e18dcb032a12d4898872d0e6a409c35f8795027a05920aec8ff0a6a44dc9428a8b0d55051e019868900c60b9446040d58d56115c37540a380c60a0c01982b10241018e0198689028e282c25a806312b6372c24e80d880c700cc34480631266035425a84130a6a051c505902b11fe08246e593630a5a1d743ad87310e721fec051850681ab00cc3448535028e282c49989fd01aa256c81581b881ab1a24019814714160ac46e5849d01a9051e33780330d1224cc0318a310c8a05140a38003205609441ce83e912b60e8c1fc83fb1b96057498689c119ca399c14f82bb00260a541808069011245ea0aec1e905be1e4c38486df02ba174c89c89aa82bb19bc32283e907f60fe41ce814f110a366498b8013044a02261b784890b6202249b3414fa32626aa0a3c689006614d430688ff226e051c4ad8a0f0cd6091c6e585bb03d24f1438390550e721bb413686570c9e053c4fe83ed118e17a4239848712fe37ac54d414f8c1a00cc0a286e5096a09dc1b285a3090e4a1c2f1840a828f1a24019913711fe14d4499814505da4c2c442889f1b960794118814713fa0e8c0a7897f06de12246f581cf032a43a461d414f890e1b449a841478066051437284b5040e09da031c0330d1224cc0a285310aaa053c4ad82ed20564c2c4428063141644dc0a384bd0c8e1b9470582d904ee4ce40428b9517422e7c0b9815d21be2dd20a3d02b0d1200cc89b85550a6205141d181470ace08942448deb1af9051e0198689074627f481591370a6a23fc98582ed028a051c3a08779221626aa0a3c3ed0c1e231c2068473090e0c344bf836f0b5a06340e740638d1200cc815930b04b20bb42278063113e078c3238689006614d489b943705fa05ac0a382990b9e1ac20f1c0330d12078c4fe40638d1200cc298806313fa40ac0f1c5350373113c89b943720be430422940638c8e113c98582ed14ca2aa40f18063041625ac0dc420b8c8e1e6a0f1c25905da2d3c14c414f80661a240a78932834b35d41e58d7e829f19ac1588033028a1a246e5849d03d2053c0f188ff048e12d40d286e504ee168c1b293810e12275415a41e38066372c158849d029e0e740d2c689006627f42aa84b504f2400c19781938ef6415c05a414f8d120ac4019849d1b96282c06ac0d9135502fe10787208067051406a80330166485c416804705ae06942aa80bf27da078a05fc0b30562386a019c14501aa02fc25f814f0496069482d8095050618f42e48131032603e4158824f006504c6081810500ce007400d81b7041500ce2e4863d1b2236fc01981310ba6082c98891e91bf5093e07c82db0492189c33586570ca20a3c12b86f1255222ba125c0bf028a03540a782b7097e14c42aa8aac829f12fc0c9824b029e0692125c4bf20b6104416b889303c7242406c891e829f14c40a74193915a26340cb89e2829f12fc0a784750325069650288b71342065e16f80d88327064c457899311ca0b7c885906f2579064e3128263114a236c3078247073d053e495814f121102fe0a280e5032602fc48d419381ca443406a82b1056e09241e441558c82416c0cb40d581aa069482d814501aa069441681551236251c072864104b2468425f819282ab051406a81a5105a055425f80bf81ca0df44848893236e02fa0d2c2f105de240a0aac14501aa078c0aa8909034a24f20f1c91f12920696320819784b246840c9c299049e0a6a0aac4b706d248ec3ae87310ef2065c885913112a224ac1e1864104b2468414a84db0535053e131891e81ab05140a7889910b20bbc456905b114a22dc2aa80d51155053e0a282e5029e443431e85c9242e124c25f922f128e2524491893c829f0b941418145029e254442c82ef13ea03e44d084b7013205544798151086e1bda0aac25303c601ec625414f85ca0a0c0a28555035e4f8413987750efa409c37c81bb10de064c4698255029e176c121824b1cce253c2b38fe91dd63b8c04a82d51d9e1c3c362878c829f0a0c4218947008e24f44a193631291051634786a881b30364384875d062503660f48154816b02642dd83bf06f6174436e87772005028e1a183030e2901662a98401080e3442023c0c7008e12f40d2851500020bd2023c001008612f41f98ff908e20f2c02f81c321de001c5c682d105ea001c0514001897a09fc25e837d0002)) (q (ReplayFast.packedGroup 6 0xf0c14a402591ea00c40128045097a49e2013c2e305d2252420a891e804b009c018833f097a009427b803b0f46474c4de8391184e04dc021403b98ee4c4c23b4025804e00c4215833f097a140c00380490096020c63b924108960e0461c8b75186e0a0c012803b185e195c08d81d100b5020e61391d30709012e25e8049080626f2024c0490282012c5c28c7718d5012e8e992411779012667e92411875009e215833f097a012472b8f951ada31dc06b8027022a0eac88f91b309ee0a0c64b8cc31e763e4c00380ab0cae0d148658f0e80930cfc25e803b0092012c04185031cba3e6c6b98c7708960d1c0138115000e306c1418f11014a061432b90ca810712f4018833f09ee020c3d18e6319fe26f41c884051ca9020e27b833f097a31dc568404b867e012c27b808318da31dc23b4083a62602ea025c5031cba490466440498062011419f84bd07860ec42818007009207542ea8c7724820e02024c031097a281a022c4bd132500c6215833f097a133c01891d318ee012c02484f7023e030400380451cc631b472b8cff1cba38b40ea8027022a026c0e081d300a239aa022c049000e13dc02584bd006231dc8e9842b067e104c2678e6318da395c72e81d51caa0d1c05583b10089012619f803123a610ac0258c97097a31dc04184930826133c14a83c31c26398c72b8cff02da05bc1a380270722395420283030d4e0c5c0248367195e169c391404b897a03d4260849308fa012c0b58c4513be01bc17588aa80df0da41bb86b70d7e409c3da84590bbe5052025c47d097a00c42608493052a0f0c0628c4513be14d4331804b0c5a18a448a89d301fa0dc2025c36908ba22aa018c33f15a200c408f84f7067e12f42098c01099e05dc11d847d009633f40a08bbc8097001c0b5865700961d543cc86910d26001452e8371188a274c3148fcf115500c608f800709ee10ac21380f509820cfc25e8413025a4904225842d050609d40bb841526160bb40f9924b00620014267847f1466022c03786530cae08dc60483ad212d01be0378bf502823512037c0b716ca01bc1e08b8517362fa460a80350762044c0e8934e80df050469a8d5f1a3e30ec0e881fb00dd022e04586571ae2050460c408b830a2fca018c00509ee022c7888f9b1efa332479f8031044608e2045c1cb192e2d9424980b7068a022c7a18ecb1e2a333c7bf8c1f020e07ec0c1408b899e022c7068107022a351a045c00502d6460c3b086bf096a28cc0b083b10cae3cea044c31523de000c06940338a6e00ca043c08701122f8c0fc8bd6811308040fe8eaa810f3aec77f81fb17f5021665881591bb101ee993812b01ae26ba031c98f093d0166236846907f6061a02ac98b130224e415b8906808b0c0c045404380b2154c74684031a1900ce2b283da80471dac35c923a800b008c002803312ae0bbc02189fb10b218fc9168055002d010e00289a70826001401989570046011403184b7008624ba031c0e503fe076a021c005117a0b940214045917a104c177905b145a28240aa8539035e24ba021c005004600cc4ab82ef20b6104c1a98a2d117a064c2a24033800a22f4002808513f6018c516807b008a008c0ff8033125e09240214085800a018c51680450006008c4d3803301b2282426193a507e60e741998587125e3ffc56493ed0a4e3752031c07b0046001488685c920b61c4416b88bd125e018c4fd84c3134e03645044063849207a482d82d7221a124c2e4863d0c6603e40318a092316087c1f88707035a41647f3854a80c703e4319905b05ae172431e910d00c6269c19680990a9606b465a407b800a16ec45e4045800a23ec02289da80c712fc4d38a1901321082021c84327da06bc02186f4808b00140118033048e19ac30a80450bbe0fbc1f68a0913f6130c45e80e5221a269c0f4892f145a41849f681af0b9a0ed2022c005004600cc335804513f6269c45e80d91412130c072910d125e28b49d99060808b001401180330cd60114497830f141203e4209866b117a021c516910d0c7a172425f8131143210fc55c8724808b104c011800501ca1c4424985c9117a269c516835326e61cbc05a403385be22f2011c005134e018c002803300460e1c02289fb0dca282403d930b12ae0b8c06c88bc80f700140118033070e01144fd86e5141212ec44085a5117a0bac11881e50fa6178c1c540458046001425d862b008a28241b4923b0ebe1ecc0539414808b008c00284bb00c601ec02289572616220445e82eb09de1212022c0230c56001425d8063006616dc15882e3071a079c02287b1110223ec36f85b1138222f48b280e280f700cc1b78005070e1224011862b00c616dc4e683f907f601ec4ab81e7008a220447d93171b320224009407b85da073a031c005004616dc031892f13f614743d986bd05d203e425c8169230212d2031c023000a24bc174862d006616dc1c386e5141212cc33c87ad204e431c88040438ba626b201bc39d008d00ce0028277004600cc4fd84b5078e0d9405384b90c5600148c74033800a09dc0198a09070e12f4023839d0c8e23ec7058535090e039c0118387096a03841e381a48067008c2598caf0eba1cc425a83c7000a44c445e4023947200163448033000a23fc0318283028a008c505804313fa03e413c8dcb05ca054437b874b21da14d2002c0630066) (ReplayFast.packedGroup 6 0x52c6414001816a034403481ed047e08f404a800700020d3433182cb18ee31fc091808d12c20a5421a81be800302d4068820f00d207b4176823f047a02540038001069a198c03982cb12c2428c21a80b880e7025400380d1047e01a417681ed016a0004018867108de1094107834d059601cc0918661017e04f422f80428173036c018807103520992000c2950a120004074808c816b034403481ed05da0254003834d0f4a0b2c05a80b9052a0234071800101d340cc0d4812281c707b4338932d285a473c26e84cc817307b41a682cb0352226a05ac0d100d207b41a682cb21c20bb43388095000e05cc01880b9016a2b445c790a3206602fc07d821103e902e606d80cf1c9e01c403180f9020101a604a8069027502d66238267017101a604a80d105ea001c14a808d06fa0d34331809b00d202d4266409b879650b42d88deb0135034620d80d1012a001c15882ed01fe038c081892d11ee27640748a0682070344176822f02062334434888b03ca09f446d4103800e025406882ed01fe0ac407182d7045e040c169886c8207040c43c88af03ca09f44c941038b6e12cc7e987b10dbe03a443a88ab2326260a074c10b08e603a2071c66700620154854862d048a040c50b88b3138627fc8d8861507de1ebc8b086cd01c5040e3468cbb13b2042c50340ffa24a03443468aa905da02540038d4d008e03cc081850921c24c3c5e48c470172099c1948a1081a3025444f40bfa066198c115853d256101ce3dc807301a204a43778a128177077405f407193f201b64f4868d13f9015633980db082a039201ec0c700aa40dc8948717017600f435484d909aa396a01ec0bb00aa047c3d28d03007a12542628102807b01543d28d0300e223d448b90372252047c036871708720eb401e844704ba31ea05dc055206e44a408f806d11ea0e9405d87a500e2139a05dc055206e44a438b8e5f0d5213a47324055a06e001c05d8071091612442f885ff0c0a17e410183fb04fe0a7c13d865f00aa03fc3cf8107045103fe8949037000e03fc887910d0add015605d85e500e217c406385f90cbe1aa4245827f0942129403182f100a902ee1d280bb013d041e0f78c5a82032ebc09c8da481ff198c0a4405d929a01744aa40e592961a344a940e384be03b2026c897009a099c6538ed704423bea070c5d51be23b247768f3f172e0434144817b036208c40c840d992fe121c4ef40d5800a23da069ca0708fa2762051c4471506227c25c86d4807b0bbc8f89129000e1a5c223803d113e353425384c91505007617791f12252001c34b81a3074a007422380430146353200ec00723e244a434b81a305de03148d4910f003a06dc81b848b04fe46dc64780db02ce32642ea83a1168903165d980318146239a00ec671023e112c8f8881f0062447c003833b206e44a4983801d04c21a5c30b832705960e944878491088e39741a48e2c806300c48de40b791ba26e44c084bb108d02d63d381b5072d02be26180e521de443411540a78cc6296c29b81c4814b2d0470340a391ee1a3447f409f82b639a204dc36f25f618ec7c88663052a1e941a6861706be0f740f8409384a218ec047c3110539005600a80c6811718dc1b8865c81130fbc24d84ea8107198c32f835f2119009604c84b707e20da422c8213004a05ac02f405b80b627e200ac0150331016e49688b9134a28ac0d785c10465012e64888b8809300544164045827a2d0201fc953049224b2009c03f0e1a073c166837306ea098400940159712161c260910d0c7e19b400382ef02ea0bc484f817d0112011400a8e2323762b2413d804b000a44b200ac4c1221a0bc431f8175213e01147ff8b8902fa011c2c291f302ee0bbc0038595223e0c1c22180150c3a3f7c291804900973a1c04f8a32809304b452e912c808b19943318fb9223d010e0498ad48077001473d4031803218e41be817502ee427c3328e830cc60d6407f856121e9009e05d8a00804b1d743b087310d7e44c40b283c302d6140a00cc025098212f401d8019004e00c40228a0b1292239412382cf24c618b4314891f00962812018c4bd098200ec00c8027092600c4507895b008624cc9f2870b0ebe431c4ef40439f22185c04740318982124c01d8019097a010c41280311aa224f446d82e31f4e091c2ef8c450cb100c626084930076006425e802700862094012804900620b8c7d38cd3059e0fbc46f403189260da4018889880930da42ef862d0cea18a422c876120aa01244a889030097198c60884350ab60aaa024d18d01b2222a021d12d134a28dc4a990bb06d2170c7d3870b0bbe3302013c005096a28cc1f28a07146e254c2e186211f4d006601d8025098212f48538493003201145058a0711ca001431c89c5004e26f448f88af0c2a18b4122915b00621ec43d7857f0dbe1cc43cb837b07d645f200cc02509820cfc25e80430c7201240b584f702ea05dc21a86630cbe3ed41ac837121660ce400c901f060a325484b83cd1cba1a6c72a4049807600944e2833f0ce218e426084bd09260a541e190d1086a198c1a687a51c521fac047804b029a0124500404b88fa2f4c62288ab0c5a0da422e40498ce20b04509823515a1010e2608493000a12d45198a3706d2188401888b88077130425e849322ba001425a8a33140e28dc1b486211b9600c67e7845d02d6))) (q (q (ReplayFast.packedGroup 6 0x26450b805505da34cc65b405b801a28dc0058029134a24b431684bd142e05c47e788b8807f002c01489a5097a285c0068a37007e059c0098d6f18920d8c1e282ed125a18b422e88b8807f22e4005803f073a00a44d284bd142e01564a9912d14f900fe4a9800b0052269425e8a17125a43c445c40299172002c0148047142e003451b892d0c5a26940b88fce805326940068a37117200a44a983bd024e0282014c9a511720264005839d11ee003451b8247005207a41758fed1fb218847fb402980160e7447b89a51172285c0b882e680470154887400d8052254c011892d0016003463e8a168053002c26188b9004624b417282ef0eca1b02011d3a9001500360598046801722e40118a370b8a27e425c862b05d619e43d886df001a06b4005892d0052254c985887f03ca4bcc11640299172008c51b89f9097218ac7dd800c8047002c011892c801b002c496800d146e008e17880c6801b27e425c89f90c5622e401188f7092e46c44a987af20b2002c496932314660bb414b800d13f1008e01188b90b8a27e4315800b125a40ac8d889530f62079c3bc887f262e024c5118a3307362692011c00b125a28ac322802304a2023a011c00b125a28ac322802312a622e44fc862b092e23da011c8b913f218ac8d887af20b2002c49682ed04b24c8c1508a33001b03d4014400b93f20a0c0118a370016285c250800d05de416c02d400d801a254a011c9f90c660a0c25c82e9117246c43d68fbd0046254c01f9060804727e425c8633117246c43d7905901f227641f680230845015e50380d327b1008e02b867313f22694011832f1455015e4fc8a33117212e431991b10f5e03e482c8029883e2762011c9a5146e456c3d7905913b218dc4fc80f9134a12dc319828307da00a4211832d0046152a014c9f9134a12dc4ec83ed125a03e40d68057145600a4511805d146e170c39b855b012101760148a2313f224b407c89d907da269425b81ad00ae28ac02e805f01ee28ca02fc1ad01f2107c3a686f9209a0ee4121872b11ed00a6496802900bb0b9445c402993f227644d286110a0a24b407c83ed096e06b402b8a2b004618cc014904d0de21bdc99e86af0e96281c33381c921da28dc27e8a1680af0cbc2df8108805300a4025c1bb146d00a6496824511ee000c4fc89a513b20fb42e18737012218dc32f4023896e24b407c86330b9222e451b91b105d613c2006c92d13f222e40f492f31095002e4d289f9125a002c50384bf221a016a005c4b7018e0da417788b90046254a000c0950076443c00080031f220254000803b0052002c554910f05ae001c11780db087a02348ae866322be01c42a680ef01f20604006887a807700ec00580071552023414a403b801600040038295019600ec129850f048100ee0038295019600ec005800114f6202a022c9c1103e0bd2005c001000602540058045221e3e4406d40458002025400380452332457c14a82f50106023430d81d8808b002c04a82d7000e08bc0028dcb146624b451b862105da254c0f4837d092646c43d886df227212d2005c001012a001c117828304320bd430d800b008a372c0028a37146a0df414a8493078612d413e858308b901160008007052a02340ec915080174524141881f019e443c014915f008a03b40d7915d001601c403180f91fe636ea022d10f146e285c2e2819b0f621de428d8a2a805f32744ef4029809601ca013c0e500b900060008029004e284c0178001000a00a401390e1000e0114176805700ee311a02bc001000a0114176892d005200bc01390e1000e017c00c8ad10f72015c47b826513f1015e03488f6808b0004014802f004e43840028007225a04b42958bc90f7201a406a402f800200a401380070d32035c02f837d15a2006451d82ed020900a604a910e804f009c34c800700be2ec2013c001000a001c519829500be43440138c1d008a1142000c007000200bc02b8029014a474c02f8b248053015c01780290002025400386990f4228f45d880bb067e0184194813480af00bc0008095000e00c402b86990f4228f405d80619c3209a467b4057805e000400380a5017a474c04e8e89041900be0148001012a001c870802f00ae14ac263845f0015015e017812f0052025400382dd2066465c06b82ed0c761e94005806700c209045e5936914761fac24881ef239d00be0148007005e40cc8cb82ed0cc60a54980809b025900be0038a130cc6048c02b82948053000404a80070c7200a401790e1142614ac0bc807f052a048c33180cb06e2020a03fc03108ca01a2017d04b014900a6000864b012a001c34c8029005e0a541be834d0cc6032c21581e100ae0e5c12090f305e900be20987a11762474c535849118c2045c1bc80ab0222390c74083d3013201ca014c7a50d3218e40008095000e4384097802905da03f41498bcb21ba04b451d87eb00fe02040d9803115a22f242488a11005e473c0ee80c8805f19844778133094500a606b90e10f4a1a6420980010c96025400390a3069a018405a8029052a00bc1be8047025a038c55440298d3200a4088803101b619843b8816f02e2270c0738d3d18620a8c01a81530ea6211c1a38ae31a9d02d6115855b0c72035c32f8663025e001c6c287ed17322f2c996821115a22f2405f820480e7326445840698cc2123435d8269169a) (ReplayFast.packedGroup 6 0x11e47a82ed261600f46c18840807f105400b403d85ae031a019c0330cc500b60dd802c807712f40104037807600f401093d3097a136c990800b09ea13dc25f8005000e05d40bb89c50cc60dc401f80470baa00dc0668d1701b1011e478824c807f30a4028403d80764c840058011000900ee005803b005e001201dc177000e002c01084f7097a12fc8de8005069a1e943c1859d21620b2c17a838e806f382401b8d71080e3e2a01bc40308023592010c00b06fa00dc002800302ea05dc017932100224c240b986630f4a029c01e8371219a13ec8f3846300420f6c53f8565031202c2010d1e7000601ac1ae830b004206f40c44011922e004201bc005006e00ec00840278cca018a00dd065113d000e063804b000e011c0bb8175004e09fc008800302ae0dfc0af92030a4247bc2fc83cb003600fc0058a5d038e1ca429b8004804f01240258007008e015400882ef0056002c31c8027079641c428f4027808e012c02480550bf60044165859502ee013c2c6807d00560bb40ba85eb01160cec31c8007004e0bbc04f90970ad241c472c8d951cca391c20c86d480ab011c02a804b02ea01242fd80570cc600aa02ac0490bd601543c2802a80ab002c02580490bf609ec47a8007000a147c3329070809301248a8802a8093012c0038055008e0f2c024804b000e004401382ef00aa011c0ba80f30796227c02e80591c5e389402d8cf280bb397c67d8e3500b712cc13388e480b3175400540558096011c27d800702ea013c02a82170016001432f9151005e198c2b08ff1002205f417780270b960ffc05140558096011c84b800702ea39147318e391c5a00ac32f91510016366c7f880111caa33fc013840504ce2192027c5ed0bea197c015404b86fa011a020cc9b0baa043a017c41523320042013c0090045005643b8015004b222c1698862802b129c04c8ca9187e099c7e7862d1199004600580c70046009481b912900224da45e5812d000a009c33182f1002a1e1496a8617262215aa013c023018e009416b816b0062009c1d280c3005d009601180c700222f2c096817502ee009400580050f4a198c1b8927d007a13ec25f801905ea136c608403d89ee0d7c86683e2804b008c063802502ee05d40038011248203ac5e5812d08be12241e593d3007a002c01ac0ad000a03c4715864b06e200d493e80410baa34c45f08f031df23aa4089834f039a096c56b40419e0206845b9891110c100f610a8b87001602b400287ed21b63e4417a40258046004492080eb025a335c012848907964f4c020800b1aa202641e38c39027e2e0a012c41b0046001c0088bcb025a04bc01e8b8d00961634447800b004a198c1e7404b8046004409680c70836001c01e8b8d212a136c5c380eb02ee05d45e5821b00b21c9c27b800b05ea0f3c58e83711b8d00f666b841b004605dc0ba80c702d6004409693d3033e1e7423785b10dca037406f8d5108d250f427b82f5141e279c7e7861f0c4218ac10e866313f500a6042802902b22e9a014cc3102822dfa012cb87042a2afc93a40118046002c0088055004a00f427c804a802346dc01580550f4a11ac02a805b000e198c3258055004a013c26784fb02ee004420b81c117224a142238e610722354c0fb89bd1c8e390c6308e271c7e12b4054802880b705d401e4055809e009427b800700930124005404f8016001c01290350091012e00380499c4e17547204025804a002a023c03d004500960128022805b132400c84cc804b009401e8017074a4a140249037225231ec003841b027618d432f8c8f1cfe185c0238713005a1242024c02518f6016c23c813b018e0bc466b8049059e07a446f8089119901264699285091613844a140258836013c025805b018e335c17882d7009205d40bb8007000a063c3318d51236e15341b893e3032e009402a822701ce2342025c007097e012c01f404f809e0f3a01fc03f0f05016e47282cf1291013e0278a0f00b613e4003851f0976354202dc6630f4a013c507817502ee001c20d846b09f64a1400884171cc2077c10a91d319ae01540a1826720ee39a202accf3184e0884678404f800e0cfc27b928503aa050c67d85d519e5011e01180c108de011c3c1804b8f4a0012023d1d319ae008c06090371aa20f9c04c8c68808324d416788d6807f11ac0e18b8c80771054023402b800a002a014c02b2721008e0638001060100560578514801b4c242849321060200ec063400b8016285c0068171002a012c005800d142e281c01182e90051008e01f86730016008a01fc00b142e003450382e3009d00a64ae89d8802b010445c400b801600fc02a8337007e00545198029001a281c0058953016628dc31082e31172107466989a480af075c0084055801623dc00a8a33007e191c014800d00320df470580071e9a0f44096932700f60bb49858e2b00f232fc0f588b8802b002c00a8a37007e015420a8b5680ab26940058015146e00a40068a0700320df40b5806f01ea199201fc00b0032002c01f915d11ee18e4014837d02ee05d43328e0b1d06428c33181df13c900fe4d2803f146e24b48ad87ad204e003450389d907de015a01fc00b10b239ea014c00d140e12c44d2400d801600340148a17008e02cc8174029801a12944d2400d8016016c1ce8029007e117c4d284bd001a28dc45c90e905d6)) (q (ReplayFast.packedGroup 4 0x13dc00c81ed001e46f439486ef250a425c0708e2c8013031c0b58001000e06ec1609241002605d40bb80330016198c1b888a3001213dc00c80150b9600e400680eb006e16c497b8a5b031200d444f80250daa01d443b4015805a0026009817702ea031c331800b00664904003844b02d600040dd80210012199499392f70e521bbc0758015079600d441290710d8e227c36a8fc310d9005600a801b005100562738a7502322f4c43482650da9004e00380150dde03ac00983a50c72112c0dd87a5086605e400b4013a06e323c06380150dde03ac0dd8063003e00040038013225206dc225800b0082031200fc1bb099500568948013018e00040dd9321008a069c0d186170012197c31c84ca80274c8400f80c72482001c225816b000206ec0228013031244a481b81bd0ab60c9c1d2801702f200243318be5004e150c00a8a6700ca02da00ac89f002a353200bc0430061004e0bf932d018e06ec0229241057e0004003803d0016004c0ae8179074a00c40268c98802744a40d584df0ab6198c2a680ed193600c403683b71931001e8158007000600fc003800305da06ec00c833f00261332003c007138a00aa003d30b20560bb412c8047023e035c20a84db09e6492c07592f7000e00f40dd9187010e025c365886b0076005c43384a71489) (ReplayFast.packedGroup 2 0x2c0028023000e000c0638001031e0bd2003c02300020042001c02f0055000601580090006000400480c7001a4a14003850d003900360068053001200040dd8fc7099500360dd80010991001e060801c8003031c00491f10c96000400381770066002c284834d0cc6000c1658889067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27744 : (runProg 6 (evenMask 217) (s27744,get4 s27744 0) p27744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6071 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6095 := (m.poolC false [6, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h62 h64 h78 h79 h87 h92 h94 h96 h103 h106 h108 h120 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27744 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4552 u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1093,Z5822,Z1093,Z1093⟩,⟨Z2147,(R Z6844 u94 94),Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z7290,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z5190 u62 62) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6110,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2359,Z6944,Z2359,Z2359⟩,⟨(R Z3259 u128 128),(R Z7447 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z5428,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z6358 u92 92),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7065 u13 13),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3586,(R Z7646 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5708 u103 103) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1939,Z6722,Z1939,Z1939⟩,⟨(R u53 Z2732 53),(R Z7173 u13 13),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3803,(R Z7788 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4616 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,Z5856,Z1135,Z1135⟩,⟨Z2214,(R Z6875 u108 108),Z2214,Z2214⟩,⟨(R u57 Z3000 57),(R Z7323 u13 13),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z5256 u62 62) u87 87) u126 126),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1393,Z6154,Z1393,Z1393⟩,⟨(R u15 Z2408 15),(R Z6983 u92 92),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3341,Z7483,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5492 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1750,(R Z6474 u108 108),Z1750,Z1750⟩,⟨Z2600,Z7091,Z2600,Z2600⟩,⟨Z3647,(R (R (R Z7692 u92 92) u94 94) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z908,(R (R (R Z5745 u62 62) u103 103) u126 126),Z908,Z908⟩,⟨Z1970,Z6746,Z1970,Z1970⟩,⟨(R u53 Z2754 53),(R Z7197 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3861,Z7840,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4701 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5966 u13 13),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2254,(R Z6901 u13 13),Z2254,Z2254⟩,⟨(R u121 Z3038 121),(R (R Z7356 u13 13) u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1487,Z6220,Z1487,Z1487⟩,⟨Z2433,Z7013,Z2433,Z2433⟩,⟨Z3488,(R Z7527 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z670 14),(R Z5543 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1818,Z6570,Z1818,Z1818⟩,⟨Z2647,(R Z7120 u92 92),Z2647,Z2647⟩,⟨Z3712,(R Z7720 u92 92),Z3712,Z3712⟩⟩,⟨⟨Z970,(R (R Z5770 u106 106) u120 120),Z970,Z970⟩,⟨Z2003,(R Z6776 u13 13),Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z7234,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4210 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5057 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R Z6038 u13 13),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2328,(R (R Z6922 u13 13) u94 94),Z2328,Z2328⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7386 u13 13),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z436,Z5387,Z436,Z436⟩,⟨Z1568,(R Z6282 u13 13),Z1568,Z1568⟩,⟨Z2467,(R Z7043 u94 94),Z2467,Z2467⟩,⟨Z3542,(R Z7594 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),(R Z5663 u106 106),(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨(R Z1865 u108 108),(R Z6654 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2701,Z7141,Z2701,Z2701⟩,⟨Z3741,(R Z7745 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u68 Z1015 68),Z5789,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2078 u103 103),(R Z6819 u94 94),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2922 57),Z7261,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4364 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R (R Z5835 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2157,Z6850,Z2157,Z2157⟩,⟨Z2946,(R Z7298 u13 13),Z2946,Z2946⟩⟩,⟨⟨Z264,(R (R Z5198 u87 87) u106 106),Z264,Z264⟩,⟨Z1349,Z6122,Z1349,Z1349⟩,⟨Z2376,(R Z6960 u92 92),Z2376,Z2376⟩,⟨(R u64 Z3269 64),Z7455,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5462 u62 62) u103 103) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1700 65),(R Z6382 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7072 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3594,(R Z7650 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z5720 u103 103),Z859,Z859⟩,⟨Z1949,Z6731,Z1949,Z1949⟩,⟨(R u117 Z2738 117),(R Z7179 u13 13),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3823,Z7800,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4652,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1153,(R (R Z5862 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2232,Z6886,Z2232,Z2232⟩,⟨(R u57 Z3010 57),(R Z7334 u13 13),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5269 u87 87) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1415 u32 32),(R Z6170 u13 13),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2412,(R Z6989 u92 92),Z2412,Z2412⟩,⟨Z3357,(R Z7502 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5500,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1763 u106 106),(R Z6498 u92 92),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z7101,Z2608,Z2608⟩,⟨Z3675,(R Z7699 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z915,(R Z5751 u103 103),Z915,Z915⟩,⟨Z1974,Z6755,Z1974,Z1974⟩,⟨(R u53 Z2760 53),(R Z7204 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4714 u62 62) u120 120) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1248 57),Z5981,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2265,(R Z6907 u94 94),Z2265,Z2265⟩,⟨Z3050,(R (R Z7360 u13 13) u94 94),Z3050,Z3050⟩⟩,⟨⟨(R u68 Z378 68),Z5318,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1497 u94 94),(R Z6242 u13 13),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7023,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3495,Z7553,Z3495,Z3495⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R (R Z5564 u62 62) u126 126),(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R u4 Z1831 4),Z6585,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,(R Z7126 u92 92),Z2663,Z2663⟩,⟨Z3721,(R Z7727 u92 92),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5775 u106 106) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2034,Z6786,Z2034,Z2034⟩,⟨(R u117 Z2843 117),(R Z7239 u92 92),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5086 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨Z2342,(R Z6926 u13 13),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7392 u13 13),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z464,Z5403,Z464,Z464⟩,⟨(R u15 Z1572 15),Z6302,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2471 64),Z7049,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3550,Z7601,Z3550,Z3550⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z5678 u62 62) u126 126),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u53 Z1885 53),(R Z6674 u108 108),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2714 u120 120),Z7149,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3775,(R Z7755 u94 94),Z3775,Z3775⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5800 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2082 u120 120),(R Z6824 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2929 57),Z7274,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,(R (R Z5841 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2162,Z6856,Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R (R Z7302 u13 13) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z5219 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1367,Z6134,Z1367,Z1367⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6965,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R (R Z3287 u32 32) u62 62) 64),Z7465,(R u64 (R (R Z3287 u32 32) u62 62) 64),(R u64 (R (R Z3287 u32 32) u62 62) 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5468 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1723,(R Z6410 u94 94),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7077 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩,⟨⟨Z885,(R Z5725 u103 103),Z885,Z885⟩,⟨Z1959,(R Z6737 u92 92),Z1959,Z1959⟩,⟨(R u117 Z2743 117),(R (R Z7183 u13 13) u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3832,(R Z7810 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4676,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1186,(R (R Z5868 u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z2237 u108 108),(R Z6891 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3014 57),(R Z7341 u13 13),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5294 u87 87) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z6198,Z1447,Z1447⟩,⟨(R u15 Z2416 15),(R Z6997 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3455,Z7510,Z3455,Z3455⟩⟩,⟨⟨(R Z651 u79 79),Z5507,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1787,(R Z6534 u94 94),Z1787,Z1787⟩,⟨Z2613,(R Z7108 u94 94),Z2613,Z2613⟩,⟨Z3684,(R Z7703 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z938,(R Z5756 u106 106),Z938,Z938⟩,⟨Z1984,(R Z6764 u13 13),Z1984,Z1984⟩,⟨(R u117 Z2789 117),(R Z7217 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4722 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1265 121),Z5998,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2316,Z6911,Z2316,Z2316⟩,⟨(R u64 Z3064 64),(R Z7367 u13 13),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u65 Z418 65),Z5331,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u14 Z1508 14),(R Z6257 u13 13),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u64 Z2457 64),(R Z7028 u108 108),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3530,(R (R Z7578 u92 92) u94 94),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5579 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1837 4),(R Z6610 u108 108),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,(R Z7131 u94 94),Z2668,Z2668⟩,⟨Z3727,(R Z7734 u94 94),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z987 4),(R Z5780 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2044,Z6790,Z2044,Z2044⟩,⟨(R u64 Z2876 64),(R Z7246 u92 92),(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R (R (R Z4248 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5136 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1313,Z6078,Z1313,Z1313⟩,⟨Z2347,(R Z6930 u13 13),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7401 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5409,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1586 96),Z6322,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2476,(R Z7055 u13 13),Z2476,Z2476⟩,⟨Z3574,(R Z7624 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5698 u120 120),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u117 Z1907 117),Z6694,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2718 u120 120),(R Z7158 u108 108),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3782,(R (R Z7761 u94 94) u108 108),Z3782,Z3782⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5805 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R (R Z6829 u92 92) u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7279,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4520 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4609,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R (R Z5850 u62 62) u126 126),Z1125,Z1125⟩,⟨Z2198,(R Z6869 u108 108),Z2198,Z2198⟩,⟨(R u121 Z2976 121),(R (R Z7310 u13 13) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1389 u92 92),Z6146,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2404,Z6978,Z2404,Z2404⟩,⟨Z3333,Z7475,Z3333,Z3333⟩⟩,⟨⟨(R u4 Z564 4),Z5478,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1735,Z6434,Z1735,Z1735⟩,⟨Z2582,(R Z7085 u94 94),Z2582,Z2582⟩,⟨Z3639,Z7683,Z3639,Z3639⟩⟩,⟨⟨Z895,(R Z5737 u103 103),Z895,Z895⟩,⟨Z1965,Z6741,Z1965,Z1965⟩,⟨(R u117 Z2748 117),Z7190,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3839,(R Z7825 u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4686 u62 62) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1207 u32 32),(R (R Z5872 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2241,Z6895,Z2241,Z2241⟩,⟨(R u121 Z3028 121),(R (R Z7349 u13 13) u92 92),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z5308 u62 62) u87 87) u120 120) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1471 u13 13),(R Z6213 u108 108),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u15 Z2420 15),Z7006,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3463,(R Z7518 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u14 Z666 14),(R Z5533 u103 103),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1814 u103 103),(R (R Z6550 u94 94) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,Z7115,Z2639,Z2639⟩,⟨Z3696,(R Z7712 u92 92),Z3696,Z3696⟩⟩,⟨⟨(R Z966 u87 87),(R Z5760 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1998,(R Z6770 u13 13),Z1998,Z1998⟩,⟨(R u53 Z2809 53),Z7223,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z3967 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4729 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1274 121),Z6014,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2321 u13 13),Z6915,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3072,(R Z7380 u13 13),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),(R Z5368 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R (R Z6273 u13 13) u108 108),Z1564,Z1564⟩,⟨(R u64 Z2462 64),Z7038,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3536,(R Z7586 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z723 15),Z5585,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1854 68),(R Z6634 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,(R Z7135 u94 94),Z2680,Z2680⟩,⟨Z3735,(R Z7738 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R (R Z5784 u62 62) u106 106) u120 120) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2056,Z6798,Z2056,Z2056⟩,⟨(R u57 Z2914 57),(R Z7253 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5170 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6094,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u14 Z2352 14),Z6940,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3237,(R (R Z7434 u92 92) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z512 15),(R Z5414 u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z6334,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2495,(R Z7059 u13 13),Z2495,Z2495⟩,⟨Z3579,(R (R Z7633 u92 92) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z5703 u62 62) u120 120) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨(R u53 Z2727 53),(R Z7163 u108 108),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3789,Z7778,Z3789,Z3789⟩⟩,⟨⟨Z1087,(R (R (R Z5812 u62 62) u120 120) u126 126),Z1087,Z1087⟩,⟨(R u121 Z2126 121),(R Z6837 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),(R Z7284 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4540 u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4556 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (R Z5826 u62 62) u126 126),Z1098,Z1098⟩,⟨Z2149,(R Z6845 u94 94),Z2149,Z2149⟩,⟨(R u121 Z2943 121),(R Z7295 u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,Z5191,Z228,Z228⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R u14 Z2361 14),(R Z6949 u94 94),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3260 u128 128),(R (R Z7448 u94 94) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z5429 u62 62) u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u1 Z1663 1),(R Z6362 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7066 u13 13),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3589,(R (R Z7647 u94 94) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1942,Z6725,Z1942,Z1942⟩,⟨(R u53 Z2735 53),(R Z7176 u13 13),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3806,(R Z7789 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4641 u62 62) u126 126),Z35,Z35⟩,⟨Z1137,(R (R (R Z5858 u62 62) u120 120) u126 126),Z1137,Z1137⟩,⟨Z2215,Z6878,Z2215,Z2215⟩,⟨(R u57 Z3001 57),(R Z7330 u13 13),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R (R (R Z5264 u87 87) u103 103) u120 120),Z334,Z334⟩,⟨Z1396,Z6157,Z1396,Z1396⟩,⟨Z2409,(R Z6985 u92 92),Z2409,Z2409⟩,⟨Z3352,Z7486,Z3352,Z3352⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5494,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R Z1760 u106 106),Z6478,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2601,Z7093,Z2601,Z2601⟩,⟨Z3671,(R (R Z7693 u92 92) u94 94),Z3671,Z3671⟩⟩,⟨⟨Z911,(R Z5746 u103 103),Z911,Z911⟩,⟨Z1971,(R Z6748 u13 13),Z1971,Z1971⟩,⟨(R u53 Z2756 53),Z7198,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3866,(R Z7843 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4702 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,Z5970,Z1235,Z1235⟩,⟨Z2258,Z6904,Z2258,Z2258⟩,⟨(R u121 Z3039 121),(R (R (R Z7357 u13 13) u94 94) u108 108),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z372 68),Z5313,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1490,Z6222,Z1490,Z1490⟩,⟨Z2439,Z7018,Z2439,Z2439⟩,⟨Z3489,(R Z7528 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z671 14),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u4 Z1822 4),Z6578,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z7122 u92 92),Z2649,Z2649⟩,⟨Z3713,(R (R Z7723 u92 92) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2030,(R Z6777 u13 13),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z7235,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4212 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5071 u62 62) u87 87) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨Z2330,(R Z6923 u13 13),Z2330,Z2330⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7388 u13 13) u108 108),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z440,(R (R Z5388 u62 62) u126 126),Z440,Z440⟩,⟨(R u15 Z1569 15),(R Z6286 u13 13),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u64 Z2468 64),Z7044,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3543,(R Z7595 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R Z5666 u106 106),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨Z1871,Z6658,Z1871,Z1871⟩,⟨Z2706,Z7142,Z2706,Z2706⟩,⟨Z3756,(R (R Z7749 u94 94) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1023,(R (R Z5794 u62 62) u126 126),Z1023,Z1023⟩,⟨(R (R Z2079 u103 103) u120 120),Z6820,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2926 57),Z7262,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4413 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5837 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2159,(R Z6851 u108 108),Z2159,Z2159⟩,⟨(R u57 Z2948 57),(R Z7299 u13 13),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5206 u62 62) u87 87) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1358,(R Z6125 u92 92),Z1358,Z1358⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6961 u94 94),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u64 Z3270 64),Z7457,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5463 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1706,Z6394,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7073,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3595,Z7661,Z3595,Z3595⟩⟩,⟨⟨Z864,(R Z5722 u103 103),Z864,Z864⟩,⟨Z1952,(R Z6732 u13 13),Z1952,Z1952⟩,⟨(R u117 Z2740 117),(R Z7180 u13 13),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3827,(R Z7803 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4656,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1154,(R (R (R Z5864 u62 62) u120 120) u126 126),Z1154,Z1154⟩,⟨Z2233,Z6887,Z2233,Z2233⟩,⟨(R u57 Z3011 57),(R Z7337 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1418,Z6174,Z1418,Z1418⟩,⟨Z2413,(R Z6992 u94 94),Z2413,Z2413⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5501 u62 62) u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1764 u106 106),(R Z6502 u92 92),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,Z7103,Z2609,Z2609⟩,⟨Z3677,(R (R Z7700 u92 92) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z916,(R (R (R Z5752 u62 62) u103 103) u126 126),Z916,Z916⟩,⟨Z1975,(R Z6759 u108 108),Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z7205 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4715 u62 62) u120 120) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1250 57),Z5982,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2267,Z6908,Z2267,Z2267⟩,⟨Z3052,(R Z7364 u13 13),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z379 68),Z5324,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1498 u94 94),(R Z6246 u13 13),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7024,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3498,(R Z7557 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5570 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1833 4),Z6594,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,(R Z7128 u94 94),Z2665,Z2665⟩,⟨Z3722,(R Z7728 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z982 4),(R Z5776 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2035,Z6787,Z2035,Z2035⟩,⟨(R (R (R Z2857 u87 87) u103 103) u120 120),(R Z7242 u92 92),(R (R (R Z2857 u87 87) u103 103) u120 120),(R (R (R Z2857 u87 87) u103 103) u120 120)⟩,(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5087,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1305,Z6070,Z1305,Z1305⟩,⟨Z2344,(R (R Z6927 u13 13) u108 108),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7393 u13 13),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z5404 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1573 15),(R Z6306 u92 92),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2472,Z7050,Z2472,Z2472⟩,⟨Z3563,Z7603,Z3563,Z3563⟩⟩,⟨⟨Z758,(R (R Z5685 u62 62) u126 126),Z758,Z758⟩,⟨(R u53 Z1887 53),(R Z6678 u108 108),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2715 u120 120),Z7152,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3776,(R Z7757 u94 94),Z3776,Z3776⟩⟩,⟨⟨(R u117 Z1056 117),Z5801,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,Z6825,Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7275,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4505 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4600,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,(R Z5843 u120 120),Z1118,Z1118⟩,⟨Z2189,Z6860,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z7303 u13 13),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5220 u62 62) u87 87) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1379,Z6136,Z1379,Z1379⟩,⟨Z2401,(R Z6972 u94 94),Z2401,Z2401⟩,⟨(R u64 (R (R Z3290 u32 32) u62 62) 64),Z7470,(R u64 (R (R Z3290 u32 32) u62 62) 64),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5470 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1726,Z6414,Z1726,Z1726⟩,⟨Z2560,Z7078,Z2560,Z2560⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨Z887,(R (R (R Z5730 u62 62) u103 103) u126 126),Z887,Z887⟩,⟨Z1961,(R Z6738 u94 94),Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R Z7184 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3833,Z7819,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4680 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1189,(R (R (R Z5869 u62 62) u120 120) u126 126),Z1189,Z1189⟩,⟨(R Z2238 u108 108),Z6892,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3015 57),(R (R (R Z7343 u13 13) u92 92) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1452,Z6202,Z1452,Z1452⟩,⟨(R u15 Z2417 15),(R Z6998 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3456,(R (R Z7512 u92 92) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5508 u62 62) u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1789,(R Z6536 u94 94),Z1789,Z1789⟩,⟨Z2623,Z7112,Z2623,Z2623⟩,⟨Z3686,(R (R Z7707 u92 92) u108 108),Z3686,Z3686⟩⟩,⟨⟨Z941,(R (R Z5757 u106 106) u120 120),Z941,Z941⟩,⟨Z1986,(R Z6767 u13 13),Z1986,Z1986⟩,⟨Z2806,Z7218,Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4723 u62 62) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1268 121),Z6002,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2318 u13 13),(R Z6912 u108 108),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u64 Z3069 64),(R Z7368 u13 13),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5338 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u14 Z1517 14),(R Z6262 u13 13),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2459,Z7032,Z2459,Z2459⟩,⟨Z3531,(R Z7579 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1838 4),Z6614,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,(R (R Z7132 u94 94) u108 108),Z2670,Z2670⟩,⟨Z3729,(R Z7735 u94 94),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2052,Z6794,Z2052,Z2052⟩,⟨(R u64 Z2877 64),(R Z7248 u94 94),(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R (R Z4306 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1314,(R Z6082 u108 108),Z1314,Z1314⟩,⟨Z2348,Z6934,Z2348,Z2348⟩,⟨Z3211,(R Z7412 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5410 u62 62) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1592,Z6326,Z1592,Z1592⟩,⟨Z2482,(R Z7056 u13 13),Z2482,Z2482⟩,⟨Z3575,(R Z7625 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),Z5699,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u117 Z1914 117),Z6702,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z7159,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3784,(R Z7763 u94 94),Z3784,Z3784⟩⟩,⟨⟨(R u117 Z1069 117),Z5808,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),(R Z6833 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z7280,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4612,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),(R (R Z5852 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z6870,Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7317 u13 13),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z5234 u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1390 u92 92),(R Z6149 u108 108),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u15 Z2405 15),Z6979,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3335,Z7476,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5479 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1736,Z6442,Z1736,Z1736⟩,⟨Z2583,Z7086,Z2583,Z2583⟩,⟨Z3642,Z7685,Z3642,Z3642⟩⟩,⟨⟨Z897,(R (R Z5739 u103 103) u120 120),Z897,Z897⟩,⟨Z1966,(R Z6743 u108 108),Z1966,Z1966⟩,⟨(R u117 Z2749 117),(R Z7191 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3840,(R Z7833 u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4687 u62 62) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1208 u32 32),Z5954,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2243,(R Z6896 u108 108),Z2243,Z2243⟩,⟨(R u121 Z3029 121),(R (R Z7350 u13 13) u92 92),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5309 u87 87) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1472 u13 13),(R Z6214 u108 108),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u15 Z2421 15),Z7007,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3464,(R Z7522 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z5538 u103 103) u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1815,(R Z6554 u94 94),Z1815,Z1815⟩,⟨Z2644,Z7116,Z2644,Z2644⟩,⟨Z3707,(R Z7714 u92 92),Z3707,Z3707⟩⟩,⟨⟨Z967,(R Z5765 u106 106),Z967,Z967⟩,⟨Z2000,(R Z6773 u13 13),Z2000,Z2000⟩,⟨(R u53 Z2810 53),Z7224,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4730 u62 62) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1276 121),Z6018,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2322,(R Z6917 u13 13),Z2322,Z2322⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7383 u13 13) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u15 Z1565 15),(R (R Z6274 u13 13) u108 108),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2463,Z7039,Z2463,Z2463⟩,⟨Z3538,(R Z7588 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5586 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1857 68),Z6638,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,Z7138,Z2694,Z2694⟩,⟨Z3737,(R Z7739 u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2067,Z6800,Z2067,Z2067⟩,⟨(R u57 Z2918 57),(R Z7254 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5176 u62 62) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6095,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2353,(R Z6941 u108 108),Z2353,Z2353⟩,⟨Z3256,(R (R Z7439 u92 92) u108 108),Z3256,Z3256⟩⟩,⟨⟨Z523,(R (R Z5415 u62 62) u126 126),Z523,Z523⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z6338,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7062 u13 13),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3582,(R Z7639 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5705 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z6719,Z1925,Z1925⟩,⟨(R u53 Z2728 53),(R Z7164 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3791,Z7779,Z3791,Z3791⟩⟩,⟨⟨Z1088,(R (R Z5814 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z6839 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R Z7285 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R (R Z4545 u62 62) u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4564 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,(R (R Z5830 u62 62) u126 126),Z1099,Z1099⟩,⟨Z2151,(R Z6846 u94 94),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R (R Z7296 u13 13) u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z5192 u62 62) u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1346,Z6117,Z1346,Z1346⟩,⟨(R u14 Z2363 14),Z6953,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3261 u128 128),(R Z7449 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5452 u62 62) u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1689 65),Z6370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7068,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3591,(R Z7648 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R Z5718 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,(R Z6726 u108 108),Z1945,Z1945⟩,⟨(R u53 Z2736 53),(R (R Z7177 u13 13) u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3808,Z7797,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4642 u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1146,(R (R Z5860 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2226,Z6884,Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R (R Z7332 u13 13) u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z5266 u62 62) u87 87) u103 103) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1397,Z6158,Z1397,Z1397⟩,⟨(R u15 Z2410 15),(R Z6986 u92 92),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3353,(R Z7491 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z644,Z5496,Z644,Z644⟩,⟨Z1761,Z6486,Z1761,Z1761⟩,⟨Z2602,(R Z7096 u92 92),Z2602,Z2602⟩,⟨Z3672,(R (R Z7694 u92 92) u94 94),Z3672,Z3672⟩⟩,⟨⟨Z913,(R (R (R (R Z5748 u62 62) u103 103) u120 120) u126 126),Z913,Z913⟩,⟨Z1972,Z6752,Z1972,Z1972⟩,⟨(R u53 Z2757 53),Z7199,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3868,(R Z7844 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4704 u62 62) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1239 57),Z5974,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2263,Z6905,Z2263,Z2263⟩,⟨(R u121 Z3040 121),(R (R Z7358 u13 13) u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5316 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u94 94),Z6226,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7019,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3491,(R Z7529 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u14 Z672 14),(R Z5555 u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u4 Z1825 4),(R Z6581 u108 108),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,(R (R Z7123 u92 92) u108 108),Z2660,Z2660⟩,⟨Z3718,(R (R Z7724 u92 92) u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u4 Z976 4),(R Z5773 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2032,(R Z6783 u94 94),Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z7236,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4218 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5078 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1299,Z6046,Z1299,Z1299⟩,⟨Z2334,(R Z6924 u13 13),Z2334,Z2334⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7389 u13 13) u108 108),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5395 u62 62) u126 126),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u15 Z1570 15),Z6294,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2469,Z7045,Z2469,Z2469⟩,⟨Z3546,Z7599,Z3546,Z3546⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R u53 Z1874 53),Z6662,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,Z7146,Z2707,Z2707⟩,⟨Z3762,(R Z7751 u94 94),Z3762,Z3762⟩⟩,⟨⟨(R u53 Z1027 53),Z5795,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6821,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2927 57),Z7263,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4414 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z5838,Z1108,Z1108⟩,⟨Z2160,Z6852,Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R Z7300 u13 13),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z5213 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1363,(R Z6126 u92 92),Z1363,Z1363⟩,⟨(R (R Z2398 u78 78) u126 126),Z6962,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u64 Z3272 64),(R Z7463 u108 108),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5464 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z6402,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7074,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3596,Z7663,Z3596,Z3596⟩⟩,⟨⟨Z877,(R (R (R Z5723 u62 62) u103 103) u126 126),Z877,Z877⟩,⟨Z1954,Z6733,Z1954,Z1954⟩,⟨(R u117 Z2741 117),(R Z7181 u13 13),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3829,Z7804,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4666 u62 62) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1155,(R (R Z5866 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2234,Z6889,Z2234,Z2234⟩,⟨(R u57 Z3012 57),(R Z7339 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5283 u62 62) u87 87) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1419 u32 32),Z6182,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2414 15),(R Z6995 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z5504 u62 62) u120 120) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1765,(R (R Z6514 u92 92) u108 108),Z1765,Z1765⟩,⟨Z2610,Z7104,Z2610,Z2610⟩,⟨Z3682,(R Z7701 u92 92),Z3682,Z3682⟩⟩,⟨⟨Z917,(R Z5753 u106 106),Z917,Z917⟩,⟨Z1976,Z6760,Z1976,Z1976⟩,⟨(R u117 Z2785 117),Z7206,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4716 u62 62) u120 120) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1253 57),(R Z5986 u92 92),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2268,Z6909,Z2268,Z2268⟩,⟨(R u64 Z3058 64),(R (R Z7365 u13 13) u108 108),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5325 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1499,(R (R Z6250 u13 13) u92 92),Z1499,Z1499⟩,⟨(R (R Z2453 u79 79) u103 103),Z7025,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3503,Z7575,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z711 15),Z5571,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1834 4),Z6602,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R Z7129 u94 94),Z2666,Z2666⟩,⟨Z3724,(R Z7730 u92 92),Z3724,Z3724⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2038,(R Z6788 u108 108),Z2038,Z2038⟩,⟨(R u64 Z2870 64),(R Z7244 u92 92),(R u64 Z2870 64),(R u64 Z2870 64)⟩,(R (R (R Z4245 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5100 u62 62) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1311,Z6071,Z1311,Z1311⟩,⟨Z2345,(R Z6928 u13 13),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7395 u13 13),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5405,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1580 96),(R Z6310 u94 94),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2473 64),(R Z7053 u13 13),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3566,Z7619,Z3566,Z3566⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5691 u62 62) u126 126),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u117 Z1903 117),(R Z6682 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,Z7154,Z2716,Z2716⟩,⟨Z3778,(R (R Z7759 u94 94) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u117 Z1058 117),Z5802,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2086 57),Z6826,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),Z7276,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4604,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),(R (R Z5845 u62 62) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,(R Z6864 u108 108),Z2194,Z2194⟩,⟨(R u57 Z2956 57),(R Z7304 u13 13),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z281,(R (R Z5231 u87 87) u120 120),Z281,Z281⟩,⟨Z1386,Z6138,Z1386,Z1386⟩,⟨Z2402,Z6973,Z2402,Z2402⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1729,Z6418,Z1729,Z1729⟩,⟨Z2576,Z7079,Z2576,Z2576⟩,⟨Z3633,(R Z7678 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z891,(R Z5731 u103 103),Z891,Z891⟩,⟨Z1963,Z6739,Z1963,Z1963⟩,⟨(R u117 Z2745 117),(R Z7185 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3835,(R Z7823 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4684,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1192,(R Z5870 u120 120),Z1192,Z1192⟩,⟨(R Z2239 u108 108),Z6893,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3026 121),(R (R Z7347 u13 13) u92 92),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1469,Z6206,Z1469,Z1469⟩,⟨Z2418,Z7003,Z2418,Z2418⟩,⟨Z3458,(R Z7513 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5530 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1805,(R Z6538 u94 94),Z1805,Z1805⟩,⟨Z2634,(R Z7113 u108 108),Z2634,Z2634⟩,⟨Z3688,(R Z7708 u92 92),Z3688,Z3688⟩⟩,⟨⟨Z958,(R Z5758 u106 106),Z958,Z958⟩,⟨Z1990,(R (R Z6768 u13 13) u92 92),Z1990,Z1990⟩,⟨(R u53 Z2807 53),Z7221,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4724 u62 62) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1270 121),Z6006,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2319 u13 13),Z6913,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u64 Z3070 64),(R Z7373 u13 13),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z422 65),Z5358,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1522 u32 32) u62 62),(R Z6266 u13 13),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨(R u64 Z2460 64),Z7034,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3533,(R Z7582 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z715 15),(R Z5583 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1848 68),Z6622,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R Z7133 u94 94),Z2671,Z2671⟩,⟨Z3730,(R (R Z7736 u94 94) u108 108),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z990 4),(R Z5782 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2053,(R Z6796 u94 94),Z2053,Z2053⟩,⟨(R u64 Z2879 64),(R Z7250 u94 94),(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1334,Z6086,Z1334,Z1334⟩,⟨Z2349,(R Z6935 u92 92),Z2349,Z2349⟩,⟨(R u64 Z3218 64),(R Z7418 u108 108),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z493,(R Z5412 u120 120),Z493,Z493⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6330 u108 108),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2484,(R (R Z7057 u13 13) u92 92),Z2484,Z2484⟩,⟨Z3577,Z7627,Z3577,Z3577⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5700 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1917 117),Z6713,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),Z7160,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3786,(R Z7764 u94 94),Z3786,Z3786⟩⟩,⟨⟨Z1076,(R (R Z5809 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R (R Z6834 u92 92) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z7281,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4528 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4613 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),Z5854,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z6872,Z2210,Z2210⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7321 u13 13) u92 92),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5248 u87 87) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1391 u92 92),(R Z6150 u108 108),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2406,Z6980,Z2406,Z2406⟩,⟨Z3337,(R Z7479 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),Z5480,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1741,Z6462,Z1741,Z1741⟩,⟨Z2585,Z7089,Z2585,Z2585⟩,⟨Z3644,(R (R Z7688 u92 92) u94 94),Z3644,Z3644⟩⟩,⟨⟨Z899,(R (R (R Z5741 u62 62) u103 103) u126 126),Z899,Z899⟩,⟨Z1968,Z6744,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z7192 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3841,(R Z7834 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1219 96),Z5958,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2245,Z6897,Z2245,Z2245⟩,⟨(R u121 Z3036 121),(R (R Z7353 u13 13) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5310 u62 62) u87 87) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1473 u13 13),Z6217,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2428,Z7009,Z2428,Z2428⟩,⟨Z3465,(R Z7525 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u14 Z668 14),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1816 u103 103),(R Z6558 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2645,(R (R Z7118 u92 92) u94 94),Z2645,Z2645⟩,⟨Z3708,(R Z7715 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z5766 u62 62) u106 106) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2001,(R (R Z6774 u13 13) u108 108),Z2001,Z2001⟩,⟨(R u53 Z2817 53),Z7232,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4196 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4731 u62 62) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1277 121),Z6022,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,(R Z6920 u13 13),Z2323,Z2323⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7384 u13 13),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5373 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,(R Z6277 u13 13),Z1566,Z1566⟩,⟨(R u64 Z2464 64),Z7040,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3539,(R Z7591 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z725 15),(R Z5660 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1860 68),Z6642,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2695,Z7139,Z2695,Z2695⟩,⟨Z3738,(R (R Z7743 u94 94) u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5787 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2071,Z6803,Z2071,Z2071⟩,⟨(R u57 Z2920 57),Z7259,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5185 u62 62) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1338 u92 92),Z6102,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u14 Z2355 14),Z6942,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3257,(R Z7441 u92 92),Z3257,Z3257⟩⟩,⟨⟨Z529,Z5416,Z529,Z529⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6342,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2502 u108 108),(R (R Z7063 u13 13) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3583,(R Z7640 u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z817 1),Z5706,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1935,(R Z6720 u92 92),Z1935,Z1935⟩,⟨(R u53 Z2729 53),(R Z7165 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3792,Z7783,Z3792,Z3792⟩⟩,⟨⟨Z1090,(R (R Z5816 u62 62) u126 126),Z1090,Z1090⟩,⟨(R Z2131 u106 106),(R Z6842 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z7287,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4546 u62 62) u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4576 u106 106) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R (R (R Z5833 u62 62) u120 120) u126 126),Z1100,Z1100⟩,⟨Z2154,Z6849,Z2154,Z2154⟩,⟨(R u121 Z2945 121),(R (R Z7297 u13 13) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z251,(R Z5193 u87 87),Z251,Z251⟩,⟨Z1347,Z6118,Z1347,Z1347⟩,⟨(R u14 Z2366 14),Z6956,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3263,(R Z7450 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z546,(R Z5455 u103 103),Z546,Z546⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7071 u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3593,(R Z7649 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R Z5719 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,Z6727,Z1948,Z1948⟩,⟨(R u117 Z2737 117),(R (R Z7178 u13 13) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3809,Z7799,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4643 u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1151,Z5861,Z1151,Z1151⟩,⟨Z2228,(R Z6885 u13 13),Z2228,Z2228⟩,⟨(R u57 Z3003 57),(R (R Z7333 u13 13) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5267 u87 87) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1398,Z6162,Z1398,Z1398⟩,⟨(R u15 Z2411 15),(R Z6988 u92 92),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3355,(R Z7501 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z645,(R (R Z5497 u62 62) u126 126),Z645,Z645⟩,⟨(R Z1762 u106 106),(R (R Z6494 u92 92) u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z7098,Z2607,Z2607⟩,⟨Z3674,(R (R Z7695 u92 92) u94 94),Z3674,Z3674⟩⟩,⟨⟨Z914,(R (R (R Z5750 u62 62) u103 103) u126 126),Z914,Z914⟩,⟨Z1973,(R Z6754 u94 94),Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z7200,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3875,(R Z7846 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4713 u62 62) u120 120) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1242 57),Z5978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,(R Z6906 u92 92),Z2264,Z2264⟩,⟨(R u121 Z3041 121),(R (R Z7359 u13 13) u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z5317 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1496 u94 94),(R Z6234 u13 13),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2450 u79 79),(R Z7022 u108 108),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3493,Z7536,Z3493,Z3493⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R (R Z5557 u62 62) u126 126),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R u4 Z1827 4),(R Z6582 u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,(R Z7124 u92 92),Z2661,Z2661⟩,⟨Z3719,(R (R Z7725 u92 92) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z978 4),(R Z5774 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2033,Z6784,Z2033,Z2033⟩,⟨(R u53 Z2822 53),(R (R Z7238 u92 92) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5081,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1300,Z6050,Z1300,Z1300⟩,⟨Z2336,(R Z6925 u13 13),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7390 u13 13) u108 108),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z5401 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1571,Z6298,Z1571,Z1571⟩,⟨(R u64 Z2470 64),Z7047,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3547,(R Z7600 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z730 15),Z5675,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u53 Z1879 53),Z6666,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2713 u120 120),Z7148,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3763,(R (R Z7754 u94 94) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u53 Z1032 53),Z5797,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6823,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2928 57),Z7268,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4416 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4592,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z5839 u120 120),Z1114,Z1114⟩,⟨Z2161,Z6853,Z2161,Z2161⟩,⟨(R u57 Z2950 57),(R Z7301 u13 13),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z277,(R Z5215 u87 87),Z277,Z277⟩,⟨Z1364,(R Z6130 u94 94),Z1364,Z1364⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6964,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u64 Z3281 64),Z7464,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5467 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1720,(R Z6406 u92 92),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7075,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3601,Z7669,Z3601,Z3601⟩⟩,⟨⟨Z882,(R Z5724 u103 103),Z882,Z882⟩,⟨Z1957,Z6734,Z1957,Z1957⟩,⟨(R u117 Z2742 117),(R Z7182 u13 13),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3830,Z7805,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4668 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z5867,Z1182,Z1182⟩,⟨(R Z2236 u108 108),(R Z6890 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3013 57),(R Z7340 u13 13),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5290 u62 62) u87 87) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1420 u32 32),(R Z6190 u92 92),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2415,(R (R Z6996 u94 94) u108 108),Z2415,Z2415⟩,⟨Z3413,Z7509,Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5506 u62 62) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1782,(R Z6526 u92 92),Z1782,Z1782⟩,⟨Z2611,(R Z7107 u92 92),Z2611,Z2611⟩,⟨Z3683,(R Z7702 u92 92),Z3683,Z3683⟩⟩,⟨⟨Z935,(R Z5755 u106 106),Z935,Z935⟩,⟨Z1982,Z6761,Z1982,Z1982⟩,⟨(R u117 Z2786 117),(R Z7216 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4721 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1254 57),(R Z5990 u94 94),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z6910,Z2295,Z2295⟩,⟨(R u64 Z3059 64),(R Z7366 u13 13),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u65 Z415 65),Z5326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u14 Z1506 14),(R (R Z6254 u13 13) u94 94),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2454,(R Z7027 u108 108),Z2454,Z2454⟩,⟨Z3527,Z7576,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5575 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1836 4),Z6606,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,(R Z7130 u94 94),Z2667,Z2667⟩,⟨Z3725,(R Z7733 u94 94),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5779 u106 106) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2040,Z6789,Z2040,Z2040⟩,⟨Z2875,(R Z7245 u92 92),Z2875,Z2875⟩,(R (R (R Z4246 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5113 u62 62) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1312,Z6074,Z1312,Z1312⟩,⟨Z2346,(R Z6929 u13 13),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7400 u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5408 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1583 96),Z6318,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u64 Z2474 64),(R Z7054 u13 13),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3569,Z7620,Z3569,Z3569⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5696 u62 62) u126 126),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u117 Z1905 117),Z6690,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2717 u120 120),Z7155,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3780,(R (R Z7760 u94 94) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u117 Z1059 117),Z5804,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2089 57),Z6827,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),(R Z7278 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4608 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5848 u62 62) u120 120) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,Z6865,Z2196,Z2196⟩,⟨(R u121 Z2974 121),(R Z7305 u13 13),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z5232 u87 87),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1388 u92 92),Z6142,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2403,Z6976,Z2403,Z2403⟩,⟨Z3331,(R Z7474 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z563 4),(R Z5472 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1734,(R Z6430 u108 108),Z1734,Z1734⟩,⟨Z2581,Z7083,Z2581,Z2581⟩,⟨Z3637,(R Z7679 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z892,(R (R (R Z5736 u62 62) u103 103) u126 126),Z892,Z892⟩,⟨Z1964,Z6740,Z1964,Z1964⟩,⟨(R u117 Z2747 117),(R Z7186 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3837,(R Z7824 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4685 u62 62) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5871 u62 62) u120 120) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2240 u108 108),Z6894,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3027 121),(R (R (R Z7348 u13 13) u92 92) u108 108),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5305 u62 62) u87 87) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1470 u13 13),Z6210,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u15 Z2419 15),Z7005,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3462,(R Z7516 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z5532 u103 103) u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1813 u103 103),(R Z6546 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2635,Z7114,Z2635,Z2635⟩,⟨Z3691,(R Z7710 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R Z964 u87 87),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1995,(R (R Z6769 u13 13) u94 94),Z1995,Z1995⟩,⟨(R u53 Z2808 53),(R Z7222 u108 108),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3891⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4728,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1271 121),(R Z6010 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2320 u13 13),Z6914,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u64 Z3071 64),(R Z7379 u13 13),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5361 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z6270 u13 13),Z1553,Z1553⟩,⟨Z2461,(R Z7037 u13 13),Z2461,Z2461⟩,⟨Z3534,(R Z7584 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5584 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1851 68),Z6630,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,(R Z7134 u94 94),Z2677,Z2677⟩,⟨Z3733,(R Z7737 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5783 u106 106) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2055,Z6797,Z2055,Z2055⟩,⟨Z2882,(R (R Z7252 u94 94) u108 108),Z2882,Z2882⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5163 u62 62) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1335 u92 92) u94 94),Z6090,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2350,(R Z6936 u94 94),Z2350,Z2350⟩,⟨(R u64 Z3221 64),Z7431,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z5413 u62 62) u120 120) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1640 96),(R Z6331 u108 108),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2489,(R (R Z7058 u13 13) u94 94),Z2489,Z2489⟩,⟨Z3578,Z7628,Z3578,Z3578⟩⟩,⟨⟨(R u96 Z804 96),(R Z5702 u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1919 u103 103),(R Z6715 u13 13),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2726 53),Z7161,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3787,Z7773,Z3787,Z3787⟩⟩,⟨⟨Z1077,(R Z5811 u120 120),Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z6835 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z7283 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4538 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4614 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),(R (R Z5855 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,(R Z6874 u108 108),Z2212,Z2212⟩,⟨Z2999,(R (R Z7322 u13 13) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z5250 u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1392 u92 92),(R Z6151 u108 108),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2407,(R (R Z6982 u92 92) u94 94),Z2407,Z2407⟩,⟨Z3339,(R Z7480 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5486 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1744,Z6470,Z1744,Z1744⟩,⟨Z2598,(R Z7090 u108 108),Z2598,Z2598⟩,⟨Z3645,(R (R Z7691 u92 92) u94 94),Z3645,Z3645⟩⟩,⟨⟨Z901,(R (R Z5743 u103 103) u120 120),Z901,Z901⟩,⟨Z1969,Z6745,Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z7196,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3854,Z7838,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4700,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1222 96),Z5962,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,Z6898,Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R (R Z7354 u13 13) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z5311 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1485,Z6218,Z1485,Z1485⟩,⟨Z2430,Z7010,Z2430,Z2430⟩,⟨Z3467,(R (R Z7526 u94 94) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z669 14),(R Z5542 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1817 u103 103),(R Z6562 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2646,(R Z7119 u92 92),Z2646,Z2646⟩,⟨Z3710,(R Z7719 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R Z969 u87 87),(R Z5768 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2002,(R Z6775 u13 13),Z2002,Z2002⟩,⟨(R u53 Z2818 53),(R Z7233 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4732 u62 62) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1279 121),Z6029,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,(R (R Z6921 u13 13) u92 92),Z2325,Z2325⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7385 u13 13),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1567 15),(R Z6278 u13 13),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u64 Z2466 64),(R Z7042 u92 92),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3540,(R Z7593 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 (R Z726 u13 13) 15),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u15 (R Z726 u13 13) 15),(R u15 (R Z726 u13 13) 15)⟩,⟨(R u68 Z1863 68),Z6646,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R Z7140 u108 108),Z2700,Z2700⟩,⟨Z3739,(R Z7744 u94 94),Z3739,Z3739⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6809,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2921 57),(R Z7260 u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5188 u62 62) u120 120) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1339 u94 94),(R Z6106 u13 13),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u14 Z2357 14),Z6943,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3258 u128 128),(R Z7444 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5417 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6350,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7064 u13 13),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3585,(R Z7643 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5707 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z6721 u94 94),Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z7167,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3801,(R Z7787 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z1091,(R (R Z5821 u62 62) u126 126),Z1091,Z1091⟩,⟨Z2138,(R (R Z6843 u94 94) u108 108),Z2138,Z2138⟩,⟨(R u121 Z2940 121),Z7288,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4548 u62 62) u103 103) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27744 ok27744)
