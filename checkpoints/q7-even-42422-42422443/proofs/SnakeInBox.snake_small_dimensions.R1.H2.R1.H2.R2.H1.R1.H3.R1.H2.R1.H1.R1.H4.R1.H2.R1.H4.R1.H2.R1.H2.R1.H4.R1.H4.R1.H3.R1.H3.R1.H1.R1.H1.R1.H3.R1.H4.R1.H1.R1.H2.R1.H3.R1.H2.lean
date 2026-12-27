import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s39382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522861) (lf 990896381156114446) (lf 90119)) (node (lf 2214830105) (lf 927840488210939956) (lf 118760007204926) (lf 2214830105)) (node (lf 69823216705583) (lf 9298086841542593069086) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062977070778040516) (lf 1022431474018287628) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10403029131) (lf 3227993) (lf 5903651740395191353366) (lf 10403029131)) (node (lf 15637749925) (lf 1144027563506122759) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 8412679162496524402732) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 1022435873407041568) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812111379) (lf 9060319237) (lf 120958896783386) (lf 1812111379)) (node (lf 7010555477762724118670) (lf 954857684640038940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 7896161325630509187124) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 16845946950) (lf 958563) (lf 958563))) (node (node (lf 2080612379) (lf 954849991347306526) (lf 990899681167441956) (lf 2080612379)) (node (lf 3825623079) (lf 1080989262411497500) (lf 3825623079) (lf 3825623079)) (node (lf 48934106603545) (lf 1080981565829988428) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 101164465455116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3522871) (lf 846761402273316884) (lf 1597579)) (node (lf 55528894275619) (lf 927843786880041018) (lf 127556637229126) (lf 55528894275619)) (node (lf 4228325409) (lf 9371972897029367824414) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 15234875406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 7674566193072293806102) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 1035945570965700694) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 8412526041208705155118) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 1022413883576811558) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 102263641554972) (lf 7010501426313609642016) (lf 29139004497941)) (node (lf 7583703057) (lf 1135002771930857500) (lf 7583703057) (lf 7583703057)) (node (lf 679955) (lf 954865381221695546) (lf 679955) (lf 679955)) (node (lf 2056371) (lf 5903597691702104670220) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 1144001175226662919) (lf 8560262118987189125158) (lf 18143888236565)) (node (lf 466985) (lf 8412490003615593103390) (lf 466985) (lf 466985)) (node (lf 23220338714) (lf 8486466157483194499150) (lf 23220338714) (lf 23220338714)) (node (lf 3383707) (lf 14765096972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3227973) (lf 87970862596116) (lf 319495)) (node (lf 8412526037914533249156) (lf 113254932774917) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 7600869300864496861228) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 1022405086409916438) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911371) (lf 3408241) (lf 12617695254) (lf 96217938911371)) (node (lf 97318390243469) (lf 1080990363332509798) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 7896134300734210031662) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194319) (lf 1044959919931719728) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838675991) (lf 125351036682245) (lf 12617777184) (lf 5838675991)) (node (lf 3959857203) (lf 1026922976333217820) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 8855392020763685584954) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974951) (lf 6493947545257412608012) (lf 974951) (lf 974951))) (node (node (lf 34636696870935) (lf 1026915281966759980) (lf 990900781484392496) (lf 34636696870935)) (node (lf 105015911276699) (lf 6862999530218191224862) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652339712158) (lf 9371972926716181774420) (lf 139652339712158) (lf 139652339712158)) (node (lf 3195157) (lf 990874390923231246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3244369) (lf 855787293226024980) (lf 1384581)) (node (lf 2751782949) (lf 138546787221509) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276696404100) (lf 1035922479140929580) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 614443) (lf 124807187480602) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3391869) (lf 846764701210902554) (lf 3288604689)) (node (lf 34637770711055) (lf 810734797835190300) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 9298239972726016966702) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225344864161882050265136) (lf 1859772) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825475609) (lf 139647037456412) (lf 127554087092256) (lf 3825475609)) (node (lf 11363716796102272647188) (lf 1035941170838618140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104419557713788998) (lf 9372080998813587701818) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 15571026104) (lf 990879888347234316) (lf 15571026104) (lf 15571026104))) (node (node (lf 12819112095) (lf 954858787440328750) (lf 120959568150598) (lf 12819112095)) (node (lf 138551150149804) (lf 8855274911780210950174) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892579) (lf 9372081021903331885156) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 7231844330904412749838) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 114358739402766) (lf 548883)) (node (lf 88521290481808) (lf 1026919680013271092) (lf 990900782826569796) (lf 88521290481808)) (node (lf 8523341855) (lf 8486457123895660675102) (lf 8523341855) (lf 8523341855)) (node (lf 1062975421309026468) (lf 15234859020) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11476787339) (lf 3391835) (lf 7231817313704694988822) (lf 11476787339)) (node (lf 1400875) (lf 1035944471454072916) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 9371909854331165917228) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 16845635616) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 86863432089607) (lf 104463939911706) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 1080958476085461020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 8412679166894570913844) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 15235416144) (lf 974931) (lf 974931))) (node (node (lf 2080595987) (lf 1026907585385365534) (lf 8560081975002093977638) (lf 2080595987)) (node (lf 3825524759) (lf 1135033558256893980) (lf 3825524759) (lf 3825524759)) (node (lf 1549287205720621080) (lf 1080989262411497548) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 210015244632126) (lf 7305766414088694906892) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7969687075554907602964) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 963872583764852794) (lf 14765719640) (lf 88253503491431971867082756)) (node (lf 175926021652528) (lf 9298239963929923944478) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243913) (lf 1022407285298987028) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 94567463469188) (lf 3457383) (lf 7010510428015306260502) (lf 94567463469188)) (node (lf 24741897609229) (lf 1135024762768031830) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 7822257252446690033710) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 1130507971215212582) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980732527781374738436) (lf 113254932381701) (lf 91270202834976) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 927840484519739420) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 1080966172667117626) (lf 14430134467) (lf 14430134467)) (node (lf 1126035161941164210) (lf 6493920523659648335884) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1279039888305635348) (lf 810742494416699397) (lf 990893084902883376) (lf 1279039888305635348)) (node (lf 101716906541208) (lf 9371720695450234617886) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353237) (lf 8486529207877977800782) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 5903624714399380570126) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3260743) (lf 7231862348601457147924) (lf 1368199)) (node (lf 56628003282983) (lf 116557158711372) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505183301) (lf 8855247897879028072492) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145161) (lf 124807187447830) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600770206283894702214) (lf 3506545) (lf 104463671476246) (lf 7600770206283894702214)) (node (lf 130304812884109) (lf 1144040757645852677) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386380) (lf 9371873826633658515502) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 124807187726392) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 126452763508764) (lf 990899680899006496) (lf 7895918115861830975622)) (node (lf 3959840803) (lf 1144016568389681180) (lf 3959840803) (lf 3959840803)) (node (lf 121510330785941) (lf 8855401027962940342330) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023639) (lf 7674539165976971395084) (lf 2023639) (lf 2023639))) (node (node (lf 10551816850933027127310) (lf 1080958477495304236) (lf 8560262124484747264048) (lf 10551816850933027127310)) (node (lf 9224227824150619963546) (lf 7896017198347805163550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777873) (lf 8486529212276024311894) (lf 1777873) (lf 1777873)) (node (lf 3162391) (lf 846761401870663694) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646737) (lf 3375445) (lf 990896381558767636) (lf 1646737)) (node (lf 3288670245) (lf 139646433067015) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 7822347323339725979692) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 138003474497562) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 3506557) (lf 7674566195271317061658) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 954849988058529820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448463) (lf 927840484519936052) (lf 14027448463) (lf 14027448463)) (node (lf 132507191877809) (lf 1022435875420307518) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780631) (lf 783713199668314117) (lf 990883188492779556) (lf 10805780631)) (node (lf 101716973740181) (lf 963886874261880860) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384967) (lf 1035941170838618188) (lf 14564384967) (lf 14564384967)) (node (lf 2072701) (lf 90169349013516) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 1035923580733145134) (lf 14497054808) (lf 10671579279)) (node (lf 4228341791) (lf 954849988058906654) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971941) (lf 1022395190134030348) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359011) (lf 87970459942926) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 127552879132686) (lf 1335429)) (node (lf 11208532131) (lf 1135006070465789957) (lf 14765555780) (lf 11208532131)) (node (lf 140200551866527) (lf 8412679154799943008286) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 1022405085873045518) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 84672461881366) (lf 7453250302387237781643)) (node (lf 3959775267) (lf 1135023662652096517) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 9371972904725949218860) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 138001327095844) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 94567060045852) (lf 108861986488346) (lf 10403111059)) (node (lf 62125695688749) (lf 837765192095219740) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 9371909858729212428340) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 16846094424) (lf 679987) (lf 679987))) (node (node (lf 102815008776339) (lf 1035914782559158279) (lf 8560118003799113007142) (lf 102815008776339)) (node (lf 7986470951) (lf 1144052852273938460) (lf 7986470951) (lf 7986470951)) (node (lf 14564384921) (lf 1135039055815114828) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678910) (lf 990899679556829196) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 303109) (lf 3375425) (lf 6125039689778361270292) (lf 303109)) (node (lf 125905424130211) (lf 1026922978548154426) (lf 125905424130211) (lf 125905424130211)) (node (lf 175925618933792) (lf 6862972516317008347180) (lf 175925618933792) (lf 175925618933792)) (node (lf 13282128667113555558440) (lf 1022421578950361108) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863553039) (lf 3309929) (lf 846773497035620374) (lf 43433863553039)) (node (lf 11068532859376786292772) (lf 1035953267547095140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647243) (lf 9297996778346138517550) (lf 647243) (lf 647243)) (node (lf 8523735143) (lf 1022435873809694758) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136316053) (lf 116553869918213) (lf 990888685782564896) (lf 117110136316053)) (node (lf 797232803100295312) (lf 1035926877187244060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369477) (lf 7896134307331279798330) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 7969660049559096819724) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 94563100622853) (lf 936852088397889584) (lf 1302559)) (node (lf 1414164371814563866) (lf 7600842271570151194654) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1761439) (lf 9371981930616901648462) (lf 1761439) (lf 1761439)) (node (lf 3244301) (lf 5682272792713718054926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 6789149498030877360148) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 117656804573260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 7822257251347178405932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 1022435872735952918) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3473779) (lf 118757322850326) (lf 1187857)) (node (lf 8707709976289488486540) (lf 1135039056419192944) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 8412679163596036030510) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974385) (lf 16845832248) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 131948911755271) (lf 108862389141536) (lf 1253401)) (node (lf 12148170899) (lf 125351037075484) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 8855464078357723643962) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 6051252709085342334988) (lf 16577798361) (lf 16577798361))) (node (node (lf 88521357615247) (lf 1144008871808172037) (lf 127555160834096) (lf 88521357615247)) (node (lf 139100906021045) (lf 9297969747952281223198) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832836769) (lf 9298194958719975735382) (lf 14832836769) (lf 14832836769)) (node (lf 3375389) (lf 7674539167076483022862) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767374980) (lf 3359063) (lf 107762072190996) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 1026933973664432206) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 8855364991469339918380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 1022408385615937568) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 3408255) (lf 6789149501329412243482) (lf 11879456909)) (node (lf 105015240155303) (lf 1080950779503951900) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893165199) (lf 1035926877187440692) (lf 13893165199) (lf 13893165199)) (node (lf 132506789224625) (lf 16845881406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393365) (lf 810734803405406238) (lf 96768029491236) (lf 12416393365)) (node (lf 103916265447573) (lf 1135023662652096540) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134423) (lf 963886874261880908) (lf 14430134423) (lf 14430134423)) (node (lf 25502392428) (lf 91268860657676) (lf 25502392428) (lf 25502392428))) (node (node (lf 12819095703) (lf 1135002772535476270) (lf 7969876249829001691198) (lf 12819095703)) (node (lf 1040447) (lf 1080950779504328734) (lf 1040447) (lf 1040447)) (node (lf 107598678076773038304280644) (lf 1022405085738827788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 846773496498749454) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 990874391325884436) (lf 1335431)) (node (lf 12013854883) (lf 1144013269854748679) (lf 990910678565584966) (lf 12013854883)) (node (lf 139650796044446) (lf 9371909846634584522782) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805189808295) (lf 124807187382286) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143965709) (lf 3391845) (lf 846764700942467094) (lf 42333143965709)) (node (lf 12550774955) (lf 1144030862041055239) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 9372026947921477763116) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 1022431475628900388) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 98964972404764) (lf 118757591285786) (lf 14161240211)) (node (lf 3288703017) (lf 963865983540641820) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 9371981916323250487348) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 15571116136) (lf 2023635) (lf 2023635))) (node (node (lf 102265185853586) (lf 1134993976442454046) (lf 7231979452087373643814) (lf 102265185853586)) (node (lf 11437512784544570589206) (lf 774706002426953758) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14564368537) (lf 8412670173988967317582) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 990906276626694156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 3506497) (lf 7231844334202947633172) (lf 1351813)) (node (lf 125905692598437) (lf 1080966174076698682) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 8412499018511429255212) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 124809334915092) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590043142) (lf 3506539) (lf 990893083158052886) (lf 81605370723245044590043142)) (node (lf 97318390292645) (lf 1135032458745249797) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263322349706) (lf 963865983540887598) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523735087) (lf 124807187660848) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087049461892) (lf 117653515763717) (lf 855787294031331360) (lf 954862087049461892)) (node (lf 1080961229026295952) (lf 102259682131996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544182333624451366932) (lf 9371873833230728282170) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 5903633720499123699724) (lf 8523800679) (lf 8523800679))) (node (node (lf 18144022421519) (lf 954857684640038917) (lf 990896383437815856) (lf 18144022421519)) (node (lf 105016045559963) (lf 8486285987109820284958) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114521807) (lf 8486466160781729382484) (lf 17114521807) (lf 17114521807)) (node (lf 3244303) (lf 7010438366023221690382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3440975) (lf 7010555462912068419604) (lf 1384583)) (node (lf 8486285992611741450374) (lf 126452763508812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954873085387358340) (lf 927836086473424940) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909387) (lf 1022407285701640218) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3449251) (lf 6051252716781923729434) (lf 5435957263)) (node (lf 34637904994343) (lf 1144052852273938439) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 8486529190285791756334) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695761) (lf 124808529936464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972893719) (lf 138546786828295) (lf 990910676015448096) (lf 5972893719)) (node (lf 1482805) (lf 139646433067036) (lf 1482805) (lf 1482805)) (node (lf 990910679573102740) (lf 9298194943326812946490) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16510681304) (lf 7010483400919983849484) (lf 16510681304) (lf 16510681304))) (node (node (lf 105014166282391) (lf 810743599364210734) (lf 14765457464) (lf 105014166282391)) (node (lf 1135011022429913260) (lf 7822257243650597011486) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 9372081014206750490710) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 6493974567954688507918) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885787659) (lf 3490135) (lf 990910675210141716) (lf 2885787659)) (node (lf 12416524455) (lf 1135020364721520718) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 8412670155297269645356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 124807187529760) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 3539327) (lf 990888685379911706) (lf 14027202705)) (node (lf 131403519221903) (lf 810742494416699420) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 7822347327737772490804) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 1022431477910601798) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14564139161) (lf 86870478913566) (lf 855787294299766820) (lf 14564139161)) (node (lf 846777897163571348) (lf 1080981565829988380) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804116066455) (lf 1135023662652096588) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105000063164) (lf 7674638245168773726220) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18144022470673) (lf 837768490630152197) (lf 108864402407486) (lf 18144022470673)) (node (lf 4228341807) (lf 7896134291938117009438) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132933) (lf 1022418279878557708) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 990893082621181966) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548871) (lf 3359023) (lf 104463134605326) (lf 548871)) (node (lf 10625473221738958618640) (lf 954862082686615557) (lf 1044956072580546622) (lf 10625473221738958618640)) (node (lf 69823216705567) (lf 9371873817837565493278) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062977070778040484) (lf 1022435872064864268) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11476770955) (lf 3277145) (lf 6493947550754970746902) (lf 11476770955)) (node (lf 12416589993) (lf 1144027564110495822) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 8486466138791496826924) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 124809335013408) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 138547525812229) (lf 12617728026) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 963864884028997660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 8412670159695316156468) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 972891875365814352) (lf 958547) (lf 958547))) (node (node (lf 1946378259) (lf 954849991481524254) (lf 14765293604) (lf 1946378259)) (node (lf 4228325415) (lf 1135032458745249820) (lf 4228325415) (lf 4228325415)) (node (lf 12691760790363645214744) (lf 1135024762163740748) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 210015244697710) (lf 855787292689154060) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7010456383720266088468) (lf 1335443)) (node (lf 55528357437477) (lf 954865381221548037) (lf 118761215164496) (lf 55528357437477)) (node (lf 4228259873) (lf 8855473070163815612446) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 16845488142) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098436) (lf 3359079) (lf 7969714098252183502870) (lf 81000834017453136398098436)) (node (lf 12550758563) (lf 1035945571099918422) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 9371756733043346669614) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 1022418281623388198) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801155093) (lf 5100503045) (lf 90170691190816) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 1144009971319816220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 963872580610654266) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 7674485122781442850828) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1144001175831429150) (lf 118758396592166) (lf 18143888236557)) (node (lf 466969) (lf 8486276979910565527582) (lf 466969) (lf 466969)) (node (lf 23220273178) (lf 8855401038958056620110) (lf 23220273178) (lf 23220273178)) (node (lf 3178761) (lf 127552744914956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3260741) (lf 6789140490831622602772) (lf 581639)) (node (lf 8412526040113556504708) (lf 113258623778892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128323) (lf 7896017206044386557996) (lf 46734412128323) (lf 46734412128323)) (node (lf 132506789388489) (lf 1022408384944848918) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113811198697611) (lf 3441009) (lf 7231979443291280621590) (lf 113811198697611)) (node (lf 130304007577765) (lf 1135033558256893957) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 8412643134799017001006) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194287) (lf 11811971120) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838725143) (lf 125353251864604) (lf 7674701306558673305632) (lf 5838725143)) (node (lf 3557187619) (lf 1035930175722176540) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530437) (lf 9371900854828492554298) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 846761401736445964) (lf 974935) (lf 974935))) (node (node (lf 34636696870927) (lf 1035922479140667397) (lf 108863462883376) (lf 34636696870927)) (node (lf 105015911211163) (lf 810734799445983262) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810649) (lf 9371981933915436531796) (lf 1810649) (lf 1810649)) (node (lf 3227925) (lf 82472901722126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646725) (lf 3260753) (lf 972880883537870868) (lf 1646725)) (node (lf 3288670247) (lf 138547391594572) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1080958476085723180) (lf 1630279) (lf 1630279)) (node (lf 13355938164704931299370) (lf 1022421579353014298) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5436088337) (lf 3416479) (lf 7010483408616565243930) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 837756396002066460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448519) (lf 9372026949020989390894) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510795824) (lf 2056380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 774706000279355397) (lf 6789149506826970382372) (lf 5972959257)) (node (lf 11363716797751741415444) (lf 1080977167783411740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12618104419557713788950) (lf 954876376337989708) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 87970325725196) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031895) (lf 963865986695086126) (lf 120960239239248) (lf 105014032031895)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 9298240003512342544486) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 7305631307199385174030) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 990910674807488526) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1035926879268028468) (lf 114362363281476) (lf 2617548835)) (node (lf 69823216607263) (lf 8855392005370522796062) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3440987) (lf 7305604289999667413014) (lf 13624270987)) (node (lf 3154485291) (lf 1035944471588290644) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 8486529189186280128556) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 1022408385884373028) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 86870478536732) (lf 990899680496353306) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 1135001672419213340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 8486466143189543338036) (lf 132505178595529) (lf 132505178595529)) (node (lf 974899) (lf 16846028880) (lf 974899) (lf 974899))) (node (node (lf 2080595979) (lf 1026907585519583262) (lf 96768163708966) (lf 2080595979)) (node (lf 4228276263) (lf 1144040757645852700) (lf 4228276263) (lf 4228276263)) (node (lf 14564384981) (lf 1144039658134208588) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563640382) (lf 7969849200743446724620) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1089541) (lf 3506491) (lf 990876590349172756) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 963872580610506759) (lf 127557845188696) (lf 88255274378863047984037892)) (node (lf 175926021652512) (lf 9372026940224896368670) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454243881) (lf 1022408384810631188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 94567664820356) (lf 3506535) (lf 7305658333195195957270) (lf 94567664820356)) (node (lf 26941055082509) (lf 1135024762902249558) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996995) (lf 7896044228741662457902) (lf 5167996995) (lf 5167996995)) (node (lf 8523751535) (lf 1022424878693253158) (lf 8523751535) (lf 8523751535))) (node (node (lf 83418980840614172431630340) (lf 113258623778844) (lf 846773497706709024) (lf 83418980840614172431630340)) (node (lf 132503030849681) (lf 954862082686615580) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1135009369000869946) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 846758103201513484) (lf 8389566565) (lf 8389566565))) (node (node (lf 1279039888305635340) (lf 810742499852582956) (lf 101166881374256) (lf 1279039888305635340)) (node (lf 1531963) (lf 6641611579735509680158) (lf 1531963) (lf 1531963)) (node (lf 16913244372) (lf 8855464089352839921742) (lf 16913244372) (lf 16913244372)) (node (lf 3293449) (lf 846758103335731214) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3342663) (lf 7305649324896429572116) (lf 1630343)) (node (lf 6912548903) (lf 116553870311431) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 9371756731943835041836) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145129) (lf 1022421579084578838) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 990900779739562006) (lf 7600842263877932630150)) (node (lf 6936768500368374268044) (lf 1144040758115811430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 7896161322331974303790) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 1022421581366280248) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 126452897726492) (lf 7674737335355692335136) (lf 963853893275631750)) (node (lf 3959840787) (lf 113254932774940) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 9298122885732774887482) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 7969687071156861091852) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850933027094542) (lf 1080958477629521964) (lf 118759067680816) (lf 10551816850933027094542)) (node (lf 9224218816401005428890) (lf 8412526032412612132894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777825) (lf 8855464093750886432854) (lf 1777825) (lf 1777825)) (node (lf 3227927) (lf 7010456380421731205134) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384601) (lf 3424597) (lf 104463537258516) (lf 1384601)) (node (lf 3825541157) (lf 139647037456460) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 7896134299634698403884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 15234973722) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3539325) (lf 7969714100451206758426) (lf 11879456911)) (node (lf 97318524510375) (lf 963857187447488540) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 954862082686812212) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856721) (lf 1044959920871243838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393367) (lf 783713205506916382) (lf 91270471270436) (lf 12416393367)) (node (lf 103915996995749) (lf 1026937269984591900) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384919) (lf 1080977167783411788) (lf 14564384919) (lf 14564384919)) (node (lf 208915598835820) (lf 6494001588452941152268) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12819095707) (lf 1080959577006932014) (lf 127558114312296) (lf 12819095707)) (node (lf 8523341883) (lf 963857187447865374) (lf 8523341883) (lf 8523341883)) (node (lf 64328477483045) (lf 1022398488668962828) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178789) (lf 6789149494732342476814) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 5682272796012252938260) (lf 1597573)) (node (lf 11476967587) (lf 1135006071070359604) (lf 127556503011396) (lf 11476967587)) (node (lf 140200551768223) (lf 8486466131094915432478) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 1022408384407977998) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3318163) (lf 6125039690877872898070) (lf 1155085)) (node (lf 3959775243) (lf 1135023663256404052) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 9298194935630231552044) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 1022421580024102948) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 95666437472284) (lf 990906277566218266) (lf 12013723795)) (node (lf 3288719401) (lf 95662612267036) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 9298185932829023305780) (lf 16174948497) (lf 16174948497)) (node (lf 13651122103079349665842) (lf 1859804) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102815008776331) (lf 1035914784774340638) (lf 101166210285606) (lf 102815008776331)) (node (lf 11437260579666500304918) (lf 6420241643651337650206) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 14564368585) (lf 1144046255204073548) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 107761535320076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3408193) (lf 6493974571253223391252) (lf 565253)) (node (lf 99517413499043) (lf 1035930177802911802) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 783720898263105580) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960348811304) (lf 1022424877485293588) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43433863667727) (lf 3359083) (lf 7010555464011580047382) (lf 43433863667727)) (node (lf 11068532859376786292748) (lf 1035953267681312868) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 614411) (lf 9371783754641110941742) (lf 614411) (lf 614411)) (node (lf 7449927759) (lf 15235072038) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 116557158711324) (lf 96767761055776) (lf 810731505810817156)) (node (lf 1080961229026328744) (lf 1080962874132037660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 8486430117691059191866) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 990873291277369356) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454295) (lf 94566926090284) (lf 120958896963632) (lf 18144022454295)) (node (lf 1414162721943142426) (lf 7822203200455068467230) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2089167) (lf 9298239990318203011150) (lf 2089167) (lf 2089167)) (node (lf 3260685) (lf 5903633721598635327502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1106053) (lf 3490125) (lf 990883187419037716) (lf 1106053)) (node (lf 127005338443943) (lf 125351037075461) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 8412553061706957799468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893003) (lf 15234940950) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3506547) (lf 1044956069896192022) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 1144046255673950320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 8855401021365870575662) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 124807321976894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910037) (lf 131950455947292) (lf 7969930276531855818784) (lf 1677910037)) (node (lf 12550824099) (lf 126450682920988) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217476) (lf 9298185936127558189114) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577798329) (lf 6125039685380314759180) (lf 16577798329) (lf 16577798329))) (node (node (lf 105014166282395) (lf 1144008872278605868) (lf 855787295641944120) (lf 105014166282395)) (node (lf 139100906021037) (lf 9371756724247253647390) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832771233) (lf 9371981935014948159574) (lf 14832771233) (lf 14832771233)) (node (lf 3440925) (lf 990876589946519566) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3408215) (lf 990900779605344276) (lf 1138699)) (node (lf 7046897705) (lf 1035941170838618117) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 9298086849239174463532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 792721501991600160) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3441023) (lf 990883187821690906) (lf 14026940557)) (node (lf 97318524477583) (lf 1134993975837704220) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 1080962874132234292) (lf 16040714383) (lf 16040714383)) (node (lf 1085498367919587536) (lf 1022425980218163268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877013) (lf 837756401035460638) (lf 7231952429390097743908) (lf 14563877013)) (node (lf 101716973625493) (lf 1144030862041055260) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1026937269984591948) (lf 118211661586583) (lf 118211661586583)) (node (lf 208915598835820) (lf 846773496364531724) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12819095695) (lf 1135002772669693998) (lf 990899682912272446) (lf 12819095695)) (node (lf 4228243487) (lf 1134993975838081054) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280612) (lf 1022407284762116108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 7010555459613533536270) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 82473304375316) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1144013270459334708) (lf 118760544075846) (lf 8338730055520019054755)) (node (lf 1144019321196232862) (lf 8486529181489698734110) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394310) (lf 1022421578547707918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 3424613) (lf 7010483406417541988374) (lf 42334217805837)) (node (lf 11611234443) (lf 1144030862645379156) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 9372080991117006307372) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 1022435873675477028) (lf 16980517101) (lf 16980517101))) (node (node (lf 7748434236364146507923) (lf 98965106622492) (lf 14765211674) (lf 7748434236364146507923)) (node (lf 3288702993) (lf 1026916379263352860) (lf 3288702993) (lf 3288702993)) (node (lf 696403) (lf 9372026952319524274228) (lf 696403) (lf 696403)) (node (lf 2023603) (lf 16846225512) (lf 2023603) (lf 2023603))) (node (node (lf 102265185853578) (lf 1134993975837704199) (lf 990896382766727206) (lf 102265185853578)) (node (lf 11437512784544167936022) (lf 7600833264370896437278) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777865) (lf 8855392031758801862734) (lf 1777865) (lf 1777865)) (node (lf 3449251) (lf 114358605185036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1613957) (lf 3522881) (lf 7674566191972782178324) (lf 1613957)) (node (lf 125906229502117) (lf 1135009369605242938) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 9297942734051098345516) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 15234924564) (lf 16175145191) (lf 16175145191))) (node (node (lf 96216999387275) (lf 3539307) (lf 101165136543766) (lf 96216999387275)) (node (lf 103915728511147) (lf 1135032459349426276) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 1035923578652557358) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 1022421580829409328) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813060) (lf 117656670355484) (lf 882808891795603488) (lf 954862087250813060)) (node (lf 1080961228892078224) (lf 927843783054671900) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623764) (lf 7896161328929044070458) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 990874390789013516) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636831121431) (lf 954857687928700972) (lf 104465416306736) (lf 34636831121431)) (node (lf 103916399648923) (lf 8855220868584682405918) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430101663) (lf 8855401042256591503444) (lf 14430101663) (lf 14430101663)) (node (lf 3260687) (lf 7231799294908138962958) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3457359) (lf 990888684977258516) (lf 1646727)) (node (lf 1035920284480454790) (lf 126452897726540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 954857684640301100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 1022408385213284378) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3187075) (lf 6125039693076896153626) (lf 2214731789)) (node (lf 26941189316623) (lf 1144052852877934716) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 9371972905825460846638) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129454063665) (lf 124809066807384) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 138547525812252) (lf 118757993938976) (lf 2214797333)) (node (lf 31339638464533) (lf 954876376337989660) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9371981919621785370682) (lf 1761367) (lf 1761367)) (node (lf 16510681272) (lf 7231844329804901122060) (lf 16510681272) (lf 16510681272))) (node (node (lf 10805829783) (lf 837765197128482862) (lf 12752224318) (lf 10805829783)) (node (lf 138551150198964) (lf 7896044219945569435678) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 9298194966416557129828) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 6789122473134578204686) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1812062219) (lf 3539287) (lf 118757188632596) (lf 1812062219)) (node (lf 15637749927) (lf 1135020364855738446) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 8486457131592242069548) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 1022421579755667488) (lf 2056395) (lf 2056395))) (node (node (lf 7674638256168252850316) (lf 86870478536709) (lf 96767358402586) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 837764092583575580) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523155985) (lf 7896134304032744914996) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367650955440) (lf 1022435875957178438) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7969822190145161576596) (lf 927828393583034398) (lf 120958896865316) (lf 7969822190145161576596)) (node (lf 828761849185206420) (lf 1135024762163740700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 1144030862041055308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104999932092) (lf 990888684440387596) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 2214846493) (lf 837768495663366196) (lf 990906279982137406) (lf 2214846493)) (node (lf 4228341791) (lf 8412643126002923978782) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 124807187365900) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440941) (lf 101164599672846) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155659) (lf 3408175) (lf 990900779202691086) (lf 155659)) (node (lf 10805829785) (lf 954862085975212084) (lf 14765506622) (lf 10805829785)) (node (lf 4228243487) (lf 7896161313535881281566) (lf 4228243487) (lf 4228243487)) (node (lf 8707908163813707907236) (lf 124809334849548) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624254603) (lf 3342681) (lf 846761402407534614) (lf 13624254603)) (node (lf 15637815465) (lf 963886877416013908) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 8855401020266358947884) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 1044959918857977888) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 86863432089605) (lf 7674701303260138422298) (lf 1812127763)) (node (lf 8781442908838841073806) (lf 1026915279751708700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396576851988690042896) (lf 9298113875234985246772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 1022435876628267088) (lf 958515) (lf 958515))) (node (node (lf 1946378251) (lf 963857190602063902) (lf 7969786164642314584102) (lf 1946378251)) (node (lf 4228325399) (lf 1144039658134208540) (lf 4228325399) (lf 4228325399)) (node (lf 12691760790363645214744) (lf 1144031961552699468) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884563640382) (lf 120958896668684) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7305604288900155785236) (lf 1597587)) (node (lf 55528894308389) (lf 954865384510095418) (lf 14765654096) (lf 55528894308389)) (node (lf 3825606689) (lf 9298194927933650157598) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 1022401787740766228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774698310208405636) (lf 3408231) (lf 990879889018322966) (lf 774698310208405636)) (node (lf 12550758539) (lf 1080981567239487574) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 837765193303277614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135039063399366828) (lf 124807187578918) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46732801187861) (lf 8926101532) (lf 6494001599448057430048) (lf 46732801187861)) (node (lf 97318524526737) (lf 837768490630152220) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916739) (lf 1026922976333365306) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 990869992742436876) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 783720902088310828) (lf 14765309990) (lf 15944730714125)) (node (lf 12416622761) (lf 8855211861385427648542) (lf 12416622761) (lf 12416622761)) (node (lf 190221015138330) (lf 9298122896727891165262) (lf 190221015138330) (lf 190221015138330)) (node (lf 3211529) (lf 5534689832924518449166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3342661) (lf 846766899831537684) (lf 1171591)) (node (lf 8412526040113757855876) (lf 113258757996620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505150531) (lf 8412526040109193527340) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638241481) (lf 1022413882503069718) (lf 15638241481) (lf 15638241481))) (node (node (lf 113811198828687) (lf 3457393) (lf 7674701301061115166742) (lf 113811198828687)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 8486430111093989425198) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718439) (lf 15235153968) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 125353386082332) (lf 990896382364074016) (lf 84023517438318590189256710)) (node (lf 483379) (lf 1080966172666970140) (lf 483379) (lf 483379)) (node (lf 119311307530389) (lf 8412679170193105797178) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 7010456379322219577356) (lf 2089207) (lf 2089207))) (node (node (lf 34636696838159) (lf 1035922481221517356) (lf 990906279042613296) (lf 34636696838159)) (node (lf 9224227824150620029098) (lf 7600869293167915466782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810641) (lf 9372026969911710318676) (lf 1810641) (lf 1810641)) (node (lf 3277077) (lf 5903651735997144842254) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253521) (lf 3293521) (lf 120958896734228) (lf 1253521)) (node (lf 3825541159) (lf 139646433067013) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 1135001672419475500) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 1130517866014703642) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3441021) (lf 7231844337501482516506) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 86866519113756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 9372080992216517935150) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 1022424880303865918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5973155865) (lf 774706006252159006) (lf 7010510435711887654948) (lf 5973155865)) (node (lf 103916265447603) (lf 1135020364117164060) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511405016791359471638) (lf 963883575726948428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089211) (lf 846766899294666764) (lf 2089211) (lf 2089211))) (node (node (lf 10671579287) (lf 963865986829303854) (lf 13960183888) (lf 10671579287)) (node (lf 516155) (lf 9371783745845017919518) (lf 516155) (lf 516155)) (node (lf 1859747) (lf 9372081023002843512934) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 7674566188674247294990) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 118756785979406) (lf 1138821)) (node (lf 2885984291) (lf 1080962874132037637) (lf 990910678431367236) (lf 2885984291)) (node (lf 105015911243935) (lf 9298113863140357341214) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 1022399588314824718) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3473755) (lf 7674539171474529533974) (lf 11476885643)) (node (lf 3959791659) (lf 1080980466318344197) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 8855464070661142249516) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 1022418281489170468) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 94560953008133) (lf 107762474844186) (lf 12013707411)) (node (lf 1450033) (lf 1144008871808172060) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 8855401024664405458996) (lf 16174948559) (lf 16174948559)) (node (lf 811091) (lf 124809335472216) (lf 811091) (lf 811091))) (node (node (lf 3959676955) (lf 1035914782559158277) (lf 7010591501604692099110) (lf 3959676955)) (node (lf 3422871575) (lf 1135039055815114780) (lf 3422871575) (lf 3422871575)) (node (lf 14564384981) (lf 1135033558256894028) (lf 14564384981) (lf 14564384981)) (node (lf 17114783935) (lf 990896381021896716) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 106501) (lf 3522875) (lf 84672327663636) (lf 106501)) (node (lf 88255274414891845003001860) (lf 963872583899070522) (lf 15571058792) (lf 88255274414891845003001860)) (node (lf 175926021586976) (lf 9372080983420424912926) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454227529) (lf 1022418280415428628) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3539303) (lf 990883187553255446) (lf 1171471)) (node (lf 59926403915789) (lf 1144031962022789206) (lf 59926403915789) (lf 59926403915789)) (node (lf 630859) (lf 8412553062806469427246) (lf 630859) (lf 630859)) (node (lf 7584211023) (lf 1022425978204897318) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840616371656237060) (lf 113254932381703) (lf 7010555469509138186272) (lf 83418980840616371656237060)) (node (lf 132503030833321) (lf 963869282075574300) (lf 132503030833321) (lf 132503030833321)) (node (lf 963886882651390098) (lf 1144016568389828666) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8389566549) (lf 7010429357724455305228) (lf 8389566549) (lf 8389566549))) (node (node (lf 1279038238836817932) (lf 837764092583575557) (lf 855787295105073200) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 6862972508620426952734) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1761487) (lf 9371972923417646891086) (lf 1761487) (lf 1761487)) (node (lf 3326217) (lf 990873291411587086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3375437) (lf 90169885884436) (lf 204817)) (node (lf 6912532515) (lf 117653516156933) (lf 6912532515) (lf 6912532515)) (node (lf 55531042086981) (lf 837764093791649836) (lf 55531042086981) (lf 55531042086981)) (node (lf 8855486620552901755048) (lf 1022424877619511318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574581174406) (lf 3391859) (lf 990906277297782806) (lf 7600842271574581174406)) (node (lf 8707709976289488486564) (lf 1144040758250029158) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531337228) (lf 8855392014166615818286) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040714415) (lf 1044959920468590648) (lf 16040714415) (lf 16040714415))) (node (node (lf 963857191877664902) (lf 131948911755269) (lf 7969885240535582031904) (lf 963857191877664902)) (node (lf 12550840499) (lf 116553870311452) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 9371909862027747311674) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 990876589812301836) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551816850382935736334) (lf 1135001672419213317) (lf 1044956071641022512) (lf 10551816850382935736334)) (node (lf 9224227823600260169882) (lf 8486313008707584557086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1712289) (lf 9371972927815693402198) (lf 1712289) (lf 1712289)) (node (lf 3277079) (lf 7231817309306648477710) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646745) (lf 3473749) (lf 7305793440084505690132) (lf 1646745)) (node (lf 7046766629) (lf 954876379626373198) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 8412643133699505373228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 16845586458) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3359103) (lf 990879889286758426) (lf 14026940559)) (node (lf 105015240155307) (lf 1026907583170199580) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893198023) (lf 963869282075770932) (lf 13893198023) (lf 13893198023)) (node (lf 132507057856689) (lf 12751495230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877015) (lf 783713205641134110) (lf 7010555471708161441828) (lf 14563877015)) (node (lf 103915996995733) (lf 1035944469373550620) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1135020364117164108) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598835820) (lf 6789149493632830849036) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 105014031999119) (lf 1080959577141149742) (lf 1802428) (lf 105014031999119)) (node (lf 516143) (lf 1026907583170576414) (lf 516143) (lf 516143)) (node (lf 57731139018789) (lf 1022399588180606988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 990883187016384526) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 5903633724897170210836) (lf 1138823)) (node (lf 12013838499) (lf 1144013269854748677) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 105015844126878) (lf 8855401012569777553438) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108608413863) (lf 1022413881966198798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143932939) (lf 3514795) (lf 6493974572352735019030) (lf 42333143932939)) (node (lf 11745468587) (lf 1144030862041055237) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 9371981911925203976236) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 1022424878559035428) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 95666571690012) (lf 114359544709146) (lf 14161207443)) (node (lf 3288719377) (lf 927837185984806940) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823360086160) (lf 9371972909123995729972) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056439) (lf 2056412) (lf 2056439) (lf 2056439))) (node (node (lf 837756402512576650) (lf 1080950781048127518) (lf 855787294433984550) (lf 837756402512576650)) (node (lf 11437512784544570687526) (lf 6641602572536254922782) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1777877) (lf 1144052852273938508) (lf 1777877) (lf 1777877)) (node (lf 3227907) (lf 990900779068473356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3440961) (lf 846764700808249364) (lf 1155205)) (node (lf 125905692565667) (lf 1035930177937129530) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 7822203208151649861676) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960214593576) (lf 1022431474555158548) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81604190059559036492267526) (lf 3391851) (lf 990888685111476246) (lf 81604190059559036492267526)) (node (lf 11068532857727317475340) (lf 1080989262411497477) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 927837185985052718) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 16845684774) (lf 7449927727) (lf 7449927727))) (node (node (lf 954846693886673028) (lf 116553869918215) (lf 990893083829141536) (lf 954846693886673028)) (node (lf 8855234388183685070992) (lf 1135006070465789980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 8855364999165921312826) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 81373255860236) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022454287) (lf 927836086473162757) (lf 12617908272) (lf 18144022454287)) (node (lf 11584834533905444192282) (lf 7895990176750040891422) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1695903) (lf 9372026966613175435342) (lf 1695903) (lf 1695903)) (node (lf 3326221) (lf 6493929531958414721038) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3539277) (lf 91269397528596) (lf 1187975)) (node (lf 127005338427555) (lf 125353251864652) (lf 127005338427555) (lf 127005338427555)) (node (lf 125908377182403) (lf 8855274919476792344620) (lf 125908377182403) (lf 125908377182403)) (node (lf 892971) (lf 16845553686) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3539315) (lf 14765178902) (lf 2214731791)) (node (lf 8707709976289488437388) (lf 1144052852273938437) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 9298122879135705120814) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856913457) (lf 124807724630084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214797335) (lf 138546786828293) (lf 990906277968871456) (lf 2214797335)) (node (lf 12550824083) (lf 131948912148508) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573217428) (lf 9371972912422530613306) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577667257) (lf 6493974566855176880140) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805829787) (lf 1144008871808172039) (lf 12617973816) (lf 10805829787)) (node (lf 139100905971885) (lf 837756397210255390) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564335777) (lf 9298239994716249522262) (lf 14564335777) (lf 14564335777)) (node (lf 3473693) (lf 84671925010446) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006739467) (lf 3424599) (lf 990906277163565076) (lf 1006739467)) (node (lf 11342766245) (lf 1080977169192976462) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 9371873825534146887724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 1022413883174158368) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 3473791) (lf 91269800181786) (lf 11879587985)) (node (lf 105015240155279) (lf 1144001175226662940) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 1135006070465986612) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919587504) (lf 15235317828) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416458905) (lf 837756401169678366) (lf 7305739405685070168100) (lf 12416458905)) (node (lf 103915996881045) (lf 1026938369496236060) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650887) (lf 1035944469373550668) (lf 16577650887) (lf 16577650887)) (node (lf 139104127525053) (lf 7010555458514021908492) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7010483411371519295630) (lf 1144009971790233646) (lf 107764890763326) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 1144001175227039774) (lf 8523341871) (lf 8523341871)) (node (lf 107598382910851810972958756) (lf 1022408384273760268) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162407) (lf 990888684574605326) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 5903651739295679725588) (lf 1204363)) (node (lf 1351717) (lf 102259682131973) (lf 1044956073117417542) (lf 1351717)) (node (lf 139650795946142) (lf 8855464062964560855070) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394278) (lf 1022431474152505358) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 7231844335302459260950) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1026938371710943318) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 6862999539014284247086) (lf 15638012101) (lf 15638012101)) (node (lf 16175177901) (lf 15235055652) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 102258473926661) (lf 127553684439066) (lf 1220629)) (node (lf 7583703085) (lf 1035923578652311580) (lf 7583703085) (lf 7583703085)) (node (lf 712787) (lf 9372080995515052818484) (lf 712787) (lf 712787)) (node (lf 2056419) (lf 5534662810227242549260) (lf 2056419) (lf 2056419))) (node (node (lf 102264984453258) (lf 1134993976576671774) (lf 104464745218086) (lf 102264984453258)) (node (lf 1515577) (lf 7822194193255813709854) (lf 1515577) (lf 1515577)) (node (lf 1777817) (lf 9371900865823608832078) (lf 1777817) (lf 1777817)) (node (lf 3514795) (lf 990910674673270796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3547567) (lf 7969714097152671875092) (lf 122887)) (node (lf 6641602578041397330052) (lf 1144016568860000314) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 9371729710346070769708) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 16845537300) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938927759) (lf 3285391) (lf 855787293360242710) (lf 96217938927759)) (node (lf 103915460059277) (lf 1144039658604183652) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1144009971320061998) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 1022431476434206768) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 117653515763719) (lf 936852087324147744) (lf 1237015)) (node (lf 1466419) (lf 954865381221548060) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 8412670162993851039802) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040503) (lf 82472767504396) (lf 1040503) (lf 1040503))) (node (node (lf 34636831121423) (lf 963864887183458348) (lf 990899681972748336) (lf 34636831121423)) (node (lf 103916399583387) (lf 9297942726354516951070) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114521759) (lf 9371909876321398472788) (lf 17114521759) (lf 17114521759)) (node (lf 3293455) (lf 7305586271203111387150) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187973) (lf 3490127) (lf 96766955749396) (lf 1187973)) (node (lf 1035923583082487942) (lf 131948912148485) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670170696942895236) (lf 963864884029259820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811083) (lf 1022413882771505178) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3219847) (lf 6493974574551758274586) (lf 3288473613)) (node (lf 34637904994319) (lf 774706000279355420) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 8855473078959908634670) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 15235514556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 139646903238684) (lf 1044956070567280672) (lf 3825410069)) (node (lf 11363716797751741530148) (lf 963883575726948380) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106488855) (lf 9298239979323086733370) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510550200) (lf 7674566187574735667212) (lf 16510550200) (lf 16510550200))) (node (node (lf 105014166282383) (lf 95666437718062) (lf 120959433932868) (lf 105014166282383)) (node (lf 138551150198956) (lf 8412553054010376405022) (lf 138551150198956) (lf 138551150198956)) (node (lf 811043) (lf 9371981942711529554020) (lf 811043) (lf 811043)) (node (lf 3522847) (lf 846764700405596174) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885804043) (lf 3178841) (lf 14765162516) (lf 2885804043)) (node (lf 11879653541) (lf 1144027563506122757) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 8855392013067104190508) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 1022425977802244128) (lf 2056363) (lf 2056363))) (node (node (lf 1204243) (lf 95666437472263) (lf 990893083426488346) (lf 1204243)) (node (lf 105015105872015) (lf 94563100622876) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 8855364995867386429492) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085497268139327664) (lf 124809335324742) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269787) (lf 927828393717252126) (lf 12617809956) (lf 1269787)) (node (lf 846776247694688404) (lf 1144031961552699420) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 1026938369496236108) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 96766418878476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214846489) (lf 98961147199493) (lf 114361960628286) (lf 2214846489)) (node (lf 8523341883) (lf 8486430102297896402974) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 1022421578413490188) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 120958896685070) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548875) (lf 3440943) (lf 108861181181966) (lf 548875)) (node (lf 10805829777) (lf 963869285229969460) (lf 127556100358206) (lf 10805829777)) (node (lf 8523341871) (lf 8412670147600688250910) (lf 8523341871) (lf 8523341871)) (node (lf 1044961022799544484) (lf 1044959917515800588) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10403045515) (lf 3359067) (lf 7010456384819777716246) (lf 10403045515)) (node (lf 15637881001) (lf 1026937272199315540) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 9298122878036193493036) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 15235022880) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570224147) (lf 86870344319004) (lf 990896381961420826) (lf 5570224147)) (node (lf 8781505959783715651726) (lf 1035922479140667420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226540187664) (lf 9371900851529957670964) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 124809335406672) (lf 974947) (lf 974947))) (node (node (lf 3959660571) (lf 963857190736281630) (lf 990888686185218086) (lf 3959660571)) (node (lf 7986470969) (lf 1080990361923141660) (lf 7986470969) (lf 7986470969)) (node (lf 1549287205854838808) (lf 1035953265466703948) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 210015244697662) (lf 12617613324) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1597603) (lf 3440955) (lf 7674539170375017906196) (lf 1597603)) (node (lf 55528894341157) (lf 954865384644313146) (lf 127557308317776) (lf 55528894341157)) (node (lf 1441185969377509408) (lf 9371981904228622581790) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273498665) (lf 1022405086275698708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 79174300680324) (lf 3424615) (lf 87970996813846) (lf 79174300680324)) (node (lf 1417261) (lf 1135024762163740677) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7600896323561772761134) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1022421580158320678) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 9060319260) (lf 6789149504627947126816) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 98961147199516) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 1035930175722324026) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 78074720927756) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 783720902222528556) (lf 846777896827027504) (lf 18143888187405)) (node (lf 12416622745) (lf 9297933719155262193694) (lf 12416622745) (lf 12416622745)) (node (lf 190221015138330) (lf 9371909873022863589454) (lf 190221015138330) (lf 190221015138330)) (node (lf 3227913) (lf 5682263785514463297550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3162439) (lf 7010501419716539875348) (lf 1237127)) (node (lf 1368103) (lf 116553870311429) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 8486313016404165951532) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638241449) (lf 1022418280549646358) (lf 15638241449) (lf 15638241449))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 990896381692985366) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 1135033558995271782) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 9298086850338686091310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 16845766704) (lf 16040911055) (lf 16040911055))) (node (node (lf 711652314142883974) (lf 126450682527749) (lf 104464342564896) (lf 711652314142883974)) (node (lf 417827) (lf 1135009369000722460) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 8486466146488078221370) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023655) (lf 7305604284502109274124) (lf 2023655) (lf 2023655))) (node (node (lf 10551816850933027127318) (lf 1080958476085460997) (lf 114361021104176) (lf 10551816850933027127318)) (node (lf 9224227824150620029082) (lf 7822230222052832739358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810593) (lf 9372081013107238862932) (lf 1810593) (lf 1810593)) (node (lf 3326229) (lf 6493947546356924235790) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384593) (lf 3342673) (lf 12617678868) (lf 1384593)) (node (lf 7046766631) (lf 139646903238732) (lf 7046766631) (lf 7046766631)) (node (lf 47834057990211) (lf 1144008871808434220) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941731) (lf 124809334964250) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3473789) (lf 7305631313796454940698) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 927828389891653660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 9371783757939645825076) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074417) (lf 1022431477373730878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893333) (lf 774706006386376734) (lf 7674593222366639472676) (lf 10268893333)) (node (lf 101716973740197) (lf 1144027563506122780) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 1026933971449659468) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056379) (lf 7010501415318493364236) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031887) (lf 1026916381478387758) (lf 120960776110168) (lf 105014032031887)) (node (lf 4228341807) (lf 927828389892030494) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 9372081028500401651824) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 990879888481452046) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 14765113358) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 1080962875541815348) (lf 1044956072983199812) (lf 87650737709102135901454371)) (node (lf 140200551866543) (lf 9371900839435329765406) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 1022401787338113038) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3490139) (lf 990876590483390486) (lf 13624369291)) (node (lf 3959808043) (lf 1080980467727859796) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 9298185928430976794668) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 124807187562532) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 94566925828124) (lf 990900780007997466) (lf 14161191059)) (node (lf 3288719405) (lf 810743593928343580) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595473) (lf 9298122882434240004148) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 15235481688) (lf 811059) (lf 811059))) (node (node (lf 3959644179) (lf 1035914784640122910) (lf 7231952430489609371686) (lf 3959644179)) (node (lf 4228177943) (lf 1144046255204073500) (lf 4228177943) (lf 4228177943)) (node (lf 1777879) (lf 1144040757645852748) (lf 1777879) (lf 1777879)) (node (lf 17114718399) (lf 104463000387596) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 172037) (lf 3350935) (lf 6051252713483388846100) (lf 172037)) (node (lf 88255274414894044227608580) (lf 1026922976333217797) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1441185969377509408) (lf 6641611587432091074604) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227497) (lf 124807187431444) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 43432789811215) (lf 3211625) (lf 91269531746326) (lf 43432789811215)) (node (lf 11068262641749675245580) (lf 1144031962157006934) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5167996939) (lf 8855274920576303972398) (lf 5167996939) (lf 5167996939)) (node (lf 7584210991) (lf 1022431475763118118) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136283283) (lf 113258757996572) (lf 7674638256163890004000) (lf 117110136283283)) (node (lf 132503030833297) (lf 1026919677798285340) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 7822347331036307374138) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 7674512144379207122956) (lf 8389566517) (lf 8389566517))) (node (node (lf 1279039888305586188) (lf 837764097616855084) (lf 891816092124102704) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 783713201681711134) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 2089175) (lf 9298194954321929224270) (lf 2089175) (lf 2089175)) (node (lf 3195149) (lf 81373390077966) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3440973) (lf 6494001592850987663380) (lf 598033)) (node (lf 6912598055) (lf 117656670355532) (lf 6912598055) (lf 6912598055)) (node (lf 97926090784102505085681668) (lf 7600896322462261133356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 1022431474689376278) (lf 909421) (lf 909421))) (node (node (lf 7600842271574514024582) (lf 3424627) (lf 114359276273686) (lf 7600842271574514024582)) (node (lf 8707655931444491223180) (lf 1135039055815114757) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 9371900848231422787630) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 15235219512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963857191810515078) (lf 131950321729564) (lf 990900780410650656) (lf 963857191810515078)) (node (lf 12148170915) (lf 117653516156956) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 8486529196882861523002) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 84671790792716) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615255) (lf 1135001673023848492) (lf 14765391920) (lf 88521357615255)) (node (lf 103916399665325) (lf 8855247890182446678046) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836817) (lf 8855473100950141190230) (lf 14832836817) (lf 14832836817)) (node (lf 3326231) (lf 7305604285601620901902) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646761) (lf 3490133) (lf 990899680093700116) (lf 1646761)) (node (lf 3825606697) (lf 963883579015348302) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 8486430109994477797420) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 1022407286104293408) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 3383707) (lf 87971265249306) (lf 10805715085)) (node (lf 97318524510351) (lf 1035914782559158300) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197967) (lf 1026919677798481972) (lf 13893197967) (lf 13893197967)) (node (lf 132507057660081) (lf 15235268670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780629) (lf 810734803271188510) (lf 990888686051000356) (lf 10805780629)) (node (lf 103916265447589) (lf 1080980466318344220) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134471) (lf 1144027563506122828) (lf 14430134471) (lf 14430134471)) (node (lf 25502392436) (lf 990883186882166796) (lf 25502392436) (lf 25502392436))) (node (node (lf 10671546511) (lf 1135002771930857477) (lf 7305793463174249873470) (lf 10671546511)) (node (lf 516127) (lf 1035914782559535134) (lf 516127) (lf 516127)) (node (lf 64328208785445) (lf 1022401787203895308) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227941) (lf 91268994875406) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 7969669061156398088212) (lf 1204359)) (node (lf 11476983971) (lf 1144013270325116980) (lf 114362497499206) (lf 11476983971)) (node (lf 139650796044462) (lf 9298122870339612098590) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 1022418280012775438) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 24740957921293) (lf 3375461) (lf 6789122477532624715798) (lf 24740957921293)) (node (lf 11611234467) (lf 1144030862511161428) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 9298239971626505338924) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 1130512369127571492) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 98959536390149) (lf 990910675612794906) (lf 12013756563)) (node (lf 7583703087) (lf 954858784151683100) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 9298194940028278063156) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 15570108515) (lf 2023651) (lf 2023651))) (node (node (lf 86871821664394) (lf 1134993975837704197) (lf 120958896881702) (lf 86871821664394)) (node (lf 11437512784544570687510) (lf 6862963501421172195358) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 14564368585) (lf 7896161339924160348238) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 108861046964236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3473729) (lf 7010483405318030360596) (lf 1220741)) (node (lf 125906229436579) (lf 1080966172666970117) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 7895990184446622285868) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 1022435872601735188) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370651179753903570950) (lf 3457387) (lf 96767089967126) (lf 81605370651179753903570950)) (node (lf 11068532859376786243596) (lf 1080989263820882020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893197963) (lf 954858784151928878) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 1022418282294476848) (lf 8523735119) (lf 8523735119))) (node (node (lf 7822230218758660702340) (lf 116557292929052) (lf 101165807632416) (lf 7822230218758660702340)) (node (lf 1080961229026328720) (lf 1144013269854748700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308436063486623812) (lf 9298086856935755857978) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 5682272791614206427148) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121435) (lf 927836090164428844) (lf 7231979457584931782704) (lf 34636831121435)) (node (lf 105016045559987) (lf 8412499010814847860766) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089119) (lf 9372081009808703979598) (lf 2089119) (lf 2089119)) (node (lf 3162383) (lf 846759202847375374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3359055) (lf 846773496901402644) (lf 1253511)) (node (lf 783718705347707014) (lf 126450682920965) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125908377215173) (lf 9371783753541599313964) (lf 125908377215173) (lf 125908377215173)) (node (lf 909411) (lf 1022405086678351898) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3252619) (lf 127553416003606) (lf 3288473615)) (node (lf 1433647) (lf 1144052852743716988) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 9371909855430677545006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856716849) (lf 124807858847814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825410071) (lf 138547391594524) (lf 114359947362336) (lf 3825410071)) (node (lf 837768498751226002) (lf 138546787221532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972894631594852500) (lf 8855473085556978401338) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 15638143161) (lf 846764700271378444) (lf 15638143161) (lf 15638143161))) (node (node (lf 88521357582479) (lf 1144008872412823596) (lf 104465953177656) (lf 88521357582479)) (node (lf 103916332548268) (lf 7600896314765679738910) (lf 103916332548268) (lf 103916332548268)) (node (lf 120960776274080) (lf 9372026971011221946454) (lf 120960776274080) (lf 120960776274080)) (node (lf 3490077) (lf 6125039686479826386958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1812045835) (lf 3473751) (lf 114359142055956) (lf 1812045835)) (node (lf 11879653543) (lf 1135020364117164037) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 7896161321232462676012) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 1022418281220735008) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 3506559) (lf 846773497304055834) (lf 14027071633)) (node (lf 131404458762415) (lf 783720896249823260) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 1144013269854945332) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 16845930564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563942553) (lf 86870344695838) (lf 990893084097576996) (lf 14563942553)) (node (lf 846777897163571364) (lf 1035945568885194780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16577650839) (lf 1080980466318344268) (lf 16577650839) (lf 16577650839)) (node (lf 139105000063196) (lf 7231916387398939181068) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1318945) (lf 1144009971924451374) (lf 990900782423916606) (lf 1318945)) (node (lf 8523341855) (lf 7822347315643144585246) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076771388835266596) (lf 792710506875322380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 96766553096206) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 6493947549655459119124) (lf 1335435)) (node (lf 29140078338083) (lf 102263507484730) (lf 14765572166) (lf 29140078338083)) (node (lf 4228325425) (lf 9298185920734395400222) (lf 4228325425) (lf 4228325425)) (node (lf 9076843046387410583718) (lf 124809334865934) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 7305631311597431685142) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 1035945568885194757) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 810743595539005486) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 16845668388) (lf 16980484325) (lf 16980484325))) (node (node (lf 29139004465171) (lf 102263507337244) (lf 6125057710773940551712) (lf 29139004465171)) (node (lf 7583703081) (lf 1080959575597105180) (lf 7583703081) (lf 7583703081)) (node (lf 680003) (lf 927843783054819386) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 5682236762817187397644) (lf 2056403) (lf 2056403))) (node (node (lf 837756402512576650) (lf 1144001175697211422) (lf 107763280150566) (lf 837756402512576650)) (node (lf 466997) (lf 7895981169550786134046) (lf 466997) (lf 466997)) (node (lf 23220338762) (lf 8412679181188222074958) (lf 23220338762) (lf 23220338762)) (node (lf 3547567) (lf 118756651761676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3195205) (lf 990879888884105236) (lf 188423)) (node (lf 8412490009117514285188) (lf 1144016568994218042) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 810742496027377708) (lf 14161633475) (lf 14161633475)) (node (lf 15638257833) (lf 1022401787874983958) (lf 15638257833) (lf 15638257833))) (node (node (lf 113811198713999) (lf 3375473) (lf 120958896750614) (lf 113811198713999)) (node (lf 103915728511141) (lf 1144039658738401380) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 7822347324439237607470) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 124809335144496) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080579607) (lf 117656804573212) (lf 120958896832544) (lf 2080579607)) (node (lf 434227) (lf 963872580610506780) (lf 434227) (lf 434227)) (node (lf 12544308434414017740820) (lf 8486457139288823463994) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 5903651734897633214476) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 1026915279751708677) (lf 107763951239216) (lf 17044242358287)) (node (lf 105015911276715) (lf 9371729702649489375262) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114456223) (lf 8486529211176512684116) (lf 17114456223) (lf 17114456223)) (node (lf 3326223) (lf 7674521152677973508110) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253509) (lf 3178833) (lf 101165002326036) (lf 1253509)) (node (lf 1035923583015338118) (lf 131950321729612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 1026915279751970860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811051) (lf 1022418280818081818) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3375485) (lf 6789122479731647971354) (lf 5435957261)) (node (lf 25841409253391) (lf 783713199668314140) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448523) (lf 9371981913024715604014) (lf 14027448523) (lf 14027448523)) (node (lf 13577312605488510992432) (lf 127558584074344) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 139646432673799) (lf 14765260832) (lf 5972893717)) (node (lf 11363716797751741530132) (lf 1026933971449659420) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 9372026955618059157562) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255501242552) (lf 7969714092754625363980) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10805829775) (lf 927837189676056622) (lf 13154877508) (lf 10805829775)) (node (lf 1135011022429913260) (lf 8486340030305348829214) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 9372026978707803340900) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 7010483402019495477262) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9597722763) (lf 3211609) (lf 127553281785876) (lf 9597722763)) (node (lf 12416524453) (lf 1144027563976278094) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 9371900847131911159852) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 1022431475360464928) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 98964972404743) (lf 855787293628678170) (lf 1543675923)) (node (lf 131404458745999) (lf 927836086473162780) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434513) (lf 9371873829932193398836) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 15235334214) (lf 974965) (lf 974965))) (node (node (lf 32437673631771) (lf 954849988058529797) (lf 104464611000356) (lf 32437673631771)) (node (lf 846777897163456660) (lf 1035953265466703900) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106603593) (lf 1035945568885194828) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548160517701820) (lf 7231952416195958210572) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214846481) (lf 98964972601396) (lf 990910678028714046) (lf 2214846481)) (node (lf 34638576082975) (lf 8855364983772758523934) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307497435301) (lf 1022425976460066828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506477) (lf 12617629710) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p39382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c43b3864127961bd430182bf07b14f3e91b84289bc323d49d7938e9aa705e4038488f8ece354c5c181871cda1d9c0cc81eb1bc1066e39d851d0b42223c44a882b11ee0ec432d878a8333066c00e81989bc33bc43b38d530eca0ff46f053cd858a0f729e5c71d0e2a19043ad836f0c054f2619386c3060d055e0ab81650ac54f1e91f872d25354f161d893c3a77e169a9e0c6950ee14d3e3b286cb269d4efe416883d11214ef63b2874b0d8a1e429c8c74327214bd63b192f4a6ff4dfc3c853bb91b221d29dcc89510b94ede0bc828301f201c29dac18725314ece41e882ca763207c9d7c8c711514bfe33192ff10514bee1fe92faa75b0c3c17253ab87f60eb29d4c46f0c354e9e4768823274b1e149d1c70b07594e8694188dea73f0f9497d539d87d206349cd83af0cc24a5a9cdc3e924794e662348efea62b1a2c98a539791be215e4778856a60f176c98353958e724e4e3588782a723050c1cd538f88d2183a994d29d26514e3631286dea717026c22684caa71323bc4185387893a01c2970d2e100a14e1628e85628f431e843fc53838d564a829c0d2fd0f054dfe38d83c4a6fb1aac3c1537b8d861be29bcc8b70cc54dde3618302a6eb1cec3c347998f3223829b9c4f90dc54bf647688f10f421e6446f888925fa4dc63298770a63312b43499318a6df1cac951536d853e1a02950d29d25424ca29acd35910e94a8644387830f421bfc950536b91de221a994c5a30b42196499453698d6e1e223bfc7670efd4d9e47088e310654d9639e8786a53b23b447887a10f32237c444929ca6c704440a753618a4a149c0144337850a0cc2199c33700ce0cca9afc69326ad4d7635c873d080e1e129adc6c10d014d6646c88f2896b12dc25a8028a6af1dac40593558e724d4e3588784a6a3176c309534f881e1e429a6c27b04ea180a9a5c5e10bca0962459c8871166167c3868662a6931e844598662916b198c17188b511c620129a3c773268b198c46f88ef11654d0e42988950ffd4d062ef9241255a09ec301479d8f3a223a99fc693267b4cec3b5927391be1e8444388ed24e54cee25886b70dfe1c0c3c19339a4fe167a99bc8e311114cd63c1927fa4fe2222999c025032d4cc6047843f023200a2997c3d30d460b32996c31d0dbd4cae98488f2a6531c243c153278bc6179401453258e761e0a991c8e710a3231c42853218d1613e4254809b09914c7e47088e311814c7691a88bea63712b498cc8f10f32222447687a111be1dac381859ea62f1aac3c25315863a1b8a989c5df0d3e180a988c0c5053e1034183530f8bbe1a84967480ba5d223b23cfc79f10154c0e1459302a61b1844985c807261323644535243a486198a983c4690c254c1645488c710ed4c0e1fa830f0f164b9c17153018cc6223497fc8c7116d49ee93d878aa5fb167c381876ea5f70d141d652f9851e0d141da52f78a32158297ac5a90eed4bce2cf92f18992221c477884ca5df1474976c4b10b4d4bae44392e991de237a404c8c710114b9e40488c711e94b9612b86c904b54b8e02482570d924ab2970c8bd0f514b7e21a8472a5bb00e413a821104814b6e024827705e2095a052c035058a029296cc7c111ba1f8296bc10f021a1ca28a9c34d0789139624984e50a2945362e686f8a297452c8a6847f22a5452e240848b22954b5601b817100e1185e2f086170d014b4e108823ea5a309dc13a82cca59f1d9c14c8680a5870a54961511f84c609a488f4575809215d2966c04904f201c2965c10b02654b2620a86cb08314b1e0858171026515d612d802708e915be2ba856f0e514b160ba8208a5871b2418252c18096125c03852bfa2c21b6c8ab52bd858a0cea95dc37d07514ae61b783a8a56f042c1b98132a56b0ee40ca52b381de0822958c03501494abe46e87eca557012495552ad84ea0124108825aa557096c0088070a553012413b825c908f236c42352a7904a238c3ed52a5a53e168c1d788870e0a4a8e3d092a191be1dca94fc82310561e843ce88df111e4a762d085a30e064a6e3298772a5330ecc94bc7110b494a5607880a68f37089c3cd52938ec61a7c3bc52918e7a10243c5528f894201c2946d28d0ee6237c3d0882311960eb432f8712a51b194432a8713075a4a2e46788d9104d1e6e2268731013617642fb889b0f364a263fd884f250f495433084caa50b214c331879d11714a0e4778822a50349743c2527f8f3223c2932c8ed11e21e843cc88df104a1dbc3829264a4fb0f748ed52558d2e495293dd25d076149462ec87330d22494293cc39f085549de1a6837ca4eb177c300477f879219b43bf52738d6e12c43c187090b3d49c6201817f24df0a341d85045844e0494822526d91f210b441dc79f107549ae24d8758a4d306341da52678286071a932c7710caa0eb2931c72f24c31a543b65259a4b21e8446f924d104a1e64478925f8f0e1e2437f864f0ed949361d7870524994976478925b91c6209292cc82311da495e1d7870b0f0d495604d82b4a4a70d041d65251844e17da927c44d23b949361d8924b8caa1db2924c88711121e843cc88df11e21dac3278782a48f1ae41458785248b198c478924391c622d2920c35304b548fe28d859ea47b06341d8523b861e1ae41fa923988521e1491bc831246b23bc4765233813606aa918c43b08f148be032806b0675) (ReplayFast.packedGroup 6 0x141c9ee80508ce3118c27a43d9a52a1c549ec8a350c9619c43d486f90fda223c40693fb0c76188c39086d11d1219ec3ab87b700e205cc55586710df20f64193885e915f0144457822895571cac34685d906f6087455585f29103226c46c88e490bf3b443b28767082e108477847b7865e1d9c1ee8ee28cf73c2c38a93fb1d12038c3ae8f110916058c283886110be235c46d88810f6e16242c3852f0ab619ec23a8025086a3bdc29a8e3d02e204d233dc55b0eca19ec3388f010086157472a816b00e203c40758e0b1c4613d403a85c1036202da94ac71527b228d432586710f521be440693fb0c761b442678f0b1d12038c9ff875d1e22122c0b1929508ee4fcc78080eb008601c496a816b1c7a39549fa93f8a52b3c2c788848b099e1c7c38a855b0b0e220446b88610a124a549f9857b01d650060b58070a52b11cc96f80211dee12fc94a8e0aa7ff4ffc2c8807101d615a49f953ff899e11dc9f980eb27d54ff61788258a7f73c6c6df875ca7f303fc2ae8587028a4fde43e87c991b61f229fac765036217029f5c59d00e13ad69d7888c9b7f05d46df480d8ce219ec022804b09ea4fac3ab880d27e63ad2466c8e3119a1c4a9f9cf0b1e02134c7114eb58e3e011c02587150af629bc788855d1e0120360238e548f531fb44478a350c96188c9ec86f1101a144c3d48eb50e2a1d74395868d0bb21c7c96a85570882324e2f88aab91362364472876a8f531c54406875d0de218ec32585e71d8e3c4475a807125aa05441d3817502d638f47448e55005e038401f93f31556096c96e80271d3e11741348ef7090e14d402887a9117a220c9f647cb8406324c3e553f38eca1d9c20b84231de13ad67888ec70e3e1c5433e8671008e0114024804b1caa388c75a83051e0215ec16d855d13c94fc69f6812927df21fc3e0c8dd0f814fb62438588901b1bc43ab93ef01ee3b449f68ec68f7b203444987bca7df1d5c378864b1da23b1c9f5807102ee4fb62128e88a7d701240238ed11caa0e2475a49f381fe0512447c7150ce2223c37c89f327d317243ae53e582da051a9eac59d2573144c03849f393e61d943b383f107ca358253dc39711e6207646c881c93e728d4447863b0c964f6453d92b913e60e9c1ecc76707b23b8a95cc671111e144c37c4a7b946a19c444786f90c76192c9ec867d14f627cc07982d125720b3a4f9c7650cfa19c403892cd008a2b6c18289f2a60b1ccc954c8d91d53233c3894a7b8cfa1d9c02b83a714f62aac12d821107b60b32748c8d71101361e01e807b040602d43ef8d1791b61eda649c8d70fc52aae3b2867d0ce21d9c182830303e6106253dc7650ece2aaa447ca350c76192c31187ed27b21d9438a87670de2361c3ae9305111e01941d3816b07e229ec1938aab882e3bc253dc3f10bce0cc41228aab1de20bd453d4aab8ece0f646498e911a2d29ee2ec871f0e2a19ec3388767158e3aa453d8aaa958f1ce43588ac70af53aa639c86b109ea2b1e231878b2656183a555c76707b2343c7488c8694f71ce4358878b11ea23c446388e3115220949c78d3718e60a3497d488f8c9618ec38a875d260a1bc431185d90e3e19ec338888f06564f5403892c107c60bd40238ac70af613d4358873914f62aaa447c64b0c761c543ae93050ece4aa44f98ea91ab232c41fa888e9d531d943b3841727c927ce3b28767082e2b1c4f983f51d514f9e9d78828a60b4c143b287671ac233941f38de515b6223a982c76515b61d9c2f3832b064e01c464d83a707b2091468e8e91844e3a426f0c73f0ac24c143074a7b8f16378453d47af91ba1eba9f2c3eb1de13c6e0bb8dbf81ea01c251ac7ed27b21c7438a86710dea1bcc3ad8dbf050603e451a8f1b00e24b34025861d27ca2b1a51aca351e3700e401d8f1b1d3e17b477b4a3581f21c543ad8283061a36fc03892cd0ce21c7438a861d00961cac346875b073a1d943b393e5146a2b341f5842926ce1db29f2cf1b1d6a18347804ea9849e3aa29ecc7150ce2192437993cb893e1d623f6c7ed1dc536fe38a875902f21d6a3f6c7150fda1d746c3c5c31e29223e12787650ece105c4474d3d80a208ac457d2af0f49223e12e8ea88fdb1fb431d864927961d9c4478d3d1d8e1bc44578d8707b20c9c15f8e9f04c24aa475a4d87874e0dbc74f82611d6a4b3419592a89a7b098c1348eb51d3e0dbc96e488f8fda1d5c31d86492796223c3388d870df234f474485d31e2934f67888d3d0a5e1d9c9e68e3d0a6a3bdc230c03b08c134f676380e11e22058c3b28767279a4f6469e8dc11b7e108c9329354a7b338f4017871f0aae00ec788845b086a3c04021848127ad4f361b883da9b0f1d9c9e693cb0fda1bc445787571e223c2c186863b0c920e7470593d91b0d4f769ee87a6a7c7122c0b1858927c314249efc88127bb235c43053d981be00b4245846108b614bc21a8f0100863c542a88e3d02be4f5e02887a9117a220c2c44d879c163c2c3b287671dee12fc6c38d251b160fac9e79354915f3c2c01d80351dee382c25f8a548fdb1c5433886d10dea1bcc3ac828301f2127c0bc8f1b27ae0a9c16282bf1c163a7c016826d27b218d445788dd0fda08bc9edc35907514f6624184891e023bdc025803b00e14f5e3b383dca7ab19f433892cd00e24f4e022830a8fdf235c3f753d1957a2afc03853cb8e3a)) (q (ReplayFast.packedGroup 6 0x273c95587412806430c509837b0eae155c5498531147643644ab88b70bdd14c639886910bb24fcc1a28823104e23bc46c8897119e17c438985330a6238da86cc7170e46017c0078053208e4d3c2068ad712ae26640a381fb1c822b1c0a18aa8a187089c9fc5063844e45aa2f7c037006a38c46fe81a71cf50dfe01d87b7157620948c886c30bde184c31d805f00ba00e4030806307b2418c8618a1306fe4aac45b8a3b07ca0f748bc50c3939e188c9fc5063904a46444e786c30bde184c31d8ac500761edc55d805f00ba00dc01c806100c60f641138a1325560dfc45b8a3b07ca4fcc416883d11f2418c1bd871b26a5418e4e78a3b27e6208c477883107ca07dc01a839d084e0aac1ee8f82916f017401b8039053e0d34185837b079a0744962437f904a46442f780370072411c1bf88252322273c2f7904714764fcc41388d9119e208c4778897068a184c31d8ac50e8200ec3db8abb0d221b0c31185d9006e0f643ab875320c622dc54986f90ba61562823c05f00ba1034104435786ae1ca27b3c24f073e46327a8d3b127b917be01d87b7157620948c889cf0d86184c311803907b217bc9fc8a131ea23d9c51d83e522fd3d9e01b803500720d341bd875312ae500c8239121034e3d9a7a8c03b0f6e2aec3098623104a46444e785ef27f2284c02e806100be18ec03192ab0d221b0c2ec803700720f647a886f9218628ec9f9882311de225c2f98731152643641bfc3dd06fd43663ab91f09ea300ec3db8abb0c26188c4129191139e17bc9fc8a130d221b0c31d8ac50bb20f6497f89991ea222da817c74508313d4601b803500720d341be83b912ae07ec7a8902f034a43629fcc6910bb21ccc19f839f0be64fa61ae889d913a231c409530d913a0cfc1cf88c710260d722f7c8252322273c36186130c762b1401d87b71576017c02e80370072018403183d9044e284c95585ef0df24c341bd871b27d14d4e3c8935515ad4c364e787410c461d5c3a99403261a0c0c3c8829f15ae28ec35893fea61b1d044e7822714261a4401b90c314760d149f98823104e23bc46c8897119e418c8f88a92a0c7176439885f10e26145c29985310e520d9483151f1806e00e401d85570e4e47be1ee837ca18701740068053053e1034182868109c203222f7c6130c762b1401d87b7157620948c889cf044e284c3a086910d86176401b803907b217bc1bd871b069a500c51d93f3105a20f447c88b70f224d4c56b48b7a322273c51d93f31052231c45b828d0d860bb497f86810832129c33186b314f316cc53c45ef80ba018402f806325561a4456286230bb200dc0078053002600ec1ce87570ea6500c9fc87310bde2a4c2ab8523155211d40a590c325fe26640a1930d2139430e8f891ef0aba430aa01c3e307e21e4456b53f9844e284c34885d927f2451c186805f001e014c17692ff0d0226640a384a7280628ec146939b1556109aa01c741006a0d349a7872915ae145c3588427106e20d446388d9115222dc46786110cc61c4c154838d1e714fe63a086910bb24c344cc92ff0f222b5c35893f914764ffe94093f2a7f30d3414f83cd27eb07a418552ff85da1034209868114762b5c253828d27e61ac497f53f3851a4e7a8c8c03500720c9c14a82cea2d71ccc2ec8691061e0a2c2f982b1114f226c46c87fa904b184c31d8ac513e21ad4311803b0f6e2aec2ec83d922d61d041278611114a229c45488e311b2231c4128807103e4f7450993f32322273c43ac30f10e94fce4f8805d006a00e4030830d06620b8c144828f05a60f3c51d53dd867e0e7c1ca53d98cea1be29a3c80910514c360fd8956a5174a2c38952958d6a1d04127930d05cd45ae1fa916b0e8a2b5a8cfc8ef1005464601a8039059e0a2414c939f1475184e30980391d3a184c01d87b715763bd42f68f18a31f0bbc17a83cca2d70f8c1fa8ad71e031afc3c84ef1806a00e437a8675059d3b4601c803b22c646442f6918e9c7b1af430e46138c262b5c3a286bf0eb217243794aaba50620c2309c61314f228d6360850d0de522ce2ec8039007645ac30885ed233d21d614582e290bb1d24406c58f0eb1184e35b803b0f6e2aec2ec885d0d7a1b0c56289f10e720fd43c588f511e6231c46c88a910ea184c3ac858f101a2aaa309ca35049e184a42ec6b70de613dc53184a91166135442c885d11b2225443a88f715561d6439b8e0b87e21e2a555c57d0b1e16545548a930e764bda459c463146a1d6430d858f116528d63a3874911672b14406c46915511ede2ef87b68fdb229c46c88588f6f190430043d98cfa1fb451a83d9007200d440688b3006a00ec3db8a62901b0f6401b8035007628d431d86230fda1d9438f87670d1a1cac55587e7101a1edc52c8a1f07d64d5a406c72b0d1a1764533880d152d2aae3f683d9006a00e451a867d11671bc41678037007618ec2ec87650e3e1d9c459868f15562b5c51d8ac5139e12b414686b10cc622dc463888d0fce48fc5494aab8d1e00dc01d86230bb21d9438f87670e56223c3f38aaa9927231c44e48b394ce296450f8a6313661ac4146868d0e56143452184b1254622ca555ca251376292454b8a89051a1ac42569346911f1cac346885f8bb220362268c928fcf16542ab47b79e163bdc25f8e0a8f531ac430747a791ae1e9c028471590ce080c41787e68cf7) (q (ReplayFast.packedGroup 6 0x26ac443c68d0e56233c9f944d79ece200c8c8837f00761edc01b803907b2413c26b8887069a0dec1ce88ed115200d401c89c107e245fc7c782ab08524d9c9e048a9a3220fc4395868d0eda23844718833006a00e401d917f1f1e4d5c2149121055622a2476c039069a00dc1bd839d233200ec3db83e3081a411c1dc88ed13123fac4a148ed8d1a1cac3b6935711c2238c419842b08520c348f8898f03f62522443c3d906fe200c7b3904f09ae00ec3db8a090d1a1cac44387471fb6282a443c37f07b2200c7b3904f09ae00ec3db8a090e561a343b688df11de23b402f806107520fc43ad93550c76282a26bc29f0d8600ec3db805f00ba00dc01c806100c6285c55e834d06f61a3439590d9110e1c5c3a387490ea61a049558acb155a1bcc253830b09ee02b42708a7f0ee61acc23488e710b6135a443c29f069a0f34007800d032e0a7c1a683cd02fa1cac346805f00ba0184031877311be23bc44390df0bc24aac9fa50df8d021ca425385170b4943668cc895d081a411c1dc8feb133d413e3a2934e9f03204c3fec8c70ff93d9e401805f06b201841d4919107c23d9a7b5c6c30c76187417891f09ecf00dc01c917d20ce0d6c8ea4ed18b2a1562454c63b1389200e01d87b707b23d9c40187170bc222a4780912521b23bba454d3a7082d2096258923e90073d9c38b85e106fe00ec3db8037006a0f6441288a910063c042088f6b1da227644b591990772244c0fd8e271be23db60d28e569da31784454880308223b427b5c05f00ba0822768c05300c24d2c2f0805d1da23acc1278a0b131e0f3c19889c512920c3c0fd8e749da317847529199049e282a401cf6b03ee200a412cf670bc20dfc01d87b707b23e0438b805f06b201841d4875b0c461d742f0803b0f6e172c7b690df0e2e017c1ac806107521d7401d87b70bc23b4478084110b96413c1dc80532696003402e8053018e017c1ac806107522092827c037007238bc747835b1d913d9e1bf803b0f6e0f647b3904f25461e04029801100c2436412b841720a246748b286b90e7a093c3c28ab126a723b4346936ea547413c01d87b700a60044030825720a222a61f8805300c2004412b88a922cb279c4f488b38d1a1cac9ab48a9806e00e44548a0b069a466439e837b079e0e7491d89c491531ae401b80390e724d5447688f511de231c41888a911660d341bd839d22ca07dc21548b39412093c4595199806e00e493b5165a6aa23d446388a90e721ae401b8035049e41547b888b32252069c4a1504fa09e014c030801104ae414401d87b727e2449602980610022095c01c803b13ea2af45658417147a0fb42ec86b50e82093c8cc9165051e17b49cf93e70c21413e02980610022095c828805d001a004c82781f710061afc8a685b3066212e49674803806e00e44fa8a1715960fb41a686b5049e0df41bd83cf073a274c145830f05c6109c9c48802a09f014c030801104ae41447b587451e0200dc01c8411209e27644b5834d06fa0ee47f58912a09f014c20886bf00c2004412b905100761edc02e80370072413c1a6837d079e0cc437a86232546093c8928943131207ec89452a3931e27144a4830f03f644ca892c72b0d1a176435a8741049e184495188a2a09f282c1279129082225bc0fd8918a067437481981a51ea93dae02980610022095c02e8037006a00e44fa8a1715960d34127837d079e0cc44e9895d061e3dac82781a722493d9e1bf803b0f6e014c008806104ae41447b38f819f0207dc397935307ea1ae439e839f0f0a48de91b842a9f03017c1ac80610752014c030801104ae1cbc7c0935393ce27a43468fdb87e24d5a7c0c037006a0e7c89b905f1f02464c0d393529ecf014c030801104ae414401d87b700ba003400983d91ece3b443a286bf1e0207848a685b3066212e496784149da3017c1ac80610752014c008825713ea2af4456cacb07da0cfc1cf85d90d6a1d041278ed1072a188c4108611107a22b27b3c05300c2004412b905100be0d641d483d91fb64fc420b89f515960fb47b353f18e8a3c049d3c5b708294d4e1278948a31b0a3c9cf5127849e4f72878c28f24a53f6e02980610022095c828805f06b20ea401d87b700ba003c00683d91eda0cc47ed87450d7e3c0437a84110c46031c0cb882521bf279c86189a49fb7463455e4f6d80a60184008825700be017401a800f001a00e414c82d31eda1d1478084110772051c0638825122625ac1cf8fda904b003c02f8053028e0e7c4128949131e3f6e0fd90971fb606fc86f4feb83f600dc01a92fe904b00dc1cf824f224e4d4c87888251fd53db602980610022095c4fa895d15960e7c1278f6ca0a318ec3a38e3c9edb00dc01a9051224e069c7b65353a1e241440d0912685770aec34052ffa0823d8c0d290eea5d316bc2d98a9d14e2063497751f58d82143437c51f18c761af437a518d80ba0184198803913ea274c187822722e145e628e85a0a2d71db497493a6a243481c2f691f490b7231c42d50d987ea0fac4ed4f439e863d5c0d290e09e8706840d38f42a073247c48383ad031a4a7a7adc037006a00ec81c8f5b034a4392467d2a3104522de475883b085120960da89068c2714d49f845ef848e0c0a1bfc37f0e2e19bc39187250c2618ec562862300761edc55d85d900be017401b803900c2018c1ec88252322) (ReplayFast.packedGroup 6 0x4f52471c4ad276918062ef860091bb176c94a48db81c64f8a46cc73f271d235e3b2937e91ab1ae498148d38bb64fd2468c767231d232e01f89f28f53176c3d448c780924ff2462c2831b7d16463a48590917b01249a048bb87f24be2451c171256d226607892bc8be317642f84127805e049a307c5db0c1d08ae018822a845b00c41164229806208a2228c03308a1113e019844e88a700cc22940a1805a028204ec02d0139027e016809e814700b40514145807e0512095c02f025502d601e80b4816f00f405b40b9807a02e2128c04104a104b6017812c845f00c41174129805e04a2236c04308d911ae021846a8c23176c308489591c622623d6c8ef0f59083e477820e90e323bc451486391de21c240cc8ef1031210e45e88428fe322f43f847b3917a1eca3ddc8bd0f75212645e8862908322f4424479591ae1e5241ec8d710811f0e46b87c2904320f44104817907a205a400c83d10011f7641e87dc8fb320f43ec4879912a21e2437c89510dd214e44a88528faf22543eb48b1918e4de244dc8c71189204646c881090d72364435484591b2226a417c82f10892216417888490cf20bc433484b905e212a449c89311611fde44987f68fe7224c3f9483f91ba20fa3c9c8db0f251fd646d87f48e27235438948b991a61c4a3f4c8d10e251eb646587128cc722ec33147ab9172198a107c7e9041d01463d680508f4b1eac02847a38f4a01423cbc7a300a1002e3cb800a8f2b1e54005540d889a1a3c39884cb01260b4c10e85f6a4f7100435c8187051e49eaa05c403031a0ebc38883b10cc21c2c32d878b111323c447188890b4d17ce2ec85f28beb17642fa45f78bb217da3cdc6970f354f9e02593e6a71301149c448a98d3a22a29f2c04727c9135e3b284d69e031d947804e3d8bc238f21ecc76307b14f2614a93c8a5c709d497152e580924b92052c0f101494d362ef934ca5bf012c96f532f85324cba988c6cd26214d8e0239362a8131adc99251538ece454a969c27525a54b1e01b92c6a59700dc96542578092095a12cc04904b1096e024825a84bf012412f4475809611d223cc04b08f111ce025847288e3012c2384477809611da918c04b24611e463b2879084bb012412e423f807208fa920c04924810f363b383cc8ef71d8c3bd40a9806a02a2053c035014d086e2f2821a827300dc09c4135806e04d2099c0370265032e02280ca819f011406746218bc218820a4c0470291052e023814a829f011c0a7414d808e0532066c0450199031e02280c68193011406440ab806a02aa09bc037026d051e0238146827700dc09d46038bbe180a303c5df0c0d187e2f0861e8c3b178430e461b8bc2186a11ec0390479091601c8244848300e412042438072090a22dc03b08b5116601d845888bf00ec22f445d807611721e2c76707890f1e3b383c687931d9c1e443cb8ece0f2a302c5df0c0918262ef86088efb1d8c3be47798ec61de23bbc7630eed4fc602293f08f6f1a643db51918d3a46429a5c0492695501e0c6929f24791dae395876a8f271e4c005540599a6050c5dd5403818e02249ffc08b0d01325e1c490b69877325c18b831d1875325e670830f192d4fe623a85e3087a1ca279ccf39202a0694840452b8cf20a9415187290a5314a42958028a3ab19e48ea461382be00cc30951d58cee02449935175a282475421291b4887f10fc25c801d0a59458e1cf90c3044e45d43069162a7eb1ac430853f181da13849c453eb852a03b40798305255a0b3a9f3c43b08e54ea638b8758a713022c064536f808a012418252e98bbe180c3ad827f1ed54aae3208758a5471a4411382b0a3df1d2436085e10c764ea28b2c5e50cf209041674ddb8bb2176c6ed45998b321d72454c32f1151449639c873b1ba1448680182db233918069358600a21743ec0d18f7ca1bf1d242c6875ca1b3148c2ab509d8fce16aa828d0390bad411e7c69069034e451281cc59b27d53fae0d081a71e993f860b6816b0eb916462c8857a9fb71c6c7b5c7590eb605e41d44f678a8e1ca2754c1d50bad263e7e28f21034a3ea24c2cfe1213a06fc8724949a1da42940df8fe691db005400b819691c341bc88581a51f21165e2cb875891531b0428786f88a171b04324850b0de5221e2ed86b50e82093c3084823806e00ec76847a18f42208a416c5d9112e203c2f9835d0c46200e1ce875a8c2f1cac346876c89bb178482844d78e8a3c021bfc80323221b0c01d87b707b2135c443837f1462270414683eb0e7a4bec416883d11f24d543c28ab10d6e178431d87470c3a47c453886f30c360bac26e861686ff0dfc44388032322135c346872b11c20fc4346872b0eda237c4778823007200ec9ab917f115218ec89048e1a3221db446f88ef10460f8c9ab88a90bc21d1c7b548a9938a4fcc519488786fe200c8c884d700761edc1ec88870e8a3c0420988a9146227044c493f3105a20f444892e891530dfc39585d91006464426b83d900761edc7b388a9110e1d14780841307c62384476828900be017401b8035001e003401c819f07ba08241be833d20723d0c0fd903491db0dfc401919109ae0f6401d87b71ece22a444386c311da1c94340800d002616cc25c48ed806e00e48f748e192e625941a293f30b5e209c4c288d90e861474754488780761edc51e8abd110e274a454ca0913f6)))) (q (q (ReplayFast.packedGroup 6 0x622abcc111029155de1cf833f072d55d61f9828b29f9550e1f7818d2a85497e47b88e924bd53a61f494e8aae708741b155718d461de2a49c57d292519c639d92910812050c35381cd0ace02b4338556f80ca04d26a8cd41168a34a46a8851b095a1cc4347844d0a7e132c0498f42aad72534ab585ad29e151865b79461166555b6445886b111a324c6e28ddf1b262e3c28d87310d1e113429f85f7023a049410e92771a3555ae2d0859f030212b45aa55699b264fac5c7553b9b8a146ca9d55358d8e1d3c237861aaa4f089c39985f2aa4710249b25503aa4616b4a9a851d1a920634a815523aa1a549a4a6c94d2a46060428d8b6eaacf1cb43b755658c4617caab1c29505a1558614a8306aabf0a54340555d844e0d72a8ac6932a29556e28d85a0aab31d14aabc5950eb1552eaa585a2aaab11342fb555383f6554aa02c23b06f94e16a8185a30b7254026e7c34d0a56454a4a8c4b10d76136a4a6c5a10b46146c2588d9a868f0eec39441898b5e16cc1f794050312062c0c0894d12a22d545bc8b6302861d0c28e9417111a222c42d881d2776159c9c28dcf08c61204233874b0d8a18849a78247163e0e6c1cc94ed068e0e840ab84fb25795016a8188910fba413c0e3d555163e50140fd81c6aaab55540a181c7039a02cc0fd8b62aaab2de46d194e583f65392aa8d551228d554e8a390ef07724502aa8c3b921dd553e25894a924fe168aaa6c409028645e4aa5d4e3038d552625a86808f3f1e7c33155478ee655164058786aa870d14a7455418a560f2aa9fc8df095a53e2a9ec65d0b3d54ee2d0953983022e3aa9bc07f005154d6a8685a091bb02cc46e552baa5645e2a99cd7728c233ca66ec6b919b954c60c3819aaa5f1cbc3b9552d9b6652a425888f1266e168ca95c181171954a667e94611b35549ea8085a2aa430cfc39795109b9f373c5bc8b632a422e1aa92c6932839548e2cf85a1096206045b15521828611a42b34dcf8e821d0c6e7551f8e5e4924994551d82ce051aa30c51b0e7a0cfc39a951728c2167aa8dc23b0c05546612782e2a8c3196432e94612521545e39e888b0f3a4aa447b86572521545634a8c62aa271d04127888727634ec41ca55118bb61d04954550f87f6357aa86c18d03022d12a85c1812a134a743c3545580c651529a0c6bb2681541e15283c8aa0b188c30e55038b461684256851d1b01540625884ad1ad5539620294e4a9ff1cbc3b754fd81661aec17254fb8f5a237aa7cd36b0b4553de3d387b8a9eb4efc2d154f38cfe0b42a78c51d0a3636eaa77c1430e864e12a76c4b101661aec26c54eb868a0ebaa74d29f075d539e0b6814ca9cb12c405985a30392538e3ee8890a9c3205c38954df84f2097246bc6cb053e235aa6ec06908b5536e33085a6a9b30c3c21454d78a461552a6ac17f075d534e1a68378a9a30ee40cc54cf82d2051aa66c7c10f45532e11d94c98d421822a63c341076553163668680a987146429b54c187721062a5fc299078952f61a68728a9770a7c20e54b98f3a23dc3c354b78112033aa5ac29922a552ce15194b1854a4d82a4cc51b293152be0ba8070a91f1d1ca4754ad91d252ae3eb81aaa9530fdc9b454a788721162a52d2490b3e194c32c94a38ee6202c3c154a18f3a23dca4e549f8e6a4aa2a4cc72d278e49242cf88f1293152761fb8786a6b34d642b1549ba46a167ca4cc6590f05525e4468c930be152560fd9232a927188c3ac54918c46118c30d548f8c72187aa43c1250351187e30d861f0cca1b249a6948704ad5236405876ca9171b2430d548990de23a2a43c2110c05521621a8470a90706cc2b154818eda4e841d7547f90a221b2a3ec74b0c7a1d64362874b092a128c30d54298e5650a2a3dc59b0c7a1d62a3cc5230aa551de0d990c881770a8405d8306a8eb4efca05547388b6154aa38d15722a2134c7f4546f84f6095aa36d2d706d204caa35c79d11ee4e52a34c44f105e0142a33c69f0eed519624a84970eb1518e8b284f48c8b456c8a8855d214d18063228600a8c3233447854558e92166c037806d00d2148c2cb92c1093a15eca2a87e6a8bf0a7c185545d8d3e49d2a2dc44d27f9516604380c6a8af1d6c251875ca8ab04240a3545387a21052a28c16b028d513e143864ca89b48bca25c2830751512699b8824915712c428e88a511564cdc9dc88790b4e136c0df8566a88f16a42aa429d860e0c2414e825aa88b15849dd888aa88705c40995441853e0f12a1fd41d0b4550f62019281281550ee04380cea8734b5c09953b58d1e4ed29fed3fd256d50de4789337256d50d62269210a78f4cdc3cc93c6a8671f243cb5431810e0322a17c5950ec150b6311942b8afa1d82a14c68d2839509e437889ea84b1a4c3b95423a5d61dbaa10c69f25e9507e3499417283b4bac3b9541b81da0332a09c4b1282648faa0cc85b1119505e28e9415895a167aa09c88d10b61362a08cfe903763f0aa07c27d0489501e142864ca80712c42cf53fd8a6e4fd6435888aa7d7060425685a2a7c7188c2f853d58b1e1d729dac44d0be14e3e14783b4a6ff21649dd8560a6f303ac0665341851622c28d1d1a30c1a486a981c43508e94be62e18776a57b1e4c3cb52b7895a48fa416c73310594a560f58196a31f0a34a035165808a500a6f0c32527d536fe2ef916493e7176c6f048ef8a22) (q (ReplayFast.packedGroup 6 0x585e37f961716361cac398873316422c5c58787630b2a16a497a877b0cce1a8c34d83d115ee2c7c58893f307ca4ecc47c961f2c4615541b687290e8a4c5c59156238e3214943ac9621893a116ab0fc5530ab21c641b8875cac2f2c4cb0b8b210d3e587c58f92f525261ddc58b8735161e1904301836f0b861d82b0fd61716421a7c34492f525262c5c39a8b0f095a0f441ea8b1115ee0a34b10961f16455886b1086ad0b662c52b10c7010e061eac3ce859eac3f1aac1f595bcac3b18e43af561b88d2502447a885b09a9586634c86410c060dcc3b05617895a1a4c381859f2c2b1e744748770ac2706340a190908ac71c1437f8703103a4eec1cb85632c230e742be875c95572aac214560f90a62322b06c31d0851582e14683acac13188c18686deac0f0c748dd54b18e4e57a4a5883caac0b050c85355f98c461e1418e95f911e9580e0fd83f724da1e12b00c34d24ee0ddc0b88134abff1a1c3b84895912a2302afed2350f0957ee31285f0abf3226c36f55f7a63a1e0aafac60d2459546e350951a9b9f1d9c6e755f1abe24f92af9c64b06fe01c2af8c113022a571a3aac16b0eaa57be0a595ed822a044c394484b80fe039c05347bf8012001426980b708d6212c3df55eb8d920c0a38ac0e30e2a1412af4c35305460f2aaf3c16f02695796011801f0339574e37586e50d0120be08081a1025104de1b981368feb1274ae9462990961f3a115c0410062082c31482510fea1fac3cb862d04551ed6227882f0f694f2e25093ca8ce301ac33855e386720a0c1428760abc3125c23b4d3d8e321552314c0310c52189469e55dfa5ae04d2aeec06f067149e693c93672bb71a1ca9755d98d461df2aebc5430e51045e08b808107760672aead3af0fd1574e2fc845aaba3045c39455cf81fe04a2ae6c27504ad572e09395c9800a0272ae3c7510e5157160858134ab87020405355c1811a065a2a6c54d026956fe03f80e701914e9691a9283274920ce419883124b648d49d255bdab7256ee458882911ea4e92adcc7070e1e56de3c295b5a4ba0eb2ad9c0f3014d56c613e8240ab5f09fc11f55ad867e0e7c1ae538780764e1a9b0d3610aad56ae3278784ab5322042f855a780f602da824c02f006600c482455a585fa1072432c89310c9568e3d288930c69568639c935526561ea2acfc11b0051567614782e4a6071244981559b841608a2accc2c1047d565e1a694bb879652ec1e3559582e604eaac9c299079156466e28d931a36377c3cd8c989017202c3b84343813606ba10fc343043e0d82ac7c35507955636405876eab17237c91a9522ab1303bc055558782d20532ac0c0e9019955b60408196aad7021c0cb555581ce02aa7efc1bf1fbd554e408835eaa970f441a687790cda0f2aa9dc8112a671cd4a95c39f067e54a6092835eaa1b0fbca955461867e5442a1ec26d25c14e16207829f269e1c6c1e64d518e5a49826a0c68f2aa91ece3d987c483970d041d741c7839616a40d881c7033254340e58d41111a222c448885110d61f649d985c7270a51841fb8d51287a07eca43c41921c535460d881992526502c6a854619abe2e3c1f4926f03f6326487083d5290d4e166a085c711224ecc445886b111a21440e381cb0b5e16cc9c283ef2a1a50f40fd95012a1a552ca7581431a9150f65a29461075e0f541a08b32a70b06c40cc950d252635441f494ea9a83071ca8693852a76168c2d086590e12146ca1e8d40a8c32d149378b088ce3019419c41c7839616a4ab581cb0b8a16a40e381b1111a222c448879d10a21f643ee956d2a52170433883d107a651840c09552a8c35184a9981fb035206ac04d8c49024a31f2338d4f127764a4c3bc86710cda05f40c083cb16de2de45c0833d0e76176439892a88ce34a4ca7888f70ef219ac34186a32b0207ec3388b78ab0b12b42655581aa9a4a445bc8dbb1b0232146e58659271554a63ce88f70396071c2d4956d111a16b4ac083d12a520604a30554f8c722e02a94d54f2a51560e092853eab034a4ca8088510ef21a0c35194a916c6366c6b58dab271631c2ab6c8910fb22e3c0c081fb2ada0f44a43556da52655b22c2d2e10b0955fe9b587d0aaa751845c75487971e3714a438d1a838f072c2e185a90b5e16cc0e3552d8e52540e08c894d8a5a00840cb41c7929a22443ee888b103a06c41f7950307a2413c0e3818116f22ccca95c1430e8655daa81c94d11221f74445881d0362235c0e3817d03022de40a187432a05235e20788d68b0b220c2c255038e8a1d743bc839d0cda0e5c19e83caa94314ac1e2524b8d460f4c3bc41cba496072ca818d5d273722449d983e9031a53aa0e5d24b0396379c9258de32a5637542d6952c9bc71cf4a5041cba49616bc2d98dd51b661474258859f111a222c4488809103a4eec3ee83ef02861d0c2b3846308d2378c3a586c50c424d3c1238ce1073202cc35d81cb084a0b9a925d5532a0622443ce93b311d255fc9cd8d5f24961c14a74c18d29d14e6e1fb925ea497492c9cd557faaa6540c44593bb103a170c2d785b307de550c6a48d350a3a050c3a1856708c611a46ab874b0d8a18841238399073a1d72aa9c1890b8e554c0c08b8f2ad32d541fb9319267e4dd45b185ad16f1554eaa9879d265255a2aa9c8e92aa60fdcabecd932af71a4c3b85553a4be554c5c741898362) (ReplayFast.packedGroup 6 0x184ab51c1a12d3b04043095049a0924bc62ef85e308be056cb4e95c31dea14d49f6887f0f8220bc73550498bbe178c22f96a32d065a4c2ef85e308be4124b5d8b6b126a2cac5a682250d1e3bd4256815b090e4fb430988830202040c97085a501b6038c978569d8cde01a4b4e969f2d355b1635185c70eed388602e8e209dcb38c429a8ee4ad8705bc09d56c1875e06a43eb882aa7ef05149fb8582ad7f042c09c56bd8e2e1d6ab5dc1a71c1159c60b39670ad731a8c3bb87172d6f170c3ae56838bbe1794b4156b5a506203ab59c01d014d396672f8e5906b63892b58c4e708e55abe0aa8144ad5b032c20b81f4ad57029c00e8132ad531c5c39185e10bc615ec2718472ad4f536c1d956a58bbe17941408240ad4714d477a56a19dea14d4787569f865e1be2b4ec05d00ce03cc07c8dbead37177c2f0944f280e59fa449c8930f495a661ce84289ea31d041f68887049e3d42b4bc919123601c248ac913122a01c2b4ac49908b559e601b9678ad2705c409d569191e25a3e92d83aead1b177c2f0805b00b21932b45ce05034e38e2b44cecd084a3b02b43c6490de55a1638b93caa8cb1c5ca32568384fe0902b40c7330bda0d72b3fce871d9e1094762567d864e1bd2b3dc287075159e60858081264d59de2ef85e11c4701b4035864c9c43019c07a80ef1b7d1d5644893b3075d18560c381ca8adb00fc2b68fc28ae7199433683068adb388c71080430082401c7f785730c2a18643ac875b0ada1d522bac6a124e915ce0208fef0086401c7118e212cee096c01182190ae615d40a556778086401c037806b2cee40342b68475004a052ab3bc0411fde09e413d942aace3042409948438f8e22142c145798b06114c42188828ae715cc2bc87288aeb01b40358574acdf09e412d56678212059c0a5565b8c2a18643ac563f842208f2b1ac0f125613286397872b194158c61a982a3078951be310946f0c354d4e304828124e9373e0749458963b1bbc3748680963714742d34b0f889a58aa2b4c73d0f0914aeb338b230ece58fc58f965b163215a41a68b0f163a1ce4358891512261d2429583f10f1623c43cc8b1b2cda373a58dc56907a258d45904b0f8e9259ba57bc023048115a658796671646596c58c963f163e585cb388b1b26a62bdc113856916421a6c9cb8b1d272a528e9c988f2a72f13748f8967304ee58c22b4c691044e1d24b0b926311ce239446f8c93102248d42f993950c462c7435e91ef0c362c542b486b70ec2528c1ce870b06b94d4eb2d8b190e92599c591963f163e585c34e924b16421a349a98b1d0bc21af48f7863b2ce6186c9678b1509ee118c25386b709aa4e5c3b65353a4962c84b338b2326a64e52b3ac7990c2d59ce35e863b0de559c63a492e98d3219049745565843a5592b37c5e10d7a18ec2b7861aacdb0f2c0f5841cacd717843a79660acd3188c8615667acb616bc58c56658d36598e1e88778acc3148c394565f8822135ab2ec5a70f3a23dca0446fd844e525a37dc6fd0cca1beab2dc38b16272c84b0b8b1291b3176c46c565982d20522b2bd2eb0b4959563b992eb2805594e44d9180aca3498498f9180ac9f0cfc3a187acac7f0e2c59096172c7e2c64589d41f162558feb1f85af164508ae136822aac9b05ac0a6564b91ce592644d86dcac8f01940a35645a78e23c2b21c72925ae0d34a2156418c461b72b1fc38b16421a1c35596170e7a528ab1ec081079158ee0c6911aac7318943549180ac6f09f41985635ac2e0f3c9308af6ac670e2c590563181f20cc29f1c7850cb60eb29c9c8112b594cb618e82b0a3031a2c9964b17898613dc3794817a6921fe21c5d6171626205c58b851b095a46043bc93930882113458d87b724ea18242cf8b1f0c4618e410e888d11161e743448b1d0ffa4ebc44d881111ee176c35488b107164f8c588828d15ee0f54587834111720d7439f839d27aa2c629f1c68924962bdc18e82b7097e1b821c5c5db2c2e1cdc3a292a90c222c8c1c5878aa72746043bc8b13095a205c58b851b2c2e4e4c32886970d121a3c57b8b1f16360f549258b0f1622167c9fe83410f3a15f445c873725554e4e40b8b17162658c458f84ad0a36585c2cf93fd111a1e742be8c9311ee4f8c39b87450e8e2c8c9c98b1ca7c7585c955875927c62c6ab18cb13095a205c58b851b0b3e22343ce885111ee130c27c8b150b6616d45918adf2c5f1aac9485497ab5a0cfca705181962612b440b8b170a36585c341869f0d362c6c58f844d23021d1c58e8625292e167ab16cc931119460640b8b1716261a7c58d844d23021dd493591deac5717c4261962590a6227a935c461093a49aa8c0c817162e2c4cb0b87770ef6199434186a30d3e1a6c57b8b1b163e11348c083d116224fcc1a283e51052209c649881d0be2188c3128b1d0e8e18743ac875b048e163c1ce8b190e860e528c0cb1716262c6c22685d915ee585c58782270bee225c44f886f2c4a46042be858f29862c62b14c281048946063ac91812c4f12742305625ac2e1cdc3a48b190a320cfc3d651818eb21d7414382452301205e2d4859525ea1a0c351869f15ee2c6cb128b0f044e205c450c5530ab21c6429394430eb9205e58d96170882588c2fb85551142047440b833f06c1589658d877b2c2e0f44b0f8b110882588c9f9855510520dc464993e30ec1))) (q (ReplayFast.packedGroup 6 0x4d41bc408f811e065abe4c69d0df15f1e1ca82e32f8b202440f57c387f6303abe0c16b02915efe1f283f11a85582636483032c121872bdec6230dbd5eee14f9152af7304240a457b78d760c3c145879eaf67188c10e97b2af6b1cf491a92830f0a196c9cf57b38d1a1cac2f9575f8d5e5d7a10dc23304355ec60c093288f3f12c43cf94fcaf5f5e7caf457ad8d560c7491c57ab861e0a2c95157a9851e185c9d0939eaf4f1d143c857a58eda237c94183eb0e7a4e7c32d948caf470a5434e8680af4306343c487870cb6196438493c4a71b0c5c9c6579f803e008c0cb526d8d720c5c9368788a87f12b4a1f563d8d1e1a146bb4f6581363d92041c0a9010658f2bcdc80111d55236a468784a573144495c54d586825352b05c3412c1557ce32495f2aa831d9caa054a18ece5282563c5db158d5b9e343979aac47056cb7345438a86588a9fcc04b27f14bce25692f2af031cf4bd04579890215e2a61c72d29855d8e3439762aebf1a1cbaf47cb820a1f2ab7dc07b2df55b7633396dc8f7f03643df551d82125472b0dc6b72c3556e632b95b8a7fb146c9fe545b8e62516a6dfc6671b7d51ee362979e8ad31aac2b440a181ba028215bc159056d17763a3947a841f1774107575589d25e02227c281089d5c161e89754a6c304bc9b056fd84fe5c12acdc49d2df95666130959a9c43199c710413782e204da46cc6b311b1545613e9598a90b1a1ca8a48d38e72234a465c15311951ea639c87a8918f09dc46348a3806e228a44cc28311312c462958b10a5e305bcae2456d807a15b2073c0e725e119a6248948487b319a41ec52e384224b8a96fc49125bd4b4e01c92d2af430ff494092faaf3f1d2ca374aab862e2aaabcec317116e576abb7c3512edd5e6ea468568af331e742d2454d82be1532555c3e7155643c2bcbc3272ac55e560fd842aaf270f543bc57918c82546abc7d7230c355e3632086f2af174efc1d95789a4fe1e2abc3c64f0caa56da6a9c2831aa515e60ac84330aba15e2bc2c8cd10360e52bc1c1712bbd138e07980aa8927124c27184768a97152c394578183de506a9ffc03f02b21e9a065c06f00d20cc4361833a811303ac065808927fd5dfe07684e903d250c2bbec6cd09e9113e2fe8240800700cc41e87a70006113aba4c0f12e9151660759458aef703ccae1577982e604d2bbbc6650cea0b32947c285251d5dd6047808d0d015dce07c82850de20cd2bb8c08f09714d369a6825aaedf0d3c014576d804e08faae6c2112b995dae34984ad098552f63b394bcaed31b2c2098790aecf0bbc0759164aecb12a42615763863a4984bb0d31f0dc55d7e18b86dea9f754bc19f94faaebb1c643ae575b892611cabacc16f04110c2634d92f486030c2433a830085cb1abc17257578b6e16bc2d98bf8aeab454cba9c66d0ef95d4647c8788ae9f23c492d94eaae9b178c2ef845cabf71a14afd574b81d250c2ba4c08125615d1e234862513e5573e0a995ceae8b1a643014631912618c2b81c4712e0611d2ae8c1192ba15d0e03a80d3013d5d06035806704115cfe019848525c15cf624a8070ae774b844418586ae731d1c30d5737836208223e7c1450f9e22142c35735a5c25cce3f28202ae5f13a407680c885ab128cb9742cb859619b416a5361803a005c007802326c15cc63a98728ae5f05dcb78572d8926138c238572b893a1172b94c49708e95c9e11e857504815c9607780a6ae4710d42488458ae43037c25f809eae3f01dc04f47cb82aa06cc3e58144ae3b0a1c038571b839e55e2b8cc07501a602dab8bc6410d321bd2b8ac49508e1268e4d1899f00e15c4e085822cae23003c00b8070ae1f003400a807086cf0d9c39456f383ca5bcab86c06500ce0d941d4570b886e116ab84c7490e8e11d2b83d22f052a19c2b82c36704815c0e363861c905f056c417570186e24b1ab7fc083010a1a02b79c56b2de55bf62fe845aac7f09d4b1f56fb837e0b6c05a56d9805e5b62b7cc02f02be122cb6c56f783ce5162b4fc69d2d3d5bd62d4877aade705b4abc56f1806a03bc03844e189c213ac34050f187ce43c2b77c3eb051a4e9291cc73d07e20e7c91c56ed87aa576221cc43908bd0be634c8a3485df0bbc17c8680a87b0794abc42b78aba0512050c2ab01410abe1578655056d210e0188159007e123ca1e454d908604a2116c1730a99082e130820b04595bae143827f0c055ba6291858d0aad022604482ef01955b9e10192d902514a3e07c928eadcb07cc8b24e958d463a543bc56e3859a0b4cb70c0f1014d5b7633c85df0bca5b74053806701e2090416656df810e4c9ab6ec6792db9387606a8e1cadbb0b4cad882d0814712fc06f80a2adb7058c0ad8e36adb34b843e28128adaf39840d18dfaadab00e401a82d2ada701dc04e56d19d92109475c55b18bbe1794ad856cf81ca035c70e56cd82ce042409a56cb83be0c2ab64c20b115d5b1e71781a11cc15aeeb5d87a2ad8b036c0718e00ab971e9c3d187b10f82572ab5dc7c1025938ce01780331c655ae607582f5067157266fd81a71c5d4fb600a8055014d4be61b996829c27010401e8e12a5e301fc0654e959d2a1a8c97c4e95ad8a0f54b5c87170d464bd4b4987591d0e3a5471d50498de2513a74acf0f02b6177c2f1845f2d060a9c97890491d2a37cc29a93ed01b621fc0d387af2b92) (q (ReplayFast.packedGroup 6 0x13dc37d59078c6e1bd2c82c6bb09524d22ad3c4b12b4d0b4633a82d0b20713dc26c59018d3a0b3aad5d5ab0ee563fe34e82d0a6a31ac49a8529ba5365faac7ec8e929fd4eae94193aab1f702040cf58f9a27a01c2c7bc0e9019149661f59258b1eb138cc0186f8b1e710640fd9146b1e35bbc3fc58ef8d361ddabc7c6972f1d5466145830f2a3163b691a87f8af73026c7c1578f8d6e12a4ade54d98d2a5e929b3d36729b1059e0b397b8aaeb0fd4c6f549da86e1e1a896d437293942ce89690b303723fca99ac30f2ae90d2e35e834a916b176c35a824f11691fae99a92b6869718dcbc7927486930d2c1a487930fd608a2c37c3e930dd2c5e347844d095a1afc34d92b7111a324c4288b17276963aeb13846109321bca58bc623162d63a683e92290a6a4842c73d11b034241f2c72d25d30c5638e99b953cb1c35e1cbd258c7a4b6631ac6fc6b90f0943468ad90d103664462c6ec6ab0d0e5232afed5fd11bd636e0fd9140a7c749fca014713ab721c4c95493b311e64f8aadcc65f2b716366092907cb1af0304048558d8d720fd4ac68784a6db1b0c9b658d58d2a5232bd1c6c32f45634e3b286cb26d960c6bba9830abbb01a4aee58d183f6060487758cfa2be41f40d38fa0b19b061c9e258cb83f605fc87758abb1560f32c64c3bd0d01631ec5188ccb11b18dc37b54fd8a326232402c80529f9631621e8470b187400486381b922896306258818d07d24f12a95c49908c150ce0c6980e828b50cc0a254e1867e5384a9558bf90022242c5ec53506bd62ee362861aaabf1a8c74a955eb0030c5cc0058b989361182942d2852ec962de34f8608b0730a341f49838a8b70c5ca2d58458a366112a2dc6af0dc544f601d80390c1144ee28d945a9eaf3d5c89e84bf227562d625f8f84b0971a54930830f0516612c47358b38bb61acc25888b0a9b30fb4a6c58b18d861072c57c28b061e60a2c56d6ff0151610e46f936b301e146c472886b11ce2144c219584b11b0f941a2988cb1570a641f055398e5a1a4c3b988df26d654e4c07582fb05e0ecac54c1870b49629e0bf9862b14b1cb428c9840b147197c38783acb1430c34167589f879a0f241a683e0b13b0fb4588589b83f6499ac4cc44d2ec9625e0928a168bf717ec35258958c46110493a4ee59dca3ba2c49c29f081a0f22c48c34d11c55cd60b0973485cf010401e82e6a7434e84930588f895222c2ad3c6bb116153dead3816129ed62363a1928cb1170e7c1af5889830e4bb29ced28326d64e72c43c04900961882c42c67f059d6206c4089e6ab3b0c5c35788bb2b3a06d4216579587de5e52c41c1fb030206a2c16c3173059583693093672c1962063508604a5b34b64101587f805e00cc29f54f7891a53dac3ec1ad06c220443e9587b830e618ac3cc18d25d961de35686deb083176cc205875884206a2c39c0652d6561c696b8138b0df0634c0793bf03950d5e012802706ad20564378814b0db13e4bb2586ba84e17da369c44d0e62176425686891926214445893b50da6130ac34d3af11b1619e29a9158b0cb0a34c14809b24de108c0d5586387ca53aab12d6252b0961861f3828f30b9617e29b886f117161760c3985130b74efc1d85859a6d6603ac2bc7cb085561562d298538cc20ec2c23c6ad308d61460c3980ead4f4dac94196a6b09f007409a584d83a60822c25c7fd05656126c07957f0359611e27c86dcaf175e2cc0747ff8fae1ffac1ad36b0b495b8e11d983500425b8ac22c8ab301d610e0d2853eb0831cfc954530b85c64c2c30855059012226c17186df048e541210dc34f043560fe362874b0c3922ae445889125524ecc32f83b4852f11a445588d884370a5c10d583d863a10b2296c52d033d60ee01c8035059560e628d923d831a12b49e1923cb06f12ec3715833804260cac1ad4cb2a36127422c5833804a067ac18d5d1033d60be38788b0b05b0fccc15c1fb085960a604d86970565609e0358065066160960fd80b30391608e1f981fb21c640dc0d28f58b04341947c281a7227d201699b8804b03f1a5c458581d85060cc2c0dc4370971606661483171779605e0b895c4b02b0a641a683cf079552d61e794b4a5db146c97653738d5a4dcac09cc25049e2ef282dd05b21f206947bd58118e82093cbc2580f8a366022c06c18103f64072c05c6712fe1503664988512819602625685a4b00f5bfc0535805adc60204169580381e202aaba9d7530795600635786deafff18e4bfec7470c395fee7fe913f037242fa87bd0f722555f869a997e108b14cce0109332aff310dc22c57bb881a5eea87bcf73034643da028c05110ce1412bfbc1b322615fd631c948f2fdb5c8c30357e780d201b41045639afda5f9c64c4631891a18c244ac6850c4a58e444a9526a8c719d433c867f28c55fce91797f181ea0822bf7c28506755fb618e830f19c55fae28d85a4afd303e419d57e7862e30f2bf2c3532f3e0f32bf1c3ed177d5f869a9806f093a08f430157df8d160acabeec6b308d222ac9a8452d804214b2bedc51b11995f66181830b2faf03ac19d53538c124d4c11e57d5a75e4d42be9c3f726e95f461f8856891c70a7c20683cc8cc712b433188b1276622344715339a64a147499c57cf8f3a168abe6cf8722065f2e04080a8ab5f0d34be5810b24ee56bc1bc57cb869a580411f806b04fe) (ReplayFast.packedGroup 6 0x22443ee81ccb37f02cccdf8824b3e7125c23957978d3a5e5acf8c68d33b502663c980990f2d67be8df85ed22e167b67f385cb20155d2e0e8974a83f307e404c81aab3d710045de54c3889a5bf4a4494c29f2316ac7c859e9880e5b9acf3c2b501ba0ac218ac31525c1526e9b5949ab3cb324c9da478787e21e1acf1c6b70d72329ab29d65311e9610e1f8936485531984154525f889a1a34c218772a47f48fc3ce925e9f23026c7c853a38f121e1c32d93a2b3c3113494255a7851e569ac8fc743323d677e28d844d0a7d56ee35b84a92b755f56256851b0d1e11342ec8bdf256e44ec446888b19262144458886b276a132c26186b10a7e09b424680df02be18cab12c44d2c4a3502467c3fd119d4beebea8566a5170d1494592fab3a71a1422699d32df9677639d9498b3b7146cb2a59d98e7e0a5abc4d789256d671ece39424b3af5774ceac0f90a29674e991986cb3031894cc058e18e7a63829b3d36724c16746c0792eb2df9672e3768680900b201441259bf911a216c4a859bd890a19eac12c04300824d42bc4d41929d9443635b87829ab75e248bc4d59896266e26abc3f33049353e473889b2ebd351e2ca875c9a7f01b4035864d0ec134ce32086fa9a4f089c5ef42a98552132a449c6bf0e8a1802319c8930c652d0ecde8d3f1a4e4adc3ce88f71686672c6ad4bdfa56e58b46a04b43b37e3564cde8d3f1a8e2f7c5a181990302446c2e285b30b8644546998d2709f2355c3a2869b0d7e353c95598eb2219673eb7e88df339b4dac95b59cb9a8e548c5ef5373862e4dca9dbc7490ebd180634c86412e2e4aac30086f3276e1d6ace4c0f506751ece3d995ceb38f4c7ca2d59c582864352ce1c087033d6706355831d2c0566f6cde8d59337f351c5ef8b431a4e060434984ad2c2a168ab8ec4a12e3966f62d48b431a8e2f7cca3c199328d351e2da8d330962351acddc6a325e9351e2d88d470b6e16d46ad8d3333731adc99c4d4f888211343db8d4eb36f1a5c04d92f2b36b0c749b9526d87ea49b2cd9c6232a4d66c619f873511995916b228788b35f0c5c14597de9c171cf470559ad8942513a175c8e72781085e13b821705d6095acd5c85b09b566a61fb8b48ad930984b6459a780ea02d2cd2c2c52e91668e0a681470e9257b2cd0d1cb20ba14d48df599f82de4b2accec42323ad53360af8101299904ae3e2812ab33703c419d58d7853e635acccd3b5089a5892944c09b0d2e4a22ccbc0a92f960a941e55995803a0194099593da4c6089cc9e88e4a98b0a7ca62584f8a3a500ab1ad84f2c69664e0be88e2b3231b0c14a8327324e0c12cc7c5590a4a116a9d0d3a127e5663625688b0ac7f4c4cb1f861caf43100cbd0536d8ece4db2bf2c2a32fc95bee06b96fa8f7f11fc3df588d8d326232cc5c73b32a535063988d40a6a31ce49a856fd8e5a5092aafc7632abd4ed639893b4aa4f1a44a934215842a5bf2a7dc72f29f54fa63489527044e4fa2cc4c15b2db1233e46794eab25f30843cd8bd2b2570d14c97918caa7b1d2cc9552a98a3654f43b986510ca64aa4445923eb30f496c8c658bb8e9662ea32fc88b11224aa49d9865f0765660e0369982afdb5734bf659858d3e44f292ac09b1f0d1e863d09254a50b12a4942598380ca1452cc0c6a90db965fe220862328b965f692d997b851e0eb29b9c68926e565e65869793166d1df634d877cb2ef10d422d43b5a4b64cdc1da56cb83c25b2ab3ec69d0d8659f2cbac6c109e965ce35586dc9b5f36bc31b8db2b11b1af4c4659718d261a345a855498d8255229fbc15927ed13fe27f84d48737010401f839ab12b1b74c4a84c6b11f1a4cc47596f8d720a3c458596d851a1a2c45857cd82fa5f32a1bd4370f154f8e9f19952b2d7188c51a57938d465e4acaec6cd32b965a696f857aaf43502c92e97a0b2cf0a543618327060565969d988f910561e7428e878b0cb2169acb1c6c30609658633f8304a99b5334095595f830e53aacaec0c50609656e19399598d3647d2cabc1873011655635b8cfcb2a71adc3c5594d8d726532c70c34507fa6382ca8c2950609653e33586730de952aea55882a85730ae41618680b29b1adc66355d58bb65754443585f8bb21134c2f594b85160c44c14594985320cc2ad5c51b2b55651e0c0911ab28b0a3cc9f59438302556a3a7c4412ec9186e35e874f0c6e186aca0c113029d64fe46783acb20f1af4c8355abab56194432b948cb27b20441ae593b83d255aac9cc6870ee564de14192d4ac030d341be810b2c0164d6023804503e9554eaa988e48c3f49d4b91861eb267061c2d05931851a5e02c97c24f104e20741ca592d91e61e2ac91c1250f5a648aa48c4a90dba524426a592b8d360d2aa9ec8e511be4aa49b5953cb25357b40a757d5afaa21dac93c84b059d0a76180827b0539641e34c9906adcf1aacb7354db851e64121dad4db076964961e891530cda598ac91c80f06bd607e14684a9303d648613d825cb23f0fec1a2851b031a64742d392698cc219749459268ab57233495488f111ca56aac8ec3fb068a0634455591b8d7264668bc9917a4fe4c92c8ac6ab26491eae34887aab05f0a34345982eb2270204b9256b586820a3411383b32d6a0d82adbc4010d720a3cadb591182fe100cb488784b21f4aa4c86c88b0b3d4fd629d93f50b3d642e9418896b213))))) (q (q (q (ReplayFast.packedGroup 6 0x3a748248f091d8a38cc0728f0f1d6638ec0af831d2d9141260f3968d34ae0a1cb3b93870eae1c8c3f396a11b892a0eb599442862738ecb518e6a83cf1d5c0f3904906261c5c33786770e461784023804500962b3427a857b15064e6455743138bc21794143825b06263aca18ac4bf1be90c4e18983150bbe17940f39431064e1784143825b34da19243ab85e30a625cacb508623152e31fc6e09a3321860e9c6835431862a19243ab85df0bc614c4b959a68862b079c32482870cf21c940b892d5346a0cac75583c519660f947694313850e0b5c1898065062a68d4d358eab8cf21c94b3684169c5707ac1e543158eae178432485df0bc614c4b9596a1062914c639185df0bc614c2189c5e10c920a1c39185df0bc64b5418983150a63116c3f34315849e370a189c7570bbe178c297972b2d41079e32487570bc21794143825b0cde1c8c2ef86670bc61be48fa851308b667cc0f3853125aa1f9c1898315049e177c2f186490cde116c39182870cce1be428985e10bca096c3ab91f533e6079c29892d50fce5a846e143158bbe178c324866f08b61c8c14386670df2144c2f085e504b61d5c8fa99f303ce14c496a87e734d10c4e7198eb11d423aac7568e2b090e010c0af8535199e16241898315110514c62f08047159a27dcb54824f155e3ac4721855d1d59079e2ef85e30c9219bc22d8723050e199c37c85130cf24dbc96a87e70eae188c2f081e725720ea4af993d1159646444e98a972cca1d042988a3c83cf178c324866f0e460a1c33386f90a2619e49b792d50bc2179412d8303060a47d438b872500be0e9c7f096a5332269bca18841903ce0304acf54318cf21c942069431079569be33383e10b8a1ddacc8c667332169b633786790cce0cac18280ed0df141262ef85e109424122d35c3ed1ddd699614387170bbe1784a2793fb34c969a6b508cceb217549cc85960ab4cf274c4eb9a329edb3db4712c1a703463892d32c66f0cce1be276acdfb1daa12fc76c5a639e12382477a9a632d435a8471d485f8d22217ad31c4bf1af539be6f88e75055639bad30c241059d395e72e8e5f084a395ad2fc72b309568162129a051cdd383e71f8e0f0372395a7b6cf6d1c4d6976030805d06615e6e75b8e8d055637e22abc4410aad3a4e7498ecb06b638c277cc66f0cce1bd22a7c54f2e9922de45b86169de74984bcd97aa9c9f3be477984bf1bfd39366f68e4f097e3932d2dd5550609696674e8ec505563822d2bc5df0bc2695603480670c9967ce2f085e333e55d3624d974cad135a247425a5382124752b68d6d11cf169462ef85e5057e09f411f44a38eba128ca0356df82225b7ad27c7170bbe178413d875d09461932d26cecb1d76109473d59038d86640ac4bd89712b9162e291858b288d55fe258957eb49719b433a86f4b03b03d4c0e5a498d0e4cf29a8d39526564d42d23c73927c569161fa9a43862e46ead20d1cf34824812c55d8ab078d6906211915eb3db67b47d05123806e00d401c904d1ed2069c8915a3f844e04948265a3d8d4218e4301485f8e5a217ad1dc30f063a27aad1cd3af11a5554eaa98772b46f16343ac5a3586e20ea2d19c6490c9601c2cf6d15f034e068c83e95c52235520e31c8b42947f12a4b0d4a2d8d8a1d2cc434a218b96170c2be8a3f144216b4516851d29062d0c3638747310d28fecf689750b6e16c451f8d59145968c62589338b3db17242e19a310b96012c00b8015008a15f40d89a3333da06cc0cf8fd2b46706e48a784d322a968c60258045008e432c86684d31f81520e39f8017002a011402385b50b6625d40cf8a3f12921ac4d18878b1ab623cc9dd9482b46306ec0db908eb45f1b0433584df0de568b631d9738b2071a7419393c90df202b4c8153ad85164eb2d15c73d07e24f72d14c69507ea202cc6f5a278f321dc29afca8f0e5a297c9af8ac0afdb18e4bf65987814e02ac34e96feae7b012cb9e57c5849e4c1ccc388a4a957026ca55926e85d34e44be282e89d6b3ad4983543d82d650f2d12d1dd20ca14d48f35197849e465ad11c12531055e1619f8735073e5e12d10c28f31814d1e35a9346b43f1004d0ec6b922d5686e18791bab247146c39a9922b4331cd4a945a178962613ca0c84dab42b069c7c1596591be4dacc04592b8c6e180ac29c73b0f154c1e39f9306a98f1d04c954663851a198aa4fc51b293d4d161f5873b0a3a061c2d3996530a54a360c394c68e1f176434693450c2d133638687010e0e1c3c94644c5899a194c26257a58e565e92adac3eb22d745acd0a87052b6968563c286ff22d5684e1fe8568b4230fa4a6a476b8d1e1daa3d5c5d9051a1eaad07c79d11ee22449d993a387d64e8a9a3c3f9231a093c9a382e2b41b0a0411f42a386a60a8c1e65a0b81363cfad04c4ad2afd52b6a569262886f1a64b18936d086e4d4a860d0c103723ffa45ac28b061e22d2d03d36b246a168c2d086590e121e2aabfc5a32afe48cad02c2ab1be14c1e3599306a94b147439d94a4b40712c42d15a018e6a04941b0558f82725afcac759ff87de07ec93c59fd8d2654babcec3ed2f3952e60408028a71f52e42d152818e221c242009281271d67ee01c803706f567e61bb978306f92e4e18e8b92afdb1d2c36298bb2fda1872cfbc17d30115b2602096c8af6f0fccbdb59f58a3a06342d341cd8b4e) (q (ReplayFast.packedGroup 6 0x5b40f385df1c2e39dc1ca81b5103630b4b3a8c209c43078c0b681d906b2391471683e11c8e0d640f3967f0c46079c38b8e21041216743af4e4b8bc22e2c0c08c269c8f0d640b681e307c20d640f3839f0cf2199c76696a5324d391666f817d06b205b40f186790e4a0f341ed4cdf86b219e433781d926de05b40f181e70bc2337c7168303060e398c9568e3f1d2538b620683da99bf0d6433c866f03b24dbc0f385e10bca38b4b388cdf060a096c03592cb073e397a66fce3f1cc60bf466f4e3f806e17942f18087021600a2716c35903b205b40f185df0bca38b4722806b048238fa716c35903ce19bc33c85e1060e0c149568e2c9c8b19e433781d926de05b40f181e71c9639147234e4b8bc2051c7258039255a4c9c0438cde9c973a4c72c83b93385391eadf83590cde19e42ef85e10bca003c00e80c900ce096c1208dbf060639641dc83de9c8b0d640ec816d03c619bc33c85e1017e38fc956830303ce0f6c10483b91cad38fe1ac816d03c6079c7498e2d9cb22b361dc83da93ef06340c38af48f7b19bc33c8303118e3baa191c28d327d07661c085df0cde199c2f2832303b2683437a9639159a3b020ecc38106461ef42f085e504be079c392837b1c5a38fc4fb8ebb1d4210740ec8e19871239124fbcc3d1c7e27d44fb96391c32696271fc1e72cfd38b661e89f513ee079c75b979b2c7259fc70cc16f01de68cc77c47bd987a177c66d81e70bca090c7258ca2864738641c0816d19ca177c66d868d0e5617842f2825f03c6079c15383cf1646328c19f839f1d963adc751841d0772098c72f8e2d1c8e38fc93c8e7703ba385c06b96fb0f7a0c8a71fc1a12aa538b60ec96711cee06847164e19870205b467285df19b61a343958cb3068a52040c38b2282db078c74a816d07a238fc70c84172c720ccc75d4e199c7e078c0b683d103ce1c5c70c8e5b118e1d6a72dc1e70cde19e41818305083239360ee967e9c333a5470c4e3f83c605b41e88e9503ce1c5c39285df0cce17943bb875b28ae1d743259a0d118e0dec0b9822d2e2269b420b8eee82db05b4719c1e71d9d386ed2d979a9c33373c6fcc1e72d79373ed2b97ee82db3bbc0b68a1b8cce1dda0b6c3811b9e0e7c0f387171436328c50b8b37081a515c3ad875d17a6231c0fd85d10e2e1d74b3f969b1ce20cacd19838902da39026e7c1e31d2a0f5a671c1a71be5231e2f085e503db09ec12d41e38cce0e04769877903ce3b240f1839f03ce07b438b8ca3081a2f4c59b81fb1dba39e42a7c5d10eb907b6392867907963b2467185e133f60ddc1bc8e33255a153a0f1cdcf1bf239240f38ec919c6177c2f085e5083206c40f181d903da3984b688e791c3201ec46380d51d4a02d43dc87ef1c36345468e8ce72b621cac74793a12b31386e39285df0bca67ec1bb83792a2a694a6fccdcf03ce3b2433c87250bbe199c2f085e507123a9412d92ad04f64b441bb8e8f1dbe312c68a8d1d19ce17ac9d04dcf83ce0e7c7644ce3808e01246714cdf9cb638fc1c48e5e8a9f547467143818bc2179416b825f0a9e105c753824f03ce3b2c66f838132f620a43fe8dcf1bca3a5464a8b8b315e363a6e7c5e10bca0b5c12f854f082e3a9c2ef824f1bba5ea466f454f83ce19e439285df0bc2373c70d83cb2796093c6ee8b8b0a9e3a5416298151bca3464395868d067e0e7c72f8df9034a554a2a7ce1b1b9e1c9433c83cb34a24f2c12785e10bbe377416b8ee103ce609c1998c951c9634641e8837b1cba0e242f08acb03ce1c5c333875b0eba57ccbb9854f01e203ac8ea8d8f0212393272ec5e10bbe093c6ee8de50e564d9c64a4e4b873e089c7464e1b8bc2179416b825f1c363a9c1dc8ea49c37373c16b81e70bc23b841278acb1c6610746138b8b1d9607ec1c48e7b1c9605a4bf84dcf85ae079c2f093cb1dc2093c5658e5d1c661074d268ebb1b9e0b6c70d4e5d8bc2177c1278ddd05ae079c33c872507960f3420e96a91d6e39741c4839f1c8a34640ec83cf07a239d464a8de51716068cd2f56a98e4a19e41e685e1049e079c16d830f192a605468c839f03e6385a9e5c5e10bca0b5c12f8eb299c739241c48ea499bf2d0c1278cb2959b177c2f08cdf19c6189466d41e783ce2b349e5859527515a362d8951cad0701b403783a8acdb1caca0f53cbae9a4ea2742ce7d1ce21834742504982e268d278cc5e10bca59ba6f0c55d2e752b3656681e70cce378433786f534a21bcc07c82830e2e4f2c2ef93a902f241249e84acd959a079c9d44acd9bc2079c3378667159a127c3794acd82f23c646f081e70cde199c2f085e50bc61bcc37a8779050603e412d97112e1e0dfc014973d159a3acc3068efeab3f38cc4714ee1959a093c4fb4de19bc25a0c1b78ee09e33079c78c543185065fa29ccc3712d25412678c8ef50bda3a726f0cde10bc21794141825b03ce1c5c392871d0bbe4ea42cd858f27f23c6477a8e9d1d663bfc30685ed1bb937860f387170cde19e42ef86670bc2178c78c8ef51d3a3b142f68abd1bbe377436d831d062e4ea47848c9119b605e49e58de1259a3acc182860d2d623bfa719c19103264c9a0f3cee1050e079cb3b83a90bbe1784a2784a12d1a695c9c387570e460dc43f38e331132698a719c1e72d1a695c1439677270e0ea41b8836f06b2177c2f0944f094211ec3ab85e504b6) (ReplayFast.packedGroup 6 0x18403197a710461f9c2d9853107c6067c6a385c70b521c9c25c92bb07ba0a5434086830292632c4ab89251453063425692a48293003c02f81b1029200dc01a8a291bfe247a752d0e31fbe426a6ffc1fb1d4924ee49d8dfe9d931cb4a7e47558eaa1682760c72d0d0e676a49dc7452ed2017c02e893b126626040fd8209006e00d4007800d0b5e065c54281491d4b050c79c493b8e8a1b2c02f805d001e0034bd385af0b6e16cc1f1840f032e08247528907127624ac48f9879323e050c75ec56311153a9675d955b11224ecc75281fb30c625ca752c0371d4a3d6a75dc187030225ca752d0ed0b863872750d14930ce40fa6ffca971bfe3a84c4b8ea513a6337c1e98eb7947a257401b800f001a3a9e0c3819d20593a9654b895d330a2af450b879b14cd3a8e0c396b49d4325746ff8a9715ae285cab3953b11c93a4e226809b1eed37fe54b8dff15ae2574bc989d3330a2af401a803b14ce3a1604d844d1f2537fe54b872d1bfe2af44ae925f14cd39de1e891989c5b3cac81a81a3204138768758535203938565189985147538461e98cde9c0f0f3c8cc43238d2a0c8a6ffc039007666143db97f515ae2b4c565913d0c0e1aa435086232ca2274a6fac5d926921fe49514df3889a49426f6c68726ad337e14a86a32da92c3e9ce88df2acd21f602480450cfe211e339830a8c874e1ca65833b0d32190cc7c4629892265da2c1c19106aa238a2a7c3f707d232ca2a2c7630ece0f6a236c5450e5110ce3a095d480ff677459e404f8d1e2c3a026c04d0866174c789404d88660134068804f0a9e11b403f86290b06600a03fc03500fe4b122c1c433009a013c2a7846d02ea1c942ef85e50c52545414182c52575153e4258f0701b2387a236c54f0865013e02684330b0611b4027454f8e2e153a027c16f0e4a177c2f2804f026618a4a8a83770b270b14c014583886605bc02680d11cb611043918583009e579c31482830b26171c2a945938b265c3c0534629ad9e385406c8ebc8b070134236c0d12d6510ce2738e86809f00d42f285e31c590136704804d0b92337a026ce0901be1c5c391804d0af616b47468f08809b382427386291bda013c02685cd1c81013e2e68e80809b037406984e7009a013c72d85df0bc217347088e751cfa397417984330aba3a142368d7f1b92211c226887d0b0537b67048cdf81be139c73f85c71e0d18a62f085e32e524ea2273c04f1cb6036c06a8e7719be5b146f48e5d05e6381c6fa84e71bfe10cc3068df31bda5dfc6f781050366387423686292d5d38762738dff0aba17247014df381b6337c73b96c51cba381c06a8de905e637d42738dff0c1a37cc02296df1c3937ce72d85df0bc200e455885ed1be5387606d8cdf1bde39dc6fd9a5119be036c73b80d51bd20bcc6fa8df31cb65b1472e8e070bda139c6ff860d0bbe178470e8dfd036e07bc60d4e1d85ea5d5266fce7701c63a4c70e8cdf1db13a4e2e48e771cba4ea2273c4e71d1b17842f1975a9cbb128472e4e7781c23b1271bc101036a588a71ac48325c138a671b81a71c05380670081a71c69338eae49a5119c638a270cc0eb1c3139c60d894509cdf1e8c3d781a32e3d393678c8e4c9cd7399c0d08e389cbf122c28293df0b0507460d981d09ca3058c0aa8e509c9b010c0208eac9b0f06d46c34e1d81c638720e8c10527ed046e14392d480ff17942f1804500fe00a4391872503ae074408d4d539aa61d6a722ce4d1c8939762ef85e10de2501a29fc5190a7d396e77a8e5b1c8b39149d44e5b9c9a3bd272cc0ef2eb116160ac855d0b09395e24d845a9c9b1654ba64e4b82d25c6a723c08129ba029a70dc0470222386a722c5df0bc658823e7c1590f9d38fe24585869c671c5c3918047009615ea716c0452a6d38860228e3e9c3717942f1803529710bce13b82f32695386617a96f69c2f05d4a254e0d82ea61326fcd3ff0f71337e03f80a48f7b0c2c3de830699b71c5cd27875a90bf38840d981b51c190e0602280490615079e1f783e517c905b60b68e330706107c75987bd1d8907760ee820883b319bc33386f901ee57ca0b6c16d03b2337c3de838103ce1c5c2ef875b0eba0a14324859d10be336cd3693d090bf1c5c0f3875b0c46351c42f8ce5197a223c667485f83ce1c5c3ae859d0eb60a14311866706fe351c3de9a6d064e40e4d338adb1536217c5354cdf83ce128e38b85df0bc2128c3ad47bd8bc2179413b825a83c7392c024866f0cf210349e98e4a83b3079c337867903b2391c3de81e30832385c726830483c7078c0ec8e470f7a0ee466f81e70cf219bc9b787251c8a392c6fc8b3717a606047354df98cf219bc9b78e4b03ce177c2f283cf1cae37e476688c7341a386a6fcc1e70e4a177c2f28df92d12231cd068e2d06f6547470c4df983ce1c5c6fc875d118e38b40bb858f029a386272bc1e70e2e2c345d481811cce153c72b4e2d884a19e433788c7060a55540f387250bbe1794d06837b26de0c74d028e2d01d205bcd198c2a9c3338647504e4b8e4a567a723c6231bf13916cfd8a169c5b0dd4a8e8e2d2aaa39bc07497589c5b19bc33c85e10bca0c1412d806700d6082472b8e219c8206fc7084e17918e37e266fc5e10bca19e433781d91c420c1412d806b00ce078c0b683591c8a38b466f833f1c9608243a0839f0cf219bc0ec8305048e))) (q (ReplayFast.packedGroup 6 0xc3c1fa88b6943f287c34a828d343e45ca8b5c40122d545ce02989dca137279c4ed872b29b13bce7798a5ea0bf1ae418792389de727fc6ff80530e5e3bcc4f39261044e4e4c4724ef38e5e37fc7798a549f2337fc5044e118e5a676a503c24f345526ce34e89b28cc700ec3db84dd156117be1f8806100a6004412b873d0e5a1dbc46f92352aea4d544f584dd13d114ce19f893a8293113484d40538cc6052401d853300a64644a658e070bde281c5688abb14761cf4be885d90e620d149704cdf8e5a64e22f7c0530a660f5466f40538bde14cc331814900a61cc43968e111c2a39dc1a68fdf33f63a161ce8f7e9c2305241f899312f6a1aac35b86b1117e3f7c8ea92a514e22adc558863b1469014e0a485ef140e14cc39e866300a6255ccc28e771286247c2ec828d1d09014e2f78a071c22014a7bfc3f1063a4f3cbe840538bde14cc02f805d00a600d401c803b00c2298c7c8809b15763f7c3038643063a3df2708c1490cc614cc7bf99851cee28c47088a1e9eff0fc476fc73d051a56e4742c51b2515384601a803b1d09281e33181490e7a52622f7c66302920fc42f789cf0e5a5b9c76f89c911661b0c4e299f133ba68b44db846f137917be2998e77135e0d14331998513821cc40a483f10e7a146c38945338cc605242f785d90e62281c29989ab0e7a0fc419f851b2fb65e1447882472fa24d5477c497ba79e1e22299d34b140e17bc02f80610752417c4bd88f511e623c46498811103a496c0a4805f00ba018403183f10a66284c708969732be27ea299c1490e7a1a1435586630e62176416b8035007200ec19f839f345666c41af8533024645cc2f88f7f0456037491c505fa322198c01b8a0f073e253c092905ea697281c33185ef0e62052430b88e511be207491a934b2fa2198c0a48a0f0e7a0fc419f95aaa6970524368919113560fc4d1588b3048e3be29a4ca0f024a253a993c6ab0dbd4b86bed88f09bdb1a8c3bb4a078bde281c11386630e62176402f8061075237b2821c037007268fa6f6c663029200dc01c803b0e7a0e7ca4b90430a6645ca503c2a70bde01740308a070676283c18e89ff0cc600ec22691be940f281c509869b0eee17bc331814900be01841d483f11bda282c9aa88f519264b8431193b513fd4b8636186f30b9e1d826f6c7470c763daa503c5ef0d22198c398814900be01846f68a0f07521cf41f8948d11661adc5058a010c7654d44ff8a072856530a6f6c6630e62498446f923512f75f440a445ef8cc6052401c803b0bde2824cc287b70c0e484c5098a0f0c4626ac39686ab2ca117be0a48035007217bc6f689c112f60a5435592e115761a8c1679305861a48e2970c14925a33bacaed4ded8cc61cd40a4803900766614303863924263b7c4e289cf07e237b22f7c1490bde4b44cc297ad1fbd4b463318a55128600dc01a812501363cd2952c6830d362954153814900ba00d401d806106762adc355831d0dc649e68df84bf1ef947560a48039007666143038fdf0c46497a2f7c0390076498c47393af1136475493c85ef0c1149e68ea81492f5a2ada8eac03b0f6e47522f7c66d0cca1da415386630a5e052402e80390076018419d86a50c0e18e4311925f26be2b041f185ef11a5497e3559180a42700e401d94c8a137498c44092509f23198c531844d139e14bc01a803b1f22255a81ac69727152aa639897d48cc72aa433188238b52208a77ac6ab1d99198e55486631dea3b7c7ef903502920fc401d80372dd2426c54e51d582920fc434a92630e5e23949ab881d156268ac8ccc24709b9426e0a493c111be48d49ba503f861a4c4281ac149007600dcb7480390c0e1edc31c8aa514be2b04810c6b11d993f7e01d8abb0f6e2b4277ac03900763bd47ef8abb2992273a7efc1491f271a1c40597d09deb052477a97d11eef23c47b4c79927813bd634586ab0e7a00e401d8abb0c0e0fc4afc4edf807200ec4bd87b70c121a844e44aa98cc6052401c803b150e1edc54786070c12188c35089bb15271aac8c08933a63a5f42331cef51552198c4998617152524ce52489330eee1a8c4dd803501363e82331cef51552052402f86171526292449984ad1eee4ce454287490b1e20343ae86631376337c1ea967a8cc71a3c2ec80350072026c7b482270cc63b7a7bbc1490d561ac45478a890b863cae3a3863b0eb12aa60a4803700765ba441187e70b521c6430b8aa914c612b499c86ab0d622b447958ac49ebf5d743f34f5b8e8e3cae31d95569df3272426e89c49deb05243c3c73d11be48d43c34edf940a289476f91988c0b1a643024eeb91be3b8691a97d092f725ec4e04edf940a0f445124ed3b41e4ada767c03700765ba2766c4ad26713b2e01a803b1f46484c25f92269bff00e401d899f8d32182249dc5d92609052649d8149007600dcb748aad0a3a267c41187e70b521c9c4ae8a6715ae37fc75dc79d11d255ea6ffc93b0292655cc0499931479267e49d8149007600dcb748aad133e25745338181282e266644887dd07de626a4bdd191156d05263a29769029125de341868d0d0e44f455b414982921b2c41197a70b6616a41f1840f12f6241c4bb899912e612c475d86932549249681e8f5f034a43aa298c693287d05263a2934f0291067e1f792788293003c02f81b1007600dcb7487450d961d9400680130072) (q (ReplayFast.packedGroup 6 0x4e9445f803906920c5c01d868533de600218dc319075628141a4831707ea014c02e806100560ce417399850d721e0401c803b082e45b48db831b117e112cc9889c088971a142f6980086370c6450286b9246a5bbc18d4319940a0d2418b83f500a60174030802b06720b9c35c83190f0200e401d844b1cee287c70a89af082e45b48db935d0bda594a225ca0506920c5c029805d00c200ac19c86b9089660ec91c87ee8897112c5028349062e1ae491c89aa88970d24502831700a60174030802b067246d45028349062e014c02e806100560ce41739985063200dc01a87ef089638543e189428fdf28141a4831700a60174030802b067200dc01a89fb12321f0e82e8f7d348a06941dc90fa88970d24502831700a60174030802b067200e401d99ef20c50d26029805d00c200ac19c82e7330a281401c803b156e0d2451c8e77265e283c4e49063347667ba1a4c2e7330a00ac55b8a05006e00ec1a48a0f0e6643c41a08829104e082c649886b10221c2439b873b154a253cb748a8f269254a41b0839d13c64ed452f434985ce00ac50286b9143e64c44e442e785ce00ac029805d007201841a4833922e10d2618c802b15a20c5c50242e7863200ac5688a05062e0c640158ad1140a014c02e8037007200ec030833907ea41741a48a1305ce0d6c4e78429242620dc55d889b0d0a67bc9934349806a014c02e806100560ce47be803720ba281418c8ad1348a1e0401c841724ee0ee44ab81a521f50b9e18c802b15a2281435c805300ba00d401d8061054e0a2c3458227066a2aec8df8f7d1d860ab44608a63097a490a156c039007644f430386832f79082e1a095b68057281447f83f506920a2c35c830f0e7a55d447a880905c60b9c9d688f910760a9c0299a5d006e00d40158039007645c482e91bf1efa3b0c91d842d04d60ab4069807502ba069c92384bd013e1ec43e187ef0f4e04b4225820a91ff0d24502830f07ea1ae418c88ff0e72271434d9985054e014cd2e8039272e45c41138ab0938b1b445628fdf09ba5eac12387f9233e21d247fca0506920a9c0299a5d061e0fd43688319247655d447a88f90ffa20ecbd5842d1fbe6614255c4ab12850d261a48319144a12be4e7869d06fd0d2650286b906320d244e7869d1d4e281435c8319006a00e451d82991c0e0b3c9828a12895700dc0fb842522460d6c82e4349938a0f4c767869b140a1ddc7758349168627ec25586231ea112ae502869b0d724c1477843498d3627143bb8eeb1d9e661450286b908020a3c77983492b7a188c778830d1eca56dc1a084ad13fd0d2650284010d720a3c9d28897002201840298259006e00ec77983490e761ce43318a5915424ed4b748a888693281420086b9051e56f49d288970056637cadb88f50e0a0d049d789ff11fe282450584af095617cc308824906913d9650284010d720a3c41987372d321d6a779c01100c2014c12c8a051de60d04adb87390cc61a3c52c4ef393fe1a3c5044eeb8c761d1cb3985cf0eb1271634d8a0500a669741fa9397138a4d544789337104665644dd8825136d3b3e50286b907aa0f444d78ea7851e5e02502c31900a627c45028ea7144a0f544d2831900a627c45028ea7054e69741e889db32620c6402989f10d6e65644ef4ea7940a014c18c89f113d61aac50f89a51d9e0f447534ecf80a60c644f88a05143e26944f586ab006e00e493b8ea7b262276a50fc05300ba01841ea8339307528160298a0513d60c644f88a1f144b1a6c3bc4a1f80a628144f589d9063227c402f805d00c2018c50f89a5122a289418489e0944b014ccc2904313cd287e0298a0513d60c644f883d3144a287c4f04a2580a60174031806100be24544ed89d9006e003c00681251d4d287e18c8053061227c2502c6d100a6276418c89f1330a279c02e803900c20ce450289a5044e0c748b84a0580a6017403086d106720c644f886ab006a00e4351932f059e276c144978093c7188c2f6875f0afa14f218dc05326ba269218cca1f07ea281418d831913c6381c1a699fb073a28943968f7f1375278e4f1872f144b5b9c18c4a1f8632014c4ee831b13c23bacb7e4a0586360c640298a0513ba27844ed96fd11be48d4d094a0586360c645028a250e5a67a2502c3190d0e17ba4f1c31b0632281447ec72d2dcd17be2008ef286373b3c18d83190d56293c39d938086370c6caff83188637237c91a8ecf26ba0c6435580531d9a278a18cc053063227ac35c85ef151e287c01b803b2dd23b34552431980761edc18c9173143e014c18d89d9134a279c1138053134a1da401a803912260f847b2431ba2e60c6c47e89c086370c6447e8f910636498a18cd17300a637fc18c916b213626928b5d173143e37fc18c86930d7223f44e08a31051645aa47ec6170637237c91a935c86330d34cfd839d143e17bc029802b251623f44d289e113ce244c8ea83f10c2e23ac41d88e710a2026c395869331aa22dc21586590d6e0c6c18c8201099266f4265528b869a67ec1ce8a1f251627044a1923b01361bfcc25528b87ea1ae41a699fb073a1d9c50f86930bde1cac45988b7291a0c3c39d89bb138a59ac4de51738d3a45ca8eac053006e00ec39d96e913c5464635e9a2c943f287c52f89b322e71da41bf4ef3851e687250fcef314be37fc0298a1f069a67ec1ce89dd14aa) (ReplayFast.packedGroup 6 0x263c4ee81bf341512f614b8259006e00e493b83cf066a07ec02e805f04120184029801104ae00d418b830f1df2272412784d71ea640c41dc81a521b50cd6029896b061e259214bc5b70b66096402e805f006e00e493b820900a60f3cd2e800f001a0cd414b825900a600dc01c9277079e697401a81fb12d60fb425e8f291eea0ee43f744bd834e068c82c83b9203d0cd602f800f028e096402e8037007249dc104800d00a6031c1e79a5d00c2018c48a890712560fb40598ff31fb23ed41dc81b31f8d0a5e0cb83348027096414b802b00a600dc01a803915ae27c453184bd002649dc1e789cf12ae1a5c145830f013662bc6fb87f9320a29e2302cf3f095f3cdc0dc8f1e802712bc14b8a3b00c2014c008825713e200ac56b8349158a60fc31c84dd00262b42257c29700a627c418b830f095e2b4225ec259097a0a5c01d94cb00262b441bfc69d06fd12f60299a5c86ff0a5c1bf4013852e014c4f883170da2014c02e806106720a5c0158ad70e8a2aec36880530022018403184bd0c9a1b14a37829700562b5c2d9829700562b5c00980630b5e11c225ec29700c2014c008825713e200ac56b983f158a1894127918884b318143118259007200ec25e860714a912f612c84bd14be014c4ee83170c0a017403083391059181625e825914be22b412c8605052e298c47fcd4f2bb522b6029825913b920de33287908c1b28cc3128a3089571cbcca24259897a014c02e8035007601843068259067249e212cc8ad04b212f453a860d00a6277c02e80630a2a20dc03083110db626dc76584ab129d18364568259097a29d402989df062e017425e805300c20ce445684bd00ba018c28a91c684b323fc02984bd13d61ab4302829713e21cbc27c82592ec6269212cc053097a23fc4f584f90d5a0a5c4f886930952017403188ad0a2a20dc3028011007201844a199fd11ce216c44d84d50dba118c3118919317609644f4860d22cd253e909864c928700ec905491980a600e401d86230bda620247fc8370c0a12f414b88ff15a21cbc2d7941f154923fe02e8063097a22b428a84f9097a014c02e806106720c5c8e348ad8b6620de01584bd15a60a5c56b805313ea1814aed88e711365d7c311805d00c20ce401c803b106e181c55e48378056014c4fa829715ae576c473889b2ebe0c5c416c039007667ba387c1bd038a4252302c605005616dc50b4605897a283c02989d9062e01740308339001a031c4b78605140202cc7fb4605805616cc50b44ab80a600440098063095512f63028297105a284c02989d900761edc31d8a0906fe282c395869d0dda1ad44ff89ab05160c3cc25870f097a46fa302c297105a181402989d906fe1a74d2e89ab061e4742302c82d00a6276414b80390076188c3028a0906fe1a74d2e89ab061e67ba302c03900761812416c29700a600ec3db882d13e22aec399837f0d3a20dc4e7482d905a00ec3db88ad11fe673c54348ff915a014c14b837f0d3a23fc4f08149134923fe14b837f0d3a23fcce789ba91ff1cbc41b48ad852e0dfc397803b0f6e014c4d989dd14aa20debd5822727261fea416c03b006e5ba43db802b00a6017c02e80110026018403182570752137423a882d106e22b49e8483780c20a5c3a2837f1ed61a74311806100a6004412b86d1106e418c7a88662906f0184029801104ae3d4477c482d80c2014c008825709ba00ec3db82970072279c4f4916306fe1a744d24827ac16089c941882c90470f94a63480d80a668ec18b89a48fdf069c0d08f408f431ddc35183d686930a3c9a34335806e00d481942bb8e66557214bc7630056014c006801310461fbc2ec83350d361ddc14b82bb02da27d453383490d1e209c51a8a7f09721aec40684f7250a0a241458b1d0f412036b39880c904f1fbc01582bb14ce1a3c19a895d052e1cc402f805d0c4666649da809b113e699c4379793312e677a406c02b1596014c4fa8a7f08964adc3a4888d155a4ebc3e1c24f260d112e2e192b70eb2223431199e485770cd434d8777144a1d8c029800d00261afc2d985c509721be4d2e8e9505750a5e19a869b0eee208c015805313c22a5c3a286bf0b5e16cc22585b70b8a1bcc5428a6d15122604311873f0d760a5a19ac7ef10466614015805d002601840318335152e292454787450b66112c5368515151211cc32684f90c4a203490a846915090cd63f7802b00a60174030882713ea299c569895d106e274c19a83110f8520de0158827143e492cc4b8eb6904f1fbccc2805300c2018c3a285b3089619343ac857d106e209c89d89dc906f44ec52148278e8a112c35d8826889716cc02980110026018c362844a904f146c3a287ef330a0184031864d0eb220342be913b14be293cba38a588fdf208ccc2802b00a6017c02e806100c64f444f38a8714aa16cc53887ef156e13e4bc485b713111fbecc2802b00c2017c02e806327a216cc5388823150e014c4f3869b0b5e63bc2db85c5153a2624b3999bf08d22ac23e1c03500763a4a3d0c02b0dea3bc435f89d289571b143a5844b8b5e11c4a3743498056299c2268a9686371a446fa431988020a3cc6642e7844e1e84b05402b80a60174030802b06720b9ccc28a050d720fd41a4831706320a3c18d8a1f106610b4214844b09562822225ca0506320a3c1fa86b900a60174030802b0672)))) (q (q (ReplayFast.packedGroup 6 0x3dc29783090b2a58641ec86fb2a3a287c311863b03b25a7c37c866d0d065e7c12d9a0d060a105420e83c10e8a16cc2d785c70a9611dc1dc8a391486293e7bd91c5097e46f2521ca4314b229545278cb894b328cc5f34a55851629640598a551f6a050c6bf4a599aca050c8584a558d6a176c3cf4a4398b230cc5cc88dd18c128e65218a39149e0c3c62c8b99139e3182527cbaf1976273c65a4a39a3ba28e486684bf1e75292657f8b07139e2b72521ca3d148630dc8cb8c8294870c3c295957f198128f665c830f18b928e601f91dd0066479c243815927ae098c134916886f3074ca68837901de03d407b80e903a6287c51c841d08325e5c1e19277060a4b4cc4692ac947300340e98a1f06f203d407b805511261becb4f81992f3e683493b437994720de451e87450b961d6251ec1d31472106470694d29473074c96283b904121674817875c86f3003451c9a33074e05dc1bc8a3b8e361d7251cc1d300ae082250bc24f142d28ce8d891af09a63fc2518cf87055645f250fc6bf31611c86006872106aa0d4c14c9548942f4c1c995998a84bb0974a6f827b0ec1284ea1185a0941f1764399833f1199282e39187190e3e64a2504d411038a06f48534a0582b215742698e5e94031a4cce349ff8362651a4fdc731162d180630095cc93eb1ccc75142e7851a0b9a4f8c1732bbd12ae1a084aa93d700c4b6449e98d1e62624f3c73133e10aa632a82a893c71cec6ad49e18e5e64f24ddc67d137526ce34289b290830684420476d89f21db24efc7672989277634697a483cf0fc40f349db8d724a024ecc19331ad274e39899de939f1acccec49c98d1e66624d5c68f2c49150e39a89aa896f150c21c400382a6000a061c4b70185271e06999a6938b05c40b9876087ff0ffcace49c18e62617a4ded775252926ee3369462936f1a84b7149b38d524e3227fc6ad09fd26be39993e893570d04a9449a58e665ad21a5c69906952626345932c930306046ab412787e25ed2008c68930d9000e07f8126800312fc00187b1013e0004003801092ef0b04ba449738e92598243bc51d0ace254442d887692df43540df900e92d706d47e04965836643524a7c523129d2576291858d0aa9255e332866b09e9253e02580470b1a1d242bd40af895213ec05784d892874adcb1693b48c03003436192ad0e8e18ecb3e860125a524ae27984ef0d01247e1ee83e107760dea2b5c56b29cd246672d8dfd097e3b9a48ad3b91191244e006971c88db05cc23695de921f00b4737484181aa38da235c0d51b0d02de3dd8841016e001c23540a1897e028209bc27f06e62bdc09b4907959e1a8c4e348ad8ece0d34b3547ed8c1e1fb426a482d801a1c643ac975d050e52ba406c00d251e1bc491740c5818a1b34206945e8fdf1ab444d885b09f252423b6c4a90d5a1352362c2dd05b6466a306cff51fda0b6480045418e9268da29cc3ab1b82089c29c880f25065efcb0545399b821cccad644bda0ce069c7c3437f804200940ce42ad855a451c20f9136855b1094cce42a181ae0374792429782d6668a061c2a10186024212cc6230c4a1d643a38b4281731504381853880c720ac9d9879d11d64dc42d24061853e0c0a02fc2130481017600680f9251e354a029c6990c82180a01dd95f277e602201cc00d008e500201bc0d909a602e201ad1fb1f1a12fc8f9402b8e5a5074bf54013a9da50649764011806612fc2429468801f16cc238400d852e09640298039007600344ed800f13ce182430394cb0d3212f44d289eb27e618e441489e911361aa4156400f852e014c00689db068a003c009868d0e5652040c38912801f0a5c029800d07ca276a006c00f052e018c4d7837f0019003e006837f001a1b44031802b052e014c008806109ae095c20a85bd0b7e3be44de97c5136d0036029805d052e017c01b8035001e003430684150d8a25cc48f8209032a608a362c76d062e1b123b6c0630026096401d89c929965ea455b46c587ce004c14789770eda1dc2331c317231518362db802a80c70fb40318053054e6974187801300560a5c00880610cc628c439588b704ae1b1451c86af2ca2188cc1f860c8d8b0184029801104ae00ac14b84d7082a07c464b918a8cc7018c145830f0026014c00880610d8a1db430b8ab704ae0d24331476d84b2237c475928310760eb4214833d073a67ea362c28b00261a5412c86c52c1a1db41ce88df33f64a0c19e83ac8d8b004c34a870532f64ecc475877080c71b141f380628d8b00e401d86090d320c3c0098695052e28e435782ad344e2302031c01300c64e8401c803b0c0e188c30486990e0a65ec4148639275e221c5604063807200ec3038623061e1fbc009402b852e004c0158053007200ec4fa8a3d07ce018c4e9830f0d8a2af46ff860715a6188c3f7c6af055a5944460870532f9018e015825900be017401d806100c6532c9e886c580260a5c0158a3d00a65ea44fa429780560a5c5338259006e00e493b802b052e257400983cf13a6014c4fa98af0ffa239cabd433591ce1dc214bc259006e00e493b83cf052e0cd420884d7097b014cd1d880d13910cd614b8259006e00e493b83cf00a6017c02e806100c60cd448a830f121d0cd612c8037007249dc1e78297066a017c007814700ba08240068053018e00d40fd84bd134a68ec26b83b91e72) (q (ReplayFast.packedGroup 6 0x35420d6c693066a2af205cc9470ea202e40d7802d006206b4351869f136226ac4df41ad8bb600b4018802f0ef2131c4d8890d309206b428d8181135a258c1e885b71352274439a8739292d131e3bc9793249600c401784c7123a205448b44c7805a00c401981ad143a27e44d58735145e356c539868910da28dc42880530c82131415f9908835b00b40178187153e2aec0d641af817200b4018802f035e26e4bc9924b1406288c1a08931030e2a7cc3e41af8b520c2497a94670d46241c4df89b114ae225c44f923510a6131c4da85b32fa2274205cc86f1002213c34b80b9035e14f45468ab50b525bd42fa889f10a6240a2fac031006649442fa8a0d0c461d643b083711a7906be400869f25ea06ba427c02d0062291c52e85a9063a0abca3387fb14a6211452b480190de200452e831d005a00c401982af0ff621144358d4f14a61a7c53989230e6a2a7c4fe966314392006016803100661a5c4d59585109e2154435880114e61cd44e682af056a0c741468a3707a228324e6c02d00624a4c6ab8ab490df02e418481af006200cc437851b12fe294c39886910bee509cc3f497f92024aac56588930e6e2904532894187e24f8a437c697005a00ccac299cd1099108e3619716835f00b40188033005e291c49886972b0a213442a92350fb220040d79883055e108c4bf93550b6e2a5205cc595017221bc54685c331dd21be523853d8d2e00b40188033063a0abc9a19584817315f40188033005e02e439886910bee227c437851b0a7902e64e6857d006200cc0178a53017225044f7c86b251127362be802d006200cc01794670b9e02e443688510ffa0abc1868d33063a240e016803314ba21e634b95848ea3251c4818a610afa16542c78a91154e1cfc3a88acf13e227342e48a1115722b2c34c889314ee2b5423492f710f223dc32086f32aea1b0c4f74a118b2a2a4401880330e621a442fb9427154927c64a3890313e227cc531832d0b921bea4f9c513065e1bea4f8c9030b3a218c53b85951522163c55385190afa188c3258a9d13e623bcb4f86bf15a9218e34e88a9153a28d23a8c5951522163c55385190afa251c0198e5b006200bc57b89cd10c623d44798c9310d6353c29e8ab90e6a2844a8d823b0ea2413474f89f090c7251c4318b1714ed218e4a3858f154e1cfc2ca8a910b3616742be84cf08d211dc5688aa510d2218c97b4ad1952200cc72d80310e621cd455c8a112a3608ec3a88ad11d2e577a57bca91154e251c39f8d8714ee11a456087fb27764bda560c31d005a00c41574a61928e00b40188af70b662b5464b89cd14c22b3c18e9395158223d2530cacb15721a44016803314c1361e01680330d1629865308d87109a56126c3d235162d325e57b8d8715ee16cc56a8947192e2b3c358802d00664c9447a885114c21a24ac24a578d0a295a64bc5b315aa1ac439c869d159628d48fa8ab90c460c9c4f783f50f16325c47a4d878b5a2a9a6adc02d00665614a3f8a729aaf0c741574d4f8e6257ea58bc5b3272a2b5257bca7715ee2c5c5538d4f28122b546a9c7450eb1353e4788cbba66e613a58bcaf710b9131e016803309521a2427c84c695ef251c53b8623162e2ae465d899715ee325c47a94a90b5e2b5264bc0310066324c64b4cbb962e2ae43118a77128e32ec44b923510e2236455387410b7a443456a4cbb8c4600c40198c978bea1a3c5304205840a081c0384b178c46190458b8ace98c323649959408962f29dc4a38b17132e31842db8ad498c3251c53b8b17132e0fc4ad084690b622a9a58bc6b3005a2c5c56a97d111ea214444d9181139a1a842588a610d1213e4c4a4b178b5e2bde4e78aa691bb0fbc18b88dc93e71ac423489f295af050c9ac929095a76584bbe4ad1806200cc017904b0bfa41b2565c64105f12b263208a5c95874eec28c8ac331492b161ce876095870e342b34a17880e285a55ec02d00665612552c033005e15f42c7853d0a322a9a40ac3411029295e01880330c4a17d24c6c89b24bd251e4c68946902b146c39a987f102a0d824e1c03100661ccc2fb498d805a00bc4c686550ca6270c5a18187035a1f449b592832531270e4c68aa513861a5c52b4aa5954a492c5614abb8fa6146c435987e953f1c14381802d005e061c0d696a70fa126360168033005e26340d68abb0fa929ce28d987e931b06044c68a9f14e62af42df8ac8957b00b40198abd30852b063fe82ae953f2a7c564873d005a00cc1f89953157b2aec47a4a9f8302263455e984f0b7a2a7a55ec02d0066223455dc8512b0a295a55bc77125d6613a556c6a105320f3cc0a823b30092206346861711022ab2558d687050a297a552c02d0066295c3498aa4866b214419a4aad806200cc39585f6954b12b43b893230995078e39f84690d6612c428e937f09a9003600681e295430034d324a9d801a68ca449c00d11252a5e0069548951f003495c4a89801a5dba543c00d251d2a1600694b294ff0034a584a79801a550253ac00d294114a6006852894e300346df4a6d801a4cc2533c00d20a1298e006903894bf00349fd4a59801a3c6a462c00d118923be00688ee896b003425a4a55801a4b32521c00d258100a6006802880e300340384a398ece06621bcc6b913c507660e983e303ee05f41bc975925e239640b797f100d2019c02a80d101d2) (ReplayFast.packedGroup 6 0x86610c825a827b04f44a481b303723f4a63cc18717c131b64fb8be498bf06041bc48a18b521654450475181361d42629c1a5034640da622c48b0b1130e6075807097431aaccaa43578882588472d83568daf026c345828d095a61440c3888d112221443fe93b3099260a436b982e84f7012413d807088670cfc21945438682146c0c396a70a8505e60c397cf02f12c5ec38969302761d1c69f48278682209a582c6af0d5a1aa46624af78a3a146c63b4ad18e621cd468a4a4d949a44e2567c79d2ab52b262ae87ce913b0aec44e9250957b2e5c0c08afa957743ec88a86db22392ae62349a168a73341c63f85391a850e06336866507012ad6203840917552a9e0c39918954b1cf41ca4a778e8e18e4b1f4a538e660d0434793b5089a225cb1592830cc20eb2511c6bf0df128362f684892b4527d62cf84ad0b422ce40c08bd491570bec9f886808cc704944fa458b8d624ce20a3c14714a6323a0a3c8ab0cc6314c2c583b90ef6288c62288ab0cc6314c2c583b9028e32442d48c79141a56ba511c58b02fa2c145118c7918be295cc074a239156198c629858b07725bd22c5cb0514a6323c3318c530b16552c622458b94a6323c2c58c790a36051c648873d144654cc2ed880f191648d4be888811919162e5298c8f0cc6314c455814719220c242d48c8d0d56162c5d0840d18720c5c91c8c4514c30d341e897528b172c140d88a53191e051c64881fb0302162caa68c8094a7317c0a38c910cc6314c455869314a62e842068c3910164d72529c1471922233e98c95228cc7198c6478147119e3242526da1520c1233e4678b04948f4d8c8644973a93e222a455c14719220fc44558c8d12e6291c1f091da948f22ac5308c8c92e7291c0a38c9107e20d343b38a6112e616ac90249739dde051c6488a61191e25cc6408c5f26324dd2523c14719220fc46298a4d24f922ae0a38c9107e21cf498b88f10f3222acaff8c8e9157051c648873d07e24c5c479814719220fc4776873d0cc6314cc928c45067e527c63c85a92409198e0a38c9114ee294a0a3c5af1902051c61c85b70b662e844558c6c828f16dc5d085b318da051c645824f0e825f7455241478b660b5c9de8a47082a051c3314a47a77a0b5c9d385b3277a10445d092d30e96178416b876518da051c0598a471ff60e7c622834d06f611b43ae4a47819e033400f806704ad198e5d08c6d01660b5c26e8663191a0ccc18b91ab1fee0e2406780cd216e0074b23414787da1d145238411174231b405982d70eca051c64585e1154e13746468333062e0a5c85b8ff72876033487d80e9036644ca553cba10eca09e412b8297003e033c7e18143154b16bc640466385ae137464683330cc5051e16b860b049e537c7f7943b019e033487a801d00ca03a40a39129036642ba54fc51d34412a4627c978891571b2c28e84b10e8a5e9c9a783e318a606341a281430e86169c75e88aa951b1cb494d48cf830e2a34415879d18be1a4ccab8703119d2a361fe94ea94ef2c140c38309191a29cec7297d094c328945268c53160a0f44622830918be31e452ed2b714af54ec4454a4d949a16dc648830914a7317c63c8a1d160929365d0869b160a06341f48a4d25ea31e2526ca1318bd291e16b8f01191a0cccd214a418e5239142a94a37ae9e684a517d5fd2acd288e39a94e0941b0f44af4817d2f5e5eec5064a1d830e0fac509c51b007528461fb9a230302681c3e84a0d9872317cc07879d11ee4d722c5c58f0e92148c2c585a928425154a8e855332ee15ea501c065075123361f7833f0a3a050c466881b2aed0f1e1aa8191078d280612b827904f61d6a4fec6ab051a0c741f596ef120e56f445f9836824f0fc439e8345024e5e1c43749f9851a56d24f9c281050e0dea287c50f065602fc4ab86f8864b02fc192995093e30d0449d49d18d621aac66e49cd86de08f24dfc3712ce126e60f8951c936b0564240855d0b0d26c61f892373085195e32c8657321d1ed6b9084bf0f6926b6146996d10520ec24d5c5df0e5126a6d0c812530e925fe37f87091425258e3b8876f0c9e1bfc9c049479286524c89d491d8d42180a24fc7470c721d6a0bcc1871239017631d91f12ce6621c3ad8759093e05e402e49318c724c4a491c18724dd165e3a3863d0b2d247647b882b24ad245e38883ae921b1d1c8c8863b08c61d642be856084ef1d1c31d91f104ee3daa2a1c869101e1cd409285432c2214ea483c28d0d560c74c7897de9207616c9764901895a595ca1248818d363bacc7744cdadfe4ac213bc28504ee38f21ffc4cd051e1a1c35783170ee2239c46f88eb1012226c458928310760b94171945b300222ec1ff842d08520364268826729ed213e34b87fd10a2026c94341ad815202ac00e956e817306b405c41af8e92163c95541ad928e213c0d781ad1102294a438c6b1264906be0d68ac9035e06b4aac8a650e721ac49c041af835a291c52e89010a3606bc029864112fe26c44f9823914c5213e343884f10df237c3b8484f928e48d442781ad10de5564be88a6490df21c40d686231dc2299443785af149921be2d988d9148121b62ca88558e8a1d72427c1ad148e1cb45399489327120561d292d4900303cc28a47519e7a3e7c2ae8f968beb126428a453d87d649943c244c789f2280219ac623139d06be3968a732912))) (q (ReplayFast.packedGroup 6 0x48b24c2c9851d4a06d40d98fbaa03f473c36d8f132be248b2776ceed1fca3f540dc9090a03b170c2e485cb0b6616dc80b94e712c94066a73813ca02f48947a49013b1ce457a7f2c1b503663f0a66eccdd1fca06d40d98fb49fcb3f640df909492cb25948af4fb1a16a5fdc87c4f39a1423f940df90e88f67433c83b87b31f353cce79c90fa92cb259488d4e25a22641d40d0915492d7455c83b81a12229252621291d8827b3ccc09e896b12911b16712915e8c1b1b143068fb123713fcec4f83dc9fe341740d090fa9f3341d47cc81a522253fae95f91329fbf42940e28fe69f9b450c85081c121d13dce8958f7320ad3f2e3128b069ee7069c7b94fc7869a665a7dccf85034644027d9c03f21953d2657384f915c938b60d081a71e910f1eb1883c71c591ef633c87bc9f630b848c34f6d82e65712799c13d211d38967f5902b03463cca6f7c687156d37ae7b68df11c4a37ac0d08dee9e773cec0d390188d8b1b143064fa9834e3e527d3d2cb31560f6a169c6670cf20b4a236c46d28713e96085819c9ebb19aca7942d18cca0b4224ac49508ed033e0d28f5c8117022c0674f978bb2176c6ee4f91896a13d27bcc18d0a613dd633598849ecb1a1cb2595da9ec71a7c9a94ef19ec603847784f639de2039406e8f5c90f70f0439447b590f61ed27aac1c121c13d4e071803f02aa5cfcb994ea59f9a06e48444b93862e2e4a020c03f00811ed675287b51f8a07148404f45876e1ca27a1d727004e0844b814041808601048554f29807e3ca27a0c03d1f813cf68998ff7037242da79cd133036642da79bca092006451c0dc90c89df317b42bc4eb79df23ada794c03d1f653c8e01796ba8bf7037c0718f6285870b0c2fd4ee19fd23d8c03a8ee09873011461c4f1b81a23bbc02280709df33be40da81b31f493be680a81bf1f5121ee3da887b037a06ec7d84ef39de6489c24192169de7123423f92209de33bc406d80e31ef13bc67aa80df225d3bbe7778ef101be03647904ef19eba034c7f24eef81b6038c06a8f229ddb43bc7f481bf214d3bae80481b9219d09f613e828306f53b867b190410f66429a410c821112110d624e84350c5218e42394ecf8c2e1cacad440bf817e03ea765d11522ae06cc86745f98bf21a9274bc15b1d2d3ade7d3901d0372404a753c1b921193a8e10c92ad06f904b60ad92d90259161601f85849d3f435c0dc90109d2f057c0a990a29d2705540b19016934f0c7418b89a69c6b010c71a446d86da11b273bce77235209a48bb4e7784d609bc8b74e6fa326098c8d54e458ae2282a716d50700512b5e39d8ad6898b024c2624d5b8136561258ac8f1030228c699b85a093833d0c716487ba10e438c0dc8fca8f6b1ed40e181b703823eca3dacea5036a06cc7dc40098346068479a40058c2614d400280090f691ece3d9809c875316dc2e387450ec663bc3bb94670ef61994333866d0d465e9c2d785cd0b96356c3ae875902ea0a1c10497f12b120344074970d34aa1ca425b83a907a20dc420a83052cb621dc91298e921aa403c9148a05243d21de9128fa1097e4842439cff709a6470a000c4850001207e51891b48c435e4c310869b0eee1de41b2871b2d6d18861a8862116122dbc5aa8643a7e620ac3ce92b68c431c6cb7a83651a8d0dae5b0888716290d461a68621168e391438d833d06a25e4c59c8b4915f61cf43218b450612289459e836506d6207a321cb390e364c5c35588f51136497c31187590b2a50dc59e4351869a16cc59d8621168e2ce41a88b4509f2190c5a08873167a5bd41b2886c90e71c6c4a34643869a18845a3871b25260d943ae849f0afa163c5a181e3167d0d461a68621168e2ce449083510e363c0435f85b70b5e1a6cc7783090b86171c2e2814f082a1de459e86f30df20ca4195836d06ca27ec0bd86431681207e3ae80530afa2d0428d89c08c430d343108b491c8a207c46f923526c9207e1a6957b167118861a686210b662cea310ce6f069a39141a8871b067a21dc58884130d9616bc571814f167e1d0c0a1851d10e6159c231887b08d22d145a186870d5a1884a45824705fa188c9c88fc3103e134cb24487b8e8614740a188731cee24345a148738e360cf4439887b266e20844128397167a0e746a34e778a3a11a42b38873266e505c59c4877869e0d3443b42e9849e11a4174487785ae16dc2d78ae3167e02cc3a1814310ee118c234947b168539be1a68e45069e0d4472f8b11277a16bc2db8b4304be053c59f8ae3049e050c8544e5f8d965e9a722c3e5313a0d341f28e450e360fc4bb48b4895bf052c0fa43f987f60fe456f4e4587ca0d341f78ae29c7b1474a22984e9c6f0c7461a4e158d12226c42884c332fe1b72703c7352b0501763a3805c833706340cd4dff82ea03dc4894dfd8d92557a174c0b30d764e44174881f0cc266aa109c213047937de24587ce8cef19dc33784f4811b021c04683069beb00bcae54dbf8bfa5db4acd411b8096125c08d4d8782225f026add5ed2cb1355e2ae80ff0a99258ea4d88df12c53546d0793449a9f586c36d8c609a7f1b24bff4a4994922c0a66ecfc721ba06e48414cc589f266da64bcdcd0f363612453c2272546229c6a04c91a9aa4974c294b17ab2a2c5a647c7310e6a2cba646d02321c6069c7a24c8b8c7229dca4792750d8e19a2640c62330d1) (q (ReplayFast.packedGroup 6 0x106a0e1d0ef1fd2070c8a3508da11a06dc0d990c4a11b44140dd908c9fbf448c8f34f619ec23f7cc6146098d421822241c48f090648620b2c15902ca425a0a4c14917210ade08282b6a2d712c4b2e51698aba02da8b3c629311a4c0a89fc7190aa50fe61fc913f1621458e8b1950f1855458e1fe840917c1455e396872b0e5e340a0a4c14916e5421e34a90868817455c5f1840b1961455e20199eaa2ab1aac3f545a78d56645c2d3514396022cacbd68b6ea27f0fd41f98af4a27b42948a7855d22b144de1a098c6a25f1aacc8c512b97b22f742268bd493f31a1c35589f8846b08d40295123a3c2157485f51218d2a27e229fd47f0a7d426e1d3909aa23b1c643ac5115953a1d6240ac815288528361368a0ca22708cccfc510d8ce2512a266c0f309992226258888932a54406c0a81eb296943d634e935aa1e319ac33986f89e773cec85250e18d7e5f220e2c1c3038a423a86ec4830912482214ec6c3053a1bd27b0cf61037606e48004f61a18e06f47e040dda1ba44c406e8f60a1bb038406d8f7aa1af005c00a8045008e065c6f5885f1215433647687b4a1970fdc860d23f278e19644788788a1774eccba850b38a364fd2858d21f2bea4692481c187120542be194832b00e142ae196832f00e142a61f583f51759428e22087b692831cf44a050a18d6240ea84fc18700c6618a84dc3a500e1425699d92730edd26c61cf89b0a1174bf4c215089b39e2f9c4f38bec82932c3459b8b5902922e12843c68d028d420eac48fa0904f1a444135075a7120bba7a2c5451e8a0f6a7f1c68727050bb617682f70d013f3e34397612bfd0b7635586a9184d0b6689082d905ba3fba7dfcfbf1f9e07040e18fc29f9f3f540e290909f7f400c86481bf22113ef67df905c9197232c7f1909f037e439a465c8cb1f9e06e484548cb836a06cc7de44af834212ba05bc8cb016e1f32228c62f08a126464d09825132141cea8e98cea0db0444ab65061a40a43540e2900e8e431c94390400181be00021a7d4df069d402638b900883370ff40cd4ecf8d1a3b3a7f8c16318890b0e37682c280bb1a6c02e450f8d86143a4fec68913f9180602486009d2703bc7f847bd8cde1ef20adc15b1d2536fe34d992a939b0a046df464784fe273211cc647047141663579504886f177c21b5057805e53323cfc6bb0f3d1fb635987ec921f036c4874fd98e5e554a45ac3ed11693ed689490af03723fba387d0b30e1e3ed40dd8fd89d4f3a9c8fe505183463812825ce952f95410e1a38198a0771ce43f55039a77e49ba2a7c3f30a9d3ece1f499a89f2b010c7d94421a0e6443c0d28f94855b0ab421091ba868f1d9c1a34ff581aa03847fa4fa99f5241ca61bd317263a4c9a1bbc317063a30da1a7d5cd04be0d3c1bb50278782106211cc2391239407eafb86e29f973f2c0a34f259f5a3c940d28fd2a033457c7d081a322353fc6b5995e69f473fc48994f4982024242304c2350c1112f625e914080134bfc0048f4920593cbe012845a8f431e841ed4e2d8d0e1a245ab44af834e12ba219c72f086511b688d907d034a3e82067c0cf204e38b487440cf819e38b40d18f2e819f033c81d4081810211b40b985952b893afe86091409d3f009c96d4a018c525c2c27a494d9d3e458243dcfa322c2069c83f44a38b6e06620f1d0b7037646ea08bc78d10f5020623685b7033202043ab84a2810316dc0f185c30b921d142368765022e534c04097cb032e5b74ae844a388da17242e181e32b8603c4752411781021d94cd283b9022e065cbd381190cde571c75241e38b6e11b40cc84a30eae413c2db846d0b96170c4a6979f0e8a2804c1f85b326666084a1d859d0b925bcc3b2857d0da25dc40f18ea505063cdc3c783c106664aec78982b8929b16dc23685950e8a1d941dc83bb2f4e19bca9644a388da5bcc2e585c90b6e16cc25186cb2876170c3c7859d0b2a67b479b8ebe89475e9c2ca85cb0b6e1d1423687650da21d6c0cc894d094659fa4a6d5d11299405e06a80db1e4d4026b3b875a9fa3007c0f64f3d862e3cf24a6c3c1129a571a7dfc1a71ef90ba620282e89dd73bac8ab4f9ba2ae3e6c0d390768f6740247cd80750f653d3e0d091029c1f1cb49544421a26610848d5485f90be383a7a4c1a71e9d3ce686b90b70db6433a753c6db240d0e0e86490af070642ea712cf391c4a06d47534e259fa206cc7df446d8b86172491285cb0b6616dc2e485c308da3afc7128f49206240627a4c765203e259275fcf492449389623685c30b6e16cc2e5857d277a078c8af94e7203911b623685cb0b2a1d942e485c30e8a16747128fb9109616dc2d99017027a4f9481c901e9c4b3afc71250178e8a1d9480b8f132bbd40e600e96e0a06f1e3c34050339fea42d40df90f892df25bc88d503185ea4de27dccfb9227d40be7f58abb03663b2c79986db21ad40ae80e90ef214e07048a350239efa3e8c36d8f9aa03b407488481bb212140760db94769f77417483f86db20ed336e0da900283c72b9c7a48aeb03c62bba236d01d0b86336c36881730e8a1d9423684a306e2512a66dc5c9203a16dc2ca85b30b96336a75fcf072bbd336e0b387450eca05cc368813b026a4e64aef83751f76007433386790cde5d34d2b8cdb0192029c1828eed10ee0b3c5d78b9906223afa7ddc3710eb53a9691291cf0db6) (ReplayFast.packedGroup 6 0x197c6838d1b19fe1b0c512805d31120f5c68c888d190259f232fc5430a3a0d048a7851d1b3a37148d8818709621b0c512805d111a1d541eb8dc310b60f8c35999028a87197c6a885431a1a33ec361805d07d6146cd238d0a8a8734dc39a83411aca061c2a183eb0e6e611232fcd511b2e05e625883eb02f1185630a865f226f369c6de8d111a6f146c89b465f8a3a34dc32f91a9a4fa62228a7d1370cbd14fe226853f13d144de39a8341030e44dcc44465f99fe35bc0c3854306821cd432f91ae9a6f14746838341030e5efc3aa46158d5634dc30a51378a86197e39b865e8c2b0fac6a88d9719f6359430a93bf30a1425e16f914f226d17d62ca961f096e15541b6813106e2152c3b0874734aa17d484b96cb0bad453e13d96f525ea19b433285a914365084b7683090ec61654b0f84b70aaa0db409883710a961d843a3962134aa0dfc05590972d96406269bc1871a6d44de16f8cbd8b52276e3d096f48db313e470a427b84f61b644ed8cc9199e62240c3888d111622443fe88110fb24ecc4d48ca32f2630f4c328cbc93b7276c89b9a0f104944de1f591a893b732fc92e8cca8db309ec4ed86d930c244da36ccd9d0db236f24edc27b08020a3c4ed890313b61004147953124c9276e200828f229e49cc6b884a9030e276c9e25273880254c2932d85d1ac9453e200914f1b2d496670a888ca413652c9a19320a35354c466051a598ea62bc6b7516d8bb2678289bc28f1ade36140c3851d096244da13dc3090b521d8c97a859528ce46ac3bd86670d46587c1998417096e1554b33836d02620dc42a587610e8e1274d2a827b2c420dfc8b69639030e43e28b6c3eb2191440e3558fa58e7650da01dc18700753e0e8a08f870346440a526d1391f0629340d18fa521fd00ee1f2803a84a7094c31f97fca29f061c1bc42df8b6a0b7a6b0c3e5030e453a4b1d09b0eb913460b595ee86331cec28e896285bf16dc26882df063235849428dd89ac335849398d4a9fd711a42ed851d2806685c904888d015a0a249d791a5061535860c38d511b4a1adc69bc4b1341e4a5c7f543198d86427c8458d4d1a72613c446879d10a223a430b8d550d3219043db86f3088234b427b976a85bf0b7c18c8d611a6e32c46a588bb8a3a1cec20393e286330b7c18c8ce51bb236dc36cd1b1030e22449d988ba8633061c36c8da519aa12c44ed83188db31cec92e927b198d18d698382e112a10b7e26886d1213e1b646598d4d1a721aec258984f111a1e7442d93af11d2185c6aa87b70cd246445a185db08d22364983895109aa099c16f80b1311e18d236cd09f0db2425469846d9a13e678cd188ca707ea18ae97e93748acb061c92c40bd89ba094c2ee8f2b0b3a298c47790af017a45b22b0d84f049e3ad2268c5b709a113fe27c80110dba110431186250aea373227ec4690d661cfc2ed851d096246c4446888b10b64ebc9dd84db09aa13fc46c85610ace1b6427e862b27fe569cc5987b9052602d21c6c51908d21cfc47388e5275e4eecc5288d9260e0e34311942b0ac93d0e3588a2e89a313447a18d4d1bb2375c921928330f53d0e7a18da50d6e352c1fe873d23521e2a7a1cf43212a368a8cfc639233e523a7a1c6871e864cf46984f4387fa1cf40c392648a7b1cdc29e44d189a23d0c942cdb71ac24a068d8927d91224eccc3d5279a5060f9cc5194da9e873d0c69c8def1abd427e0c3929f30f53d0e28e909e89a33d0c26892739ab234da268c4d11b664976d0791b089a31cec355878311e24cdc9a242e587d6226c404828f062e516ccb784d105c93d0e92e8f430d56202c9924f439e8634d2932c6870d564c5ca4688f10e0a5a3a92ec3eb0e76061ca84525789f2033a923d429309d490e46f95fe9e871cec35b9380893f1d1ca4786392fea127c2ee866904fe3d0a91fc8c33001245e48b9854a433147490c9402a46f1d0c12783ed27624c1a913c39f2f3948861cf8fd887ff0f9c1ff52198f3a63f232ec72f0ee653ec46f865d3069485eb418760a42b66d4b079320a42749fc9aa520989624c04c2752078a3a176ca7d51d58e5e14c28e8c64100a63f343b051c58eba1d6414390492cf63f840ba81f5109600223f7c6890fdd46e623487eca36f532c2a89404a363061c97751af8a3a655a8d5c7a10ef546a692e987a9fa71c5c7e951a5848e4c1a8cfc6690ae9465e3469196a33b1d1cb0e51978e5652328a7c51d00753ea67d4914ea3170a7cca4513787ce4f12432c735226d18d6246863510ca1422735ce6b1d054626b638e78a2fb1b0c833c3272f913d3e8338f4f2281442e8859132a2ef0f4cac949a9868226a40e5502387a657627f5c3eb2d221e227acd57531da62ba796d09b07c132363ce88e92bfd314e6468c531eb2068479644ab87ce12aa55dcabb1fd6068c8114a858e4e2a1205dd2e5017519ae33586730de545ce38d875aa2e31c643ad50c9a192475c1c4919ca2db15cc9bd503db45e65d2405c68710153a9e75391ba84df056c74b903c84cb0994137918aa02f405c0698fe88aaf1c8c2ab8e5aa2470fb41f28bac950b2a141e6508db31e1552296c1190a593f4e392872314813f3613f823c850b5fa4a1882850ebd07168468fcc8383070480090c7037e441a0e0c1c51fa607047e0510589325fe2862c7192eba1d643789430a12f127413d42ed85da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac99c84ad1ad9025e02882df0162025c6ec851d04920acca0a8d948567147444593bb111a4ebc6728db70e861f0c4868de4849310dc04bd94d012e369466a83f50492321c15986971b050926258981502fa25042d187090f3a23dcaba4097b29a68c4ca68097296a60541f181a982fa278a058c0510352376467284371b6e613c44588111a3a131c6db852f309e222c9dd888d275e216c28e8ad915aa16547958de50e7e11a446c93071c7a25442b3848f049202c40ac93d6886f36dc6728dd9309e223444d84371b29131ea998dc6886f4dcc6f341a980a206a4175cda51202343a159c28b09620acc384870d248a654a159c4b128064f8c4468707268106a6028994d34621cec28e8cc72aea23c499b94151ad9025e4f48c7280a30b7c175800d081a10dc1a694b511c6064c26380511b4e322404b8dd70566185c0d48dcc85670d344718da702fa12c4a7c88de812f1ab418e8fcf09f23612028c34d11c6064c0be840d296a0034028984f0f3a23a430b80970d86103400681a9028e2afc34a80bd15be377204bc40d296a57fc9e08c9880a329f45408c7500a236d404b879d11d2185c6d681a98d3232f43db40978a3a342a028c6950a3a0c749e088e711be23a447587fd11364dac3eb883b16366024330865913120acc8c086e304da025c2468051040206a40ae8430898f0b7c18c9095069a238c0be840d296a31ac9e088df26d648d4be8884f14de02f49ca8da0886f0b7c175840d0b060a7c26384ff313e0f840be8193288258c419e85dd1a22369c5578c890052498c1cf88e713c221446e684371b0a4c846eb45dda8820cf428e865d309e1e7447485dd0e86194232ec51d19fe31d434a862b8e86197227fc2df05d6131c3158da71a221034006876709fe375c36cd9672cfa0c9c9e497a30c82212c96e8f7489ff1cbcaed88e711ca214444d881109fd18ae206862b309e1e74474888d10b612c436c99032cfa193c359863b2a5e346236cd84f0f3a23a469c99fd2a5e1a1c6c9462b99fe34dc6da868719fe1cbc20686d902fa238cc49871b189e16548e245dda782312a263c2df05d6131c1f0840d07e2476a263d09505be103418c8cfb29fe239446f881d246a0fc4d158569048e659c6d142eb85be131c3158d550bba322417589b119ad177669a984f0f3a23a42ee93c11879177669a984f0f3a23a444693af02da320430b81470f8632542ee8747291e6314a5e4d55a2020b7a69acda71a6a31d49e08da71a6a239c66487fd234935361f686b52a3134d628e8aad302a36b40be861711be4dac685d8091add18ae18c90950c553206258869524c2342c381888d280518ae660862b133e31aa263cd35098e32046888cd70e5e3534cfe8d849a9b2394408881d2a6636f42ca8f2b1ba6176c6a683ed067e0e7cc084d4d8e120fb48934c819a9a328c67f984f111a1e749d788e90c2e345467f87b70cd246446404d4da43234de69b99fd1add34de472872f0a3a313c2ca833f1e5661046d844c79a6a34dc6888da719ae131c6eb4d379a6e33fc69ccdef1a3534de90c8cc9244e36d269ac319212a33ec660872f0e7a563245cc6b9080e0cfca88992c8c6b11a431a465191d21cbca9786511171342e9308701268132f6c0d936c9977335c6c298af191132063e18d18989f33fc6ce8d6f024a1a4c19f922095bf1acc7f5436d86da5052509cda50a3a16843ce88f7308527a628e994d198e4c941fa828b061e23d447888f90ffa4cdc41d842d0b3e194c15981a3323126c63fe98af1b09267e39e9a288c574254a5a8aad07c610343158cc11b3e1ae439e9196920312c41cf833f308626c447988f110224cdc2cf870306be0684d0144ffab5a361410e86870d5a13e427f80111eca374c2f69a3d1b99131e39784c71b0922963649738909f45e46d14817815202acaaa801d00ca2b7a36cc51d156e52944808d6e8a97049479a437f8e7645521b6d8bf315d0b7e2da805d8b6e017416f836d06fe152c69c8d5f1a9a350c28c84b1104a2234445886b10a2289469686d91aaa1edc0298441043a381c4278ce72f26315a36cc44d206a381c62b83d519cd152e1bf836d00ba152a32fd573133d152e2a58d311a7617d628d89408a97152ccdc851d0e7634d468f941511161e749dd88f7121a4e545a1437f86da01741bf82de8a9712c42568d1e86ff0dfc69c8d2d1a9a350c27c8825111a214442d801113d21db422085f51aa90dfe2a5837e8beb11a4a41945c8a971aac25893391a76348c41287eb111a1cdc36c89471a890dfe3558d311d9a347a1b6c05d05be0c241b68d5f1a921cec18485a90ec64bd465e94670ef61994333866d0d4634a42fa8c551eb232ba1b6c2df00ba197c18485a90ec64bd42ca8cbd28ce1dec33286670cda587c2fa84b70aaa0db41b896670a961d843a386232c422d0cd2a802106fe5ab40fb87551a9a49b4655475591b232ec452465f861216a43b18d391a621cec97a8cbd28ce1dec33286670cda1a8c68f85f5189e3d64653405d8b6e017213dc817315d017616f909704f60174bc9865f235236f463f81870962147414697bf2789197e6ce8d6f18ea061c14683452f1518566de8c7f1af61474662427b82f209ec1f58d511aca061c509427b9aa2365a02ec27b0c2a01722a1c89127661f644458811135101762a191370a86) (ReplayFast.packedGroup 6 0xbc019907093c31d249ea49d5871e464a4d8ce2b07891b662b986d8924b3d1c81281a721cd1c1e383892492e71d24bae857a92a319b49ec48d3a232068c7cf46298af618a42a948b9a7ce15ea42cc0f3300d213e9ef8506907b148c2bd426f8ece63220adc15b04dd182615e82c90d0112d630484b48db30a5436c82ce902f5a0c13b85148fff1a8cbe5426f9d2e09bc0ac90148e0f1c1c79881a320511c1e0d381a11e951b66ab092e3060105960b181648d9f1b3c8e4826323411b3e133827123091416245850527be38fa32cc65923a500f601f803d1f6d19ae1f8873d14f6382a32ed6d71cf1196685e8389232900362d8800c8ca33eac0d08fc88c2b58c4af2400d8b6e003213bc067140509260b79438801b014400696f505be16d492592930492289413b4249801a5bd494985b505be492c3b18a250ef209243338b170cba1942058c7410d6a02c22eec7ff24650afe02982bf2e2d169e83c9159034e3e722c5c9731049160620090bb32f515fe4bf951e8a7f1a64bc644c7898e404a27dd7cb2b12205a24fd6c308d9003616f80510b6a003427d849e8a6714742d344fb8612519c92588a1088214cc29f857f1ab213ec67692151a1913eebd689411b961c4427d457f8afe368cbd68cfa8aff15fc5d08ecd19d115fe28e873b2f5a35ac2ee8daa8a7f14fc2bf8901188515fe35b8ecd120230fa29fcc7118d63bd462c45338a6614fc2bf87110a3a344427d8dcc8aff15fc2c08d1b198a33da2c0c733044e4c34928457f9b1633146ef453f9b5a33fc6d385d90e6614743a186fc8a6731d46448c4b028e12c428e87430a66643227dc39f1139127e028800d05be16d4124ca1b28ce492c3b398ef162e09dc32884b128ce127c1248825111a21446ac84fb31b233b227dd321206a372a124c6b709624ce4124449f95ee500c3ce88f7093e41f4a0481251885127e63e991518ed09de29f8dad19fe35bc63a879b1b3909266dd92151ae1003602887750b520b7c2da924b093e09dc05c84fb04921adc258857f001a2094446879d10a223dc2c08d59272a35fa2c0c09b0d2e40d426584410f6e4ce49ca8dc8801b0b7c02885a9049200346ac8d70801b0b7c02885a9049212c40d8809b1ab236e46808739086e332c006840d26da1b0c91898f507e225049aa8f890a4223cc23285c3103a3e2c3e795768aff2bdc4a0454b9c0e274c22087b7028d09262a5857f0a3616046b28ce91ad2092465a800d26da129c52b859e849333a439a851b04911606256858119f636843cd84371b3e33042ef86ce8b031a5c04d84ad256e22344289035099611043db858b1b5115fe67c8d971ac61cec28e8f59336e505465f84f7111a00349b6866b1926188c32095271b31152e62c8c6b204231ba27dc6d10db213ec2c0851b0cb212c434b854b1a22346435984370afe328a2a5c79b0a9618546e64581896235ec6de8dc30d2e1acc21b8ccf0aff10343618fea89f712c46258c8913aa31fc6338c950e6a0494c2784690d66223444590b310b64ebc435857f0b02135446c930713a613ec13395a28db305b467f8d6f18ea36746d8879b095a10dc6d68cc90d9f1edc320936d220a19aa30ac7b700a6110410e89ef1c0d127e3ba85a924961d9c27f849f0c2a197632e94f11281197625886b72672197490a97ad19d9197662e8c4318ee13e409285c520ed185632e86151b3633f452e8d6a8c2b1aac18e86cf0c2a35946749919024a05f482e85c73006002230ac31d06fe026c67d81250c29194632e86511b3633f46b5879b1b551946355831d0d9e1b6467486511acd1b661bf8d9f0f3633ea367cd971d9a358a32ecc7118b231a41bf8c6a8ca368fc092940f20b9185682e98031e69127e3b384ff093e194430a851b0cb2331468d854b1bad19666c2854b19ed185630a8dc48ca3312c6448c7f0a97295cc27453fab22185428d853f0a96613c4458cc5102254cc67b454b992e344229fcad1189632246338147024a13e429f449f82da1d9c67f8d6f18ea3674092879b013661246d6817d0a96562440b98ad081a127c36745dd844e14cc94444ff827604e4b499009004a008cbf08b16898f02a4cca80aa88cf44c487c81a31ef50cde286869b0d82656419b86f284f71a5c145827a88a716a4aec44378d2e176c14586b504f50bae1fa9a1a84931cec45c40bdb2ca67f2028c5b500a102c612783ed067e0e7cbe340978e8614ca028c5b705be014404b840d01620924a5a8c9b05d636543618dd91b6e2b6c34b8adf017a3792175cdd90a3a36dca5a8c9b1bce33146ca4249881a00341248de7053e1d9c6ca86d919360f84c4f809b2f99092668e8dd91b6e06c46ca86ad0962147416b941509f21a24446888b25e6214442d881100221db426c847d08ce271c3dc883d0e8614cca99845281630b7c04b805101620d34471817d04923694159d84311e24cdcd014249812e0b7c02880b1069a238c0be851d22d60d34471817d142502c602882df012e10340068767016209246d284b105d6321c1f080830566360a175c6b732ce59f419393c92f46640c123862310963dd442c92dd2612641c4698dd0849314744a0840d001a1d9c12483e118e6020c6b682b387e25ee2124c6d132ce59f419393c92f4635b4123862310963dd4a0a92dd111a68e46d740b180a20bac0288d591b66)) (q (ReplayFast.packedGroup 6 0x11043f3872506fa0f12162ce871cb60c4c78740a19ca202820b6ce5b090a121c78240fb8e2e1d7407d816c800b396c787848700e6396c7878f091c760014704416d8e46396c22087e70e2e1d7416287590c46175c039866f0bbe199c28283a705e616dc0b685ab1d2a0f442c98dcf0da25a1c2ab90af082e0fc42734557928a249c4a1893685e71c5c3ae8505074e0b143ac866f0cce155c74a83d10b26373c86b81992d0e42bca2997a703ce0bca2abc7231cb611043f385ab0bad14161629a510e46396c22087e70789139e72d84411dd23b94773891911b639ea1e2c0731cb600cc22085df1e1e5a847438e9d1c76121c0af8b2b126a2dac273822527ad0b1638b875d0eb201cc33785df0cce178437c944f08f6519472682c506b20dc41b788c7062b396c2208f0f2d423c247628e3b02be03946648f2285e701cc72d8ee91c625a7473142c58cde199c37c87170eb2217c3ae4261838e2bc208dd46508f601cc72d84411e1e5a8477f8e3b1aae394a07dc7170eb20a1c82440a594e20f82050ce8102b23902039ca41014a01cc2e18c870ae501ce052855714821c5c33786790e4a199c2f085e50bc61d643ae82c502e24be41798a4302165c047108c870a5e0f144d882d30b8a5474b3788ed032e3bbc03980a11b9e1b44b4390af1d5616bcb948e791cb63b6c0b184871c26396c01993d70b12220c42480fb1d5e098474c40fb9cb6110446d85071c9e12fc2698de88143384c77792f91cb600cc33785df0cce178437c80fb289e046c23d80a11cfa3a0473a8e41223e1612050ceb91992394472d80330f4e4f5c3d880a11e090bce38b875d058a05c43ac85570cf21c941e583712cf50b1638b8759014a155c5208e5b088219bc39186670bc2178c56c8aaf1bd61f9c1dc85c52f4e16ac74a9663001a0b146e786d12d0e0bcccf985ad2e510bce6f587170eba1d641438e5b1c9a0bcc7f08d871e323c6c2ad83151be239fc7138e81097e057c50d43159c025b6c6718e291cb61214019973b1436098418a42f39cb61c5c391804d02b615ec2e084cf0cee0bcc32e8df11cfe39f47408e41097e141232ec04d1cb600cc7008ce3090a141c33d886104c23a447588e43136a3ab2162c667155e1c5c2d596630eb21d7433786f910bd028670180a11d3502962ab82c5014a1654aca8f6d0cb90296162855714821c5c33c87250eba33141e58cbd014a16a49cc4cc5a7da59e2052c7170eba1d641628557148219bc33c8725079632f41b885c507c22a0c05297c934ad0b161628ac98b863c4a162c7170cde199c3ac82c51d2a332cc7a9a56858b29045648cbd0b8a19e42ab872507961c5c3ae87590cde177c33385e1014a1be4a279a5701566054b4140a58cde199c05280f111320b1400a96871e592b268258a4119461c8c72d84412139217e2ef85e12d06513a282c55d0a091976c0a81ac8aaf290438b8667192a197464d8f130b8a170c3ac875d198a155c97a93ed10964be49e68ccf01e264dc08d847b2a3a217c5648e61020a3922667c66f0cf2199c37c82cd34ae02aa662cf130e2e170c3ae8759050e171464d865d1482331463b96cd02e204d49cc801d01fa333c07899370236445423d8ac910be5ae40dd4ac99db639245648ed6999f19bc33386f934ae029a662cc9b0cba29048c48cc501e20b1466583dc998b1c5c78985c30eb2171432e866f0cce1be46629a5719973a540554cc984d2098c7454cc58b563c4a65ec7170eb2175c3ae84a1050e03cc9f692d51cd5328ebbd85d68cbb290464d85730b8619746f587170cce1d7465192f52799328e6f587170eba4e6432e45738ae63a0a64dc199192b16c416f4c878e3a2abc52185951fa5290e38b8f6d302e1d72520ce5b0e2e1c8c392871d0b8e172c2e693a90eba29041438175190e32540778e933226212c52186771cce3c1c7868e391dfa387c29a84d3030e34ba64ac5cb27521c5c3ae85c70b9a325476e4c8782ea171c2e685cb0cde19e43928667190e32541e283cb13623834bf88c96992b05d439187250e3a1c5c520866f0cce4e6464a8ea92fe2082464bc6f934ad32567338e05034a38e2643c17501de5624c899815190300341044ad38d9a2b4a160c2c12c6d31de00b8057026931d6078998698e703cccc34573a0a2399a14ec57305390aae7c7917f055646ea638d0f132e931be27786c109d25d9c37c45718aee15c4a5e4c6ba25241540d38f70989f07aca684c3d8dce672a4eac08532e9234e765848b21a10e0e1c1838513a91fd601086990fea5a5437d426591a6456a0e1c2651cdd06f60e181bd036e3f525d0c767078640da168c2d105963d74987824081171a04495808a95bf15dc3944adb89d2506a56cd5c91cf10ab619d82ac955f5a2c741457f801a071c5e78c290afe30aa0ddcaaf03763d5484c429b803e005400e829b152d2b5634e86bf300e03ccb4f40b78c8a02da568c00d033119463288fdc8343451c83581a1221106ee0dd81b721092abe89c90bd036643fa23ec47d090e3bea11ed31328ba08f401384589503478c24591e694fb519ca394a7b80ce01acb5542fb85f624aa1e3c3c7032600a2537da4b3201286e24593e11c7d02de8a590411fd2429ca3880b722a1284e1338e34908741ec83f88432099280e2a0863b0e92148cb74858d32d127be1f68cce93d3) (q (ReplayFast.packedGroup 6 0x152407282c3038e30a418c8c14892f1ac44f142c3838e30aa026c5ab05861524072804d092e16c42a480e51c5a16d425a86ab1132140699e82d3169512d62978b7d17222d645b39417283e13e4446872b2cce488c90590cf10b615e43b644978b560b0c2a480e5009a07462d8805081cb1d943a29559078221b2026c5ab0586152407287890ab621743a490df078228e47448f0b1cda038c3e5804d1ca903962d582c30a9214bc072855b10ba1d2486f817104ca06641e08f111d123bdc7858e6d090a3b8c0e889bf1ca911f627c8e64878300040b8946d2e6109960008767297a50e2100c24b0c2105960a1908081cb0b0c072819902ce1064815816517ea30646b08be482cb1aac37c81c481cb16ac16185490b82059c297857301ca042c047993b02ca30b46ec81ed83f658120b2c17d02ca3cdc5fa953f2bfd059600093332f3e042cae0876707c6534420e83c10d9a5df439497090e8e01bc24b825b0ec20c141ce88a3061a181c75f88b71841039607298d1185903960b395ff11ce237c44d936b01ca40ac5fa94171831039600088cd0ece170420e83b70e521d1c05c816501ca188c4e2876106e24124a258a7b157505963548dd3282e363a072c0010ece1ca43a386cd0d0e23340b386df0dba460418680e5063e2344c0a847d096a1404012802302ca40bc8b0922b134208049eb416580025cc4b9481ed15a60104425826502ca4f5a25ad443096a1d82468cc89282e319a25ac3e10266388c25a930e8ae700042a487670b82059c29786ab0ae6042cbcf93332ada023cc9d8eef0ada3e4c0e28f371dd6534420e83c123d25df4394848b2e121d1c03784970172096c4a68fb504ce4f5c0b18159214d15ce00086ab0a921d9c2e081670a5e23347c981c51dda40ac86888d31d9615cc278841d076e17ec17e88d10e52010481787470ea602e40b281c327ad2336a5d9597021a510c51d42c3858616dc466493596723b3459f48cd8b5643641618051119924665ac91d5166d233686c8788908344248a39003108241aa3c4c8cd07e22334355878911e21e64aff889996ae3b345bd487f95ca2bac77a8af48e432e445ac8b37169227dc8ea42c3800216ac86c87210fce1c643ac871f1a8e0a5c293852f0002188c441812932763cdca68808f033227a40ad82870e321c9c28b8899119a4d3c46d8ba105863cf2094c15b1d964344622887f0f82246409495cf1e912466820902d0366406a46dd34f0a5523365c88b5916fa507ca0b872f0e561e7459b8b8511d2532c463d3c1161922663c086ab0b8222640be993b14121e2451888f091333b2c776902b21a2234c42584f12b4a5ae42fd80411e660c7c9eb48839c5a2b945798aeb282e0b4c4468af5113616ccc238ae690c34de400080eb20e90b0e143867105864aea42fc3ef24cd02f65fa80bd17a51c862d587e70e42000429387190e3e145c6a38759052e188c3de8723185a2fcc2d98689282a30043f6c88d1136611a391d5ff11be4dac39147bd8e2e0664ab6993b097a0ee479b47238e4616cc392d403282a2f9a391d41517e91c8639085aa8df31e0437c95fe8e431f9c38c871f21b2351c28286ab0f02149c7c981c50cba55b4c9d84bd0e3b530479b47178012212c77641c5982e3b345f940bb9c4a40c40e240ab8156600c03380ba8df3237c91a81e70ad119e67a78593001119de00087532f0519be98f98468177212c05480ab0602007c05d46678012068442581bc8cbb00242b9c84b0ae517967d985e387d62b8a2f0c72d31b9177e60084f917e5161635586b716c5160620e8ff28ae73bb40a69873029d155e20e98aa8a0b000414b44e780021824c56447d99ee2fd46c98d9533fe2d620dec3e303790f1635c858086fb0fb4a8c43158126405a189c69d0e410bce042981a84a71b2412942d3a6324df437f84ad0e1254942cf42cd8e862b0a162c7431199088e0188a0c83af1cfc97d416d81b22812097c4810b09046e2408d5681f7100c64840739ae622cc6ba400583ae5472000cac9000a0004039871d0b8e3f4c07d40058236001476e411b8b8e0002002cac92752000400287171bfe1d72002d3a90e2e1d74000812f01ea1c5c0ba9115023622641b88004825f4ea438b875d02da000403985e10bca2a84a328e4d025e0d641b8836f2cde0c52097c001023705d4b3d40fb9cb6177c07d400180023c4a052cb6f170211345aa40018b860002050c1f12c99000638b875d000204bc0008e5b0882171411180730e2e177c33385e10eb25a1408d8ca30eee3974143944f02d60e9c05291f51d1a028476b8edb1c5e3924d128d5684471c5c3ae82c5000204be0b8811b89ee01cc38b85df0cce17843ac96850c463974143944f23ea2a3c4a58e33127e24bc493873f08d212a43f640fb928a24dc2268926814311f472d40018e2e00043ae404dad1a599a000c0fb1dba199c07d877902364be402682d31cb6110403985df0b5614bc76a8ed91bf63a3c0508b5115fa088c00040a19cf2058c76d404d8e2e1d6417980ab023605c438b875905e62a0c46383590cce03ec3bc92f902da19e415382cd014204bc9f6884b102a57ccaee87bd13720132050d6cd009b01340508e9d13d63aca179c66f0cce03c464b411b800a4ea433785df0cce17841628e1b05e625dc37c811b289d0bce07d87231cb6) (ReplayFast.packedGroup 6 0x2e2205dc07d00de01342db85af01762bac57294170f3a23a43db876b15d902ee03e806f009a16cc2d780bb11462d3c5a5888b0a3a4eec3a181430ace11a47958b52817701f4037804d0b5616cc2db85af09ae1edcaac886d08ea3cac311964d0a2e149c05d83e3282a1e74474841522fa29248c7876b168102ee3a284d7209e236c05d888d282902ee00086bf0eca20249d7836b266a292434e90e115aa5a7cb7289bd017501f603e806f097201320ebc71103ad12e62d585b30b6e16bcaac886d08ea3cac311964d0a4e15243de8c1718021d54612427b804e007c25c40bb8176261405984bf1e3e3c740d98f20822f00043b2811683772704425865080fb01bc02685ab0b6616dc35f85af0eca1edcaac886d1e56188c324850508ea145c29385490f7a06ec03e8beb17ce491c5f641bb83323d3c33c97c907b9022e0dd886e80fb1a4c1ce87b709ae16cc2db85af209e01f4045827b09b61dcc30b8705182248dc60d44db91be4dac392447581ca1f9a13dcbb52cda2eda045c5b30b6e5d5cb368bfa80fb0004349839d07c61afc3b281fb00fa12a426d80b30d7611d43b986170e0209ec0a3869d21c22b5414c969f01163d5cc9b94d1131d136e23a861719b2273c668407d8d2601f423a87730c2e1c14a898da888eb237c9b5886e80fb3304b368cc280df16ac037804d07b201f429187492dd2437c1e0854080fb01f479587b708ea2e446ed8b5717062e245bd8b470a3a12b434786b10b3e22343ce996f0f562c848be8b0a88eb01f479587b7078f65c4173877111be48d4941939527462d0a03ec00107b201f429187492dd2590c86f407d9e5602e43db83c7172244946ed8b5717062e245bd84ad0d1e1ac428e859f111a222c3ce885b275e22c49dd88f726aa4a4457985b516ca11a426d88d90c6a38f426a856701b201f405a8627091e37e21e3c7b7078e102e2da99711e560b9c3b888df246a4e545bb8d5916c1101e9b4935516c10f1e79587b7066365c417387710f3223c49ca8aef2fa62dda173cb59170a59b45be406f83a201ba14dd631078d099634c86f68377538c4c040bd983230b428e80bc82f707ecd04406f809a0f6403787490b56555c6a38523017f0f04b74406f8b560004026806f033205ec1ec85c10d8202fc34e88a920ce31bcc038131185a305c5f1840b2a6104c620d854f0f6a059c62940bf8f6e0f7405f8131185a2f445f98c1f174e2f8c1f582e6826315cc20c81ba817f4d840a78419037630b460b8d5117c501be2d58001009a0f642e0806f0d3a0a6c05f981504c902fe05f9361032d01be02685c100de181c05fc6c11e565e7c99980bf258e1f9c38c852714da555cc9d972932e902fe3b08f5f2e52042cc9d8f9080df01342e0817b07b24d841a6814f00de52ec05f8331182e2e9c5de851d06da2fca05fc6c11e560f6414f840708ea1d847af80bf0c9204c485790f088eb3cac1d383710fce1c642929557222a5ca428740bf80020f643b08f5f187a04c405f8a9c8663000420e85810f6a19b4637408f83f60604d04406fa6c21704360834d1e5605f4999808f032e55b404399752e5211d43b095570df601a4037871906621f9c468837107c623344698d951b06125c6c648d383f63d5a466cc2d184a125c60b417b82f616aa438ceb70a6a2612303c00107c20f640f694bb119a28ec4e08277330d101e000884b18ea02a437d8fd1060907b633a8a1f313d05ee02681ed02f60f6c0cc85c107b210642b981bb080e0004360869d1152419c14d9807224629322b9c1671c8a1f9a0bdc5c126c2053c0bd84078332101a0bdc69d1152218c285909b026205ea203c41907ba06ec20380ab1f05101e20c912323b5099600086c107b21a74189829921ea419c20e97e531562a5c536897683db013479585c10f6e07b4132857311a61cf4a5292492f622faa132c7b70d824c64203906707c226848ef91e526ca12fc1f180ab1f0d07b62e086c11e564d841a6814f04ca181c46883e325fa4d945fa81ed1b09181e0a7841d25fa181c5f78bf510e22faa303c6070f7909961a685c10d821a4c98c89bf11a20f8c9b2877104ca237c381936b282926fe98c84ad083a52d4abd88e711be1ff49b594170b46505465d81810e1255d45da49a184ca1cbc3958d14880f1edc203497782161f9a469c72f0e5633ba2b9cbf51b0a362c67b81810d1a15ca203c8d3080e1cbc3958ab51a29101e1328ab523aa507c0c084071769234e469872f0e56328468a8d0918be2f2a469c2650d26507c29887730302237c609923526a9234614f97e5079a065cc9d808d06160ca412d4265a83e099429848b7830e245a451c5b30b5e2d2cc278b4e90df06048bc9a030b4612b46b24789830245e4d0185a3095a35bc2d68d848edb4e74437471fa1ca43a425f8f3e8df330b435581c48c0f059c30346a9b26627d2315c72f283d181e79b902b0af3042cc9d45738a3a18aa25ac18118d909960c08c18809b16ac0268265096a2d545c685b50b6e2d8c99f8b8e896b0744132c26104ca436425a908b185237546c881810e7612b41fb938e896b099400087e70a4e1c6438f851721b20b0c42a87590b660a5c25a87bd185112d6a80859f038e1e74474888d275e188c60a8bff11b2185c61186391839099625a87490a92217486f8171078209949e68ee2896b)))) (q (q (ReplayFast.packedGroup 6 0x378ca0a40b78a8e1d9c0e4807d00823e4c1308f2b15960cc2020cb7d17222d6457a941711161e7440e88e92a1a2cdcc0a88c6806f013403785510a8e01042da85b103d6064c0c88037010602dc09683e10816115411a8028825b16c414d8455081502de0f585b10ece0eac8808351038a10d4205876106de014a041cb9116f635645b240378002151c33481e503d207ac0c8817d0aa202dc0418037068e07b439b858511324a743c1403785320a9c2a8815b032206c4297829b0c2a52fc22a871b147608543ac82772cf6601471195c30cca3bbc77087b328de080c16b87df0fc6345c7488c45243600dc806408387c20a6c22a80830b0a2264a4292a0816f07940ad81e903d606c43b383ab0a5e0d648808351038a13ec21a8eef0ec202dc1b78203025a1f94421901a83db24645c8408385ce2e42020c04d00de020c99987670a8e072403e936305e62b2c130804110fe3cdc27784f3261e07b2179d621242e116a0f6d93b06aa0f84a2083f923b5010600085470ece01f4130887f0aa24d8c0ad81c926665e7c2978c4f204e0f0c20e8f670d9a1cdc3a39303017207b417c87611de65a0c13b966f08b6570c02086a1125626f44a68eef05e63ed217cc44f2c421a84c0241ed82fa5f2c17c87612d063f34b37845b0c06255c70c881f03da2c2ca8f8b0c85f300042fc892b1d7d06ee33686750de5020e000804d00de5e7c9998547297a0eac1a8835902fa1d9c2a8852f039201f43a393632606020ca5a97cb037610d43b083a52cde0be4565833117222dec5c483f1092d0be6130887f03da5f5c79b41bba96a0eac1a8944124ee534c8a983f92b3609fc11f86750cfe26ec17c84f501d63a9c1304083800201342a3876700fa52f43a3930326c602e40e4806f2f3e1544627841d24ee534c956827f074e020c0dd8acb047d020e0208551189e534c93b827f2666566c366815b2f3e0eac1a883590ece14bc130887f1de6020c8db8e4703da38647778f911f6a2534179c0fd04ce5b649eb907a83db3bcc020815b1f763ce47788f23063e1b3c08d91c28107000477980410a5e5f2c11f85e708ae17fc78d82fb1f6a3bac4a682670c624f5c8d1406f8b5601bc2db8082838b0644a5a927729a60a6c30a827f0389020e03785af0105068640e950c815309f4beb4083809a01bc0d0800105e601342a3855100de020c05481ed0f1a52f41b541ed89ae020e2d98551010619740f6896a8107151c2a8811700025e7c3a2955910da413cbd394bd2086113c8869777010630ec7b940a980021afc3b28ad531ea31d43fa80a885e701340378313034306642d985510cba00043b280091e9e0bcc1ee86090f1e1b2c89181a086d700043c6836a86270004026806f0b6619a42a385510eca11043a2955910da413ca5e8f670c4659341a9835528f609dc18980010e8a52f43b286bf09ae661c1b5c1171e8a2702189c7bd06262fac5e18baf17de147421943138d260c4c1b58011179e18ac60a436b909a21449b588e733fa505c5e443138b665d5c5fe8bc50e7e481a0e2c455047d02f604d887880df013405e806f038907262a3807d0b8107162d581d10a5e1544004884b0832079c420406f838a0744037804d039216ac3b38547037507260e485aa83db177c61441c98ece07442a3807d039230ac6168c190a3a1c8a0e2c0bd009a0c4c0e280bd009a16ac3b381d10aa20dac2d681ed00123d3c33c80a905e61fd4273436b8b820dac00441c5817a01340e2831387ba3d3c7c185510359071605e806f009a16ac0e887670aa2151c03e81c90cf230ac5d4831d1f4502f60e8806f009a16ac2a38a390332071405e81bb80fa17045658312817b07449998199147216ac2a3855102fa01f405e8e47155a06ec2bf40bd897a0f3c0e480bc838b0744999979f033228e402685ab0a8e154403797cb038a1b440e8807d1e5602e42e093632606133c565815b2c42116c3b0847b2cde01047cd887b18d617ec133867a839307248458c2883933e4c37c41c5af96074451c807d0b8212f41f0800129a20ef49b197cb2f3e28e41a694bd0e6e1d1c98181c9038a1b3421a8761074a59bcbec443580022734b98891e838b27449c081c483932fd45d48751183106ee3b3807d0df23e4c05e406f8b5606c40e4819900de01342a8854703750dae00086c1109663d463a916712ad06ee00081b107b201f479585c126061b0456581bb0d3a142c6378a0083770f740dd89c1015a275405441c98b5601342a38767036201f4026855106d606c42e0806f1e564c0c0e4436b83f606c41b543138d3a0c4c285933308b507260fd914b099e154429786d1086a07ec0c08789301a43ac87481c902be162406c884e886b2b2c0fd81b102fa4cccb10903d015a1e240e4c8910fba0fbc0e44313a2fa0c4cc0a855680df01bc0d881c783326342037c04d00de16ac3b381b10a8e01f42a881fb0362071c1b5c3f70cba451c6279140838f07ec6ec81810f1202ee44887dd10bd01f600085ad0e92437c2a08297086a15ea037c04d00fa06c405d819900dd02ee00081fb03621d9c0e391410b56151c05d87170cce19741db8ade817757fc46f936b03f645040be955107ee1e2203ec04d0aa216aa037c4190ccd0136026806f0b5e16dc2d9807d01762dec5798b650a3a613c44593bb0e86050c2b384691e56) (q (ReplayFast.packedGroup 6 0x1c4428e8c05035e21741cf8c070c4626ba304c4ad0302168c3ce88f711221f64440949504c231ea121d6650b52090c5ac8b730ae22cda2efd3332f3e5f822b8c88117161cd428d92b70a8f51844454243a49659941218c0f17ea2f4c5d4879b18422b2c0d785c08487090c0bd86088487177c6bd404d8ae6090c02685470bca15cc2d4857115e22ba45728ae30a3627f456e979315c20d0439a85f98e7a1c4a2b8c5a90ae22dbc5aa8b4530de60e45999793161115c62b488f1266e15c40c6912f2ab6680c5b485ad16b515c659c92b71679151e02685f90ca2146c2b8804d0bf219440cc854707d6061c28045478d5606642d48bd506fe2f6c42e89e10c46151c04989c917ba18e481d8b428ca316a46058bd90d560fac0c389e302f230142d68bf68bf30fdcc79404d8b5201345a48b5915ea2dccc37983932f101362d481990bf234b40268bf48bf317e46078c2b17ca12d436b98511752181e2a1979317a517e60cc84b50bf25e4c303851b301e22443ec9a230076339a303c1fb1a860fa4a4345f983f617e428d980f11221f64919803b18ad17e60fd8d4318fe0fa4a554243848615cc2d4924b0c2a17e4303863596aa18c657e97ad164d181e2d4924b0c2a181c5788add2f5a2b82303c3f70c0e1e7447b93550ad22dbc5c38747128e553c3ac4607a56e450a2fcc5730486492c2d48615171e2bd4586831d166e16a45b98b59256e2234445889b103a17e4a868b7c8bf31a242d6885d16ce188c161c4f90d5a1b82121c573058616a492582430b5218542fc860717862fc4bd68b988bf316a430a87790b5217e230ac3d12f5e17fa121cd7b17ea090c1e8860999ee180ed11953b0fa5090e6c98d7b2f5e4a4c9258d8b18ce17fc18e8cf704864114b5f958f035a04ecb8390f685870b0c2b986030ae60f4c1e886070c12185452e8bce8c4f295ca0a46158d56185428d94150fd6222c385873710221d744a3839d34322f2a30ac6ab0a3650543f5888d0e6e1ce444d87590c4618e492f8ba28c1316a46058bc72f5a2e72303c18107ee07ecaa845ffa52617fa301d2930b52492c3bc80830bf319b4ac78f4f0ffe12f2161c5730b5217e416145ffab5e552a2fcc6892496177c95b888d10a21ff42fc83d102f62ea45e9831d01361e6c6ad82af184211042fdc21d316d17e692585df2526020c0bd992f175105ee95b88910fb2688c0c0817b1895177e607808f18fd16260c08c788b03358c0f28be88aff4cccbb845738b8a00422b8cbf100762f822b7cbe317e630345e88a53183d155e39f91b8809b07ec026454780124e647c1450fa3160d52285cb7d16ce1f0c5c542ffa8360bfc23a45018832442227dc181030e2f8a000c0010ae113d60008c7289e70004ae944ef80022162273c00115a909be000826e8493000412444d180021342270c0012e610bb600082ec89b7000488944cd8002133225cc00121e912760009042892f0004c03447d800262b223ac0011155115e0008b16889f00044ef42b980020ae221ac001330d10ce0009830881700049b6440580025dd21fec00131a50fe600097a28113000404443c7800252f21e1c0012dfd0efe00084e085df000417743bd800250e21b5c0012ba10d9e000836686af0004aef435580022c721a8c0012cc10d1e00095ec86630004ae343238002575a189c00122c90bee00092d685f300042b742f380024b3a173c00113790a6e0008680852f0004394426187ee4d5211acd59180107b63a4896283cb0604d0141c9afa2318a0e2d09517f1066ea81811683230604a72412d87ee1ce47a14129822215ea05bc1810b41020e1a694bb2f5e56ba037d39d1a8501364fb90ee806f25fca8440118b5600dc2d78011009a00dc03784412ab216cc31185b7016e2d5c5bd8b4715e606345b289cf22f22e244468f2b10a2020a05bc001006e21b43b2804d0b6e0a5c3a28f67067a16cc3349559093a188c00885470aa201bc05b86bf09ae224c8c883e306ae65c41a8909b2d3e29241468323075a1cac4148b5f31662dfa05bc33d0b6e0664aac86230a5e02dc5a294e915e102de0948882802300040268547006e1d9403784410e8a55642d9886d209e16dc46d94bd1ece188c24e8669073a0cf41a9947b0022098435f8f01112609dc1f183b7077e5c2c06680b70d0230f434e8a49061e28ca008cb0511060644059812d00222d3a0c8c405016d04b60598011139e2d4a008c4a9002213e4426885709b102dea898b60806f00dc2d5408380222e3201bc037009a01bc04185ad0b6207241ec80b7025a2d5c5b28191171904b61ec812c832313e4785412d825a2d547168500816f06645ac8b4916ce27dc23e8b8e810700dc0378083016e2d5c5bd8b470a3a50543ce88f70e76066c1fe8af332a616d45b240b7809a01bc01b8083016e3cac0e285b5032107162e08acb078d02de2a880b7010504b61698260816f02dc297812d0b6a0fc420c91fd20d6451c9009109105e4fbc7f840b7833216d40964083972201065ac869316fa5854a0b40378082013401b806f0b6a16c43348083016e06460c88b4f1ab22d2a0c8d319308504b62c2812d0ca61a1c99c8b78825b4cf42808b62816f2df45ac8b67282e0b9ca0f888d291e1cbc9d78b8b166e1f0cc48852a808301342a380370ece01bc03e8041016e2d5c5bd8af30a3a) (ReplayFast.packedGroup 6 0x66a045c08b04861d14449844b17b9090e34d86bf0b5206040fd85c5112663ac38f408b8b5e16a45ec818103f6682462885c50b6645f4697808b1951071e35f84e731e902f62d480bd038e01365a68b3915ca0fa40c685af169e050cc8f9179009a222a0e3c0bd0b52071c57885a915d212b42d787450b662bac573844b0d5a13e4c27925915d9071e05d81c7047b4e6ca1941c7968a1a242d78b3f256e2234445889b103a543459297930e8a16cc3ac8afb1676188c18e82c281772cf41f4818d0b5e02ecbc98342817b06642d480bd31a22f545f4818706ea5e4c5cc828d0b662f9c1f28902817b16a40e3823d0a3600ec2d481c7047a2f8405e8b972f262f042d78bdb2a66203c9b5984f0b662f5a05ec31d075e026c42887fd017a0abc22085fb225508f65ec81a38b5e3584602419b882a4b24aaf85a910aa5a0c2e297f90e3d058e57b803a809b1d142b140138ae6002c00982430b52492c30a804d0716058c5748ae515ba2b84145830f0162229c577953d15d9058e2b9800b009a16bc2d4924b0c2a02ec28d8163164e2d3c39a950d058a638c40d41638ae616a4005924b0c2a004c2d7804d04860e2c05d851b02c6066c145830f114e1a5c187828b01625054446888b0ffa2074158950d043a2dd46df8b7683372c0ca868821256d058e57c92b7111a16cc4049335165102ee5a68b2b16d21474a868821282901362b9800b249616bc12185a90c2a013405d823d02c62f0ca9d8beb1116613c2d98be682c7146c313836d175502ee5d98be9173a301428e836c809b16bc9258615030207ec02681633412180c67680bb22f1058e0c081631122603c8bc8c5c82c707ec0c087d90fba688c42f8c42809b07ec0c0804d341233ac6b8917910425432009d24b0486004c1c585a90c2a058c5788ae515ba2b845c986af095a0a2c058831b15de5fb45764163802616a40b182430716066c0d1424391ae4e143ba93330b665dc41fe419b861e492c19985a90c2a1d142d988550eb209dcb3d80cd02d616bc776819b0e1d068e9258b0915fa068c827838a834716cc5488afe82c7492c30a8b6f169a1a24256904f16020c74595838b0d5e0a2c45a831b16da5fb45b540138b52492c30a801302c608f41218bf117860c74a9d87fb106a222caad817d270a2ebccd783ed073e068c213424394ba2f3c18e8243075f223495b4243813612b442887fd017a40d415784410bf62f2a11ed24b0c2a2e6411e888b256d08f6a9d8b9482c7302c5f48b9d0b66413c5fb92091765004e2d4924b0c2a060411e81fb002668243018cf30d160c742d9904f19d20ccc0b18c9e8027492c30a80130c0630fa009c18124961854c0788910fb2688c62485b3209e310461784f9002508f60c085a9249607ec0269a091aee1a2c18e85b3209e358c1998cb702c739ccbdb404d830216cc8278c6929ca30d2005c573009a002c0b185a904860a9c11e8af515d22b942f192b70f3a23dc440935515dd08f611e818d075e100ca3a955a880706345a684ad29ea502a1d7cb5916e661bccbc424384862bd45748ae51da62b8a121c23d031a090ca05840310562b3c1a1cb4d160212b4a7a926e84872d645b99839161908f65a48b39167a3ecc95b879d11ee4d540c2421f8b8a45f20b1c5a9038e087c0b19793047a090c0c3834306eb2f0c2a1955a8687061cbc99851111622443ce88110fb24ecc47b83eb30c226a41d78bab0e16656cca98bc4848708f428d8bc10486222c354424390d6381c22087b72255058e0cc823d02c62f545cc81872ab60fac81c4163847a287411e851b02c6090c44686a884871a6c3bc8b970ec621443fe80bd315e11048958bad316e1b0c1ba847d001108f65ec8be9030e12b4d0785a282c72e5c5e0879b17ba1cd4092809b0a365054446888b112221443fe88110fb202f41a1844102c5087e5f284b5181e2fd4c078607181e12d45fa980f11224ecc3ec888d0ffa2f94c328ba8830b22045a1400b8ae601342d482430016492cb328185043e2b945708add256e22346498df303062bb210fd24b030a146cb32821f15fa2c9c34d888103062d4c5a883f70e724d549f188f51696324ccd98a34843f492cb3292b7111a1e7464988f7043d08c619f9516843f22040c1821f046237cc1308b7e84630984583421f84c22cc20c2cae916025994595888103062db45b583f70e66089ca5193548307190402991d10ec208c4b41823c801701342b982430b02599428d800b03062f0c39a96651786492c5cc869b030a1c942cf8a351596129c3118bed089e418c5d741859102151c5f741838a36599405b879d11ee2204508826119e1002e121924b2cca18240054163b16e197c10e8425055d002e2a58881017210dc04d8125309206140c1879b0e6a12b428d86d1256e66dc859888d111622442458851275e20443ec80bd1322087c1a184410886002c0b180e30f6e1e54433888518361ee4283858706da1ac405a8ab8886f12b45e6843717561b0c256851b256e66dc44684f710a214fc81a8bca8a97146c5ca8125256e222c435854a8c13146c9259665030202dc44887d9292a146c05b879d11ee22045088261188d16062b985a90c122fa41fb8be9030222046ba86b126aa278c4788d71266e16b42c046098ae6492c2d48609173a22043288c0928d65052328d665178e))) (q (ReplayFast.packedGroup 6 0x35941948d8305c616a46b880e51b0a209444893b3039633b4bc98c5d169e2fac30a92711a450b8e1948d83039633b4bc98c5d169e03946c280eb1aca1adc3bd98ef07a236041f88d2300ba0c741468beb106660aa0e5c33f01ca361439e83291b060e7c0e58d2324963174bd68d81061222046b88d7f169e176cc9140eb8652360c07280eb05c6020c67683111afa492c62e8d852f5a430c1758d808107492cb3183d10d3e5bd4bdd808286232d3c1ac800d17d603946c283291b0650845088d7085d71a6ccb542e39a4603946c283291b060fac1718ced2f262d3c62e82df17d607ec938882b25061e7441885070652360c2d499431ae10b8e69181cb86b203946c28b4f001a0caa075c0e51b0a32e435c80eb1b0204c46768317247104c66c08cb90652360cbc98c5d06222d3c0728d85066646d417583d105be106a075ccb901ca0ca46c1869b32b21b0418681cb1a460b8c19b8b4f31ea03d407582df17d6066409842e381ca3614200828f0652360cbc98ced05c6494a0e5c3291b06072c9258c5c83970ca46c1966519da1a6c51a862320c62b2c6be40e581ca072c2d98d6481cb03948278d2283970ca46c184b101ca348c9258c5d197228f40e586bb0516599467680b1063635fc6be874b0939072e6c08cb9062e16dc5f583ef18ba0ccc145868b1d861e7a072c3291b06072c6768b4f30f620ac3ce979318ba0a342db8beb14a20ea42d98d6530f263041ba8d710a2e16540728554839716dc5f583e9031a072c415879d0b66680c6b243298652348c2a1954317d50ca61948d850a862fac52884231b021afc3a285b3209e224c6b28cb91afa176434697b718ba1a7417984bd19da38446b885952ab2188c7a88f2b1afd12f6c0a83c72ee2149421f4423969e108c1948d850a862facc9c88eb107660b48278cb888470ca46c2854317d62944396872b1ae235f43a285b32ab2224c9a78d650c4618e46c08cb911ba35fa194c3291a46150c195d7a117d50ca625e8d810a862fac20483290656237c91a94a926aa35946bf850d0c761bea195c54317d60cac6768329097a360439e86171afa2ab462e9a29084632e2195c72f2b161dba194c30d097a36042738cb90a8e1ac46bf832b065229445318f2a8a8f150c5f5873d2c062d3a273c30d0f02150c16b86b9083a267c62e94b5247233b225ec54317d658bc4788799097a576c67644bd8a862facb1788f10f321cf425e8d23169e670430b84e718b912f62a18beb2c5e23c492d84bc8a871da40288b4e8a0f63bcc1e8d8089cf2ab46be42e38d7220a49d9880911f24d5417191991afd12f6c538b4e896b1d241a842338466004a23ecb3d08fa2daa24ec6bd0c6e58fa23ecb2b32162c021c5c38b16262c44b199617163216bcc708b22889f0c040e3c3ed038d112e0068c952cca0742221c187223510de5c78af12f422d12201c00d14c20b7a0e3c3f1038d0ebe4fb84b516910c164a8830486eb170c0054343971e2de4cee8b6e866b529c4d542c3aa061272158c00b0b2a1da42d542438d3a0bca11ec33f1c1d071e1f28cb2834745f40cdc3f927e24f220c1c6390d42187a09bc623308d02f65568d0c81771c249c7402b831a1cb41a087730056237c33093aa81171e7447b856880271d2429483c68017002c2db85730016004c04580bb0b5202f42da88810b6204dc28d81830a361cf41f593e316962d8435894368307250459d4137967a2d6c5b68b6907d61ce428e93e2817b2d245ac8b730b6a2d9c44085b117162df42ed86b3309e15c4446981f32f102ee09b808b0026002c2b985a9030616c405d8b5516722d3c35593390cc25e0205dc51b017a16d405d40bd8e7a146c355837f126a0fac4fe97d1160623c4bc988650179060e5b78b4d0d5612b499c85b116d104de2b980130116002c5c78b590b522dcc3448183054e04dccbc418396922dcc5ac8643161902f6599837f1659022e2b9808b0026002c2d480bd2cca492c44081830336146c64785b10e7a068c5938afd16a62d442ed86fc83471cf464783f103460cfc28d8657286d068e5968b310d623e920cdcb0116562dac39e85d90e66430c37e86230a3a21745b440bdacca16a45ac8b73166e146c39a924b1102060c05e8b0d1f2e2e1439b86fc82c71a2434b8b088117004c005808b0ae502f65b9844b1709022e92580bd011618d45ac408b8b5202f4925808b0b6a1cf42c287eb2285022e2d480bd24962e3c5b98b37011604de1cf85c5067e1cd425685b10b6a2df495b8b670e86223444584f90b1621444088f03317a130a05ed92503d6552a05dc94116c5004e00580131929022e34486971931013618b8e368027002c006857307a25eecb3285a92496552c94983331f8e58048ba81370979002e0098573001616a4045804d0116002c2b98013017a02ec2d48ae90e8a224c2258aec817715cc0058013011616a40b1823d0175058e04585730016004c05e85a9167a1d14449844b1681022e2b987630016004c05e869b038e06642d4808b02c62f540c385af17d61d8c34d81c711021d142d9875910aa19dc5f795e117ce11a4492416382c64e743e89883023a00220b1c5af1a4622043a285b30eb22d0c19a8d1e811715cc3b1800b002602f434d81c70332022c0b1851b0075058e2d481a30b5e07ec0c383e921c668242d481632f26) (q (ReplayFast.packedGroup 6 0x2a003c0c92266038c8e7815500863b0c82e80ff01fa3df47de82032c461f7c3f087e51a2e1f243d787c1107e2124b5780030a321d0c19f99b10e6a1eb43f488c110d201d47fb8045001615f429b8485097e3d4cb9080a30e2a1424003868b08a261da03ad743138e5c6403a84bb09824d0404e40fda39e03f408ac5c3239503f682e80c92266038c02191cf0afa122c425800b1fee012c8e1887322d103262e391ce808707dc0218f3303c6313c8da4043854203242bb875d008639c2064c0430362053a021c2a1036207dc012801d01fa04240888fa321f606d40db8ff723760a6c06484e909e2471c8e18043022a59340a6905d239601b403280c705fa070cb7c852f08b2668208acec70aee0d1a064c11121f606d47fb81f702123e8c82e8115022603f400e80250542472c0d88ec7019201a403280ed238e122c0a6855b0aee153429799a113561172150c1b10ad50a6e06880e3019213a48e3427b804a29f211ec6951c2107b6289969e835f06bc0f685b3017e673c67489e719dd07b6ce78cf6835f673c01a8329025b1d0c11e4129827a0ee4bfd40bf8d7e1d14038d2ab0b9214fa01ac85d09ce163c0388129006a16c405f863b0b5a04b46c68d7917e635b439c851b0a8504b605f85ad025200d42d8863b035e42546b4812d17cd06be84a8d62825316bc01a81af1b1604a46ca868d017e35ec2d68e111add04a6273858f00e100d6273858f006a01c6c77803d8b8e002a01ac5b1017e139c31d86490c9606bc3a4858f07b216ac2d68035007a04a42eb80710dda1b9c07a918b2fe20a6c4168169117101c62d5864908c2192c31d895100e203bc43b4151a2ae1dca038c74900e2258c962816907c225cc34e84730042009c0539a60825302fc2d5803d0b1e16b427386490c9606bc3a483d90a261bc437586e512c6125c1f0829905e60b3c048c27b048100f62d884e70c921d242c783db07ba07b434e875d00ca144c197836f0bae254495982ce806b02fc2d5858f0b5a16c40d7864908c2139c31d80b90b5e1d242ad83d90252024415285d731ee00f437686e701ea5fc424b882d02d215ec9f382ed03ce00d201ec03d01de4774c5a91e2807b2544324864b00e2258c96280a702a205a452798ff054258a473b803d23ce2a04b9d42a58252163c27380910b62066405f85ab0b5a192431181af0b5e1d241ec84f70a261bc42e689630192029c7dc87210a16179409e856f21122ba2048c01d003e16c40cc80bf0b5606bc324846109ce192c31185af0e92163c1ec80910a261bc437586e50b9a258c24b8fb9048204e439082cb0bca689423e40918b1e16b431d8649004211cc2d884e70bae02440ba84bc812319243258a9d2de25fc407490f112a20242094c0bf0b5606bc324846109ce192c2c782a50bae04a41e581692de221da094c4e70b1e16c4bd785ad0c9218ec3a4852902520f221e5c4e7017e16ac2c782a50bae16b4324863b0e920084239857b12e61c9c4168a7514f207660ec8276854b16c4bd7858f0b5a139c324864b0c761d241ec85130de21bac3728963092e0b442a38021003a0a94202847307961c9c51d94510af5151e2c780bf0b5616b427386490c761d2429485b102520f242e68fb90de202fc2d581af0b5e151c0a443c98b1e16b427386490c9618ec2d787490bae63dc52f83c882534ccc0cb847302510f264a883cb0792490420e8a1f0609151e2d884e70a52163c2d686490c76188c3a483d90a261734064850b0af611cc1f89333158e04f4577450b8a0a45d2283c3f7145d02fe3a4858f07b2351c291807d0a461d2405f407d8b6201f2273c1af0c46253c2c785b10a1616bc28380470e92012c2bd85170b5a18ec2738a4514b61ce42a1c40927c5139e2c785af035e188c4a78507008e1d24025857b0a2e18ec27383e3282a22343ce8c9311ee4d5454593b51565139e27381af0c46253c2d8850b008e0114866450b92f2260c4a1898a89cf163c023804b12e616c4273450794d62a6c4a18abe89cf01549624407880e142a25ec1692eba1642160cb9116f62d9450b8b88802300442eb40f181e20b0224ecb7b07162e4445d8b64884b163c9db44238d961e42108d2ad04224b94b9c44038d6a093c98543899fde0e247e144018b1e02021dad833001f16bc007433783323bb2195d14d0b9a2ac4379431b8b8e170c2b94311868e053a15dd7ab1f020aea175c749078d0b8e91c839f34260c8433588f9146e20ecc2b41cb8d12611a0e4c317063a30cc0e48c670d96072c20997a683970c740e581c90b5e319a0e5c31d17320fbc18b8c330392319c0728143039631342078a472709072e28e874302860fbc1a2818d076a1f6c40d885f084a0e5a0e4c31d15fa0c740e48c4d07d6061c51b41c98396039418e8afd03923194171800d187e67fc5cc42e398ca1d9c1a683f111fa12d462d41c9863a2bf436881c911f220ec17583d1063a2bf436881c911f220ec17588f1266e072c072831705c630ca175c00d187e2e641cf979485c71d24bdd83c71732145c05b41cb863a072c6ac8c5884d7100c02841cb863a2bf418b8c33061a35446269311173205860c081fb2a9904c6bc9833281d71aac345828d120e0c74937898908521b8c216826b091a058448740e58652360c0e58ced169e039416f966507a25eec09840e581d6) (ReplayFast.packedGroup 6 0x312067ca3b1355012e02b80552e6d011e0258047222e443c2ae908e80370154067800300ae006c3b4803500a20822067c01b0ed2000c0e888ed019e000c02b8055002a0114023805900b60e3c0b689a30f6a029c535819513ae026c0c0860482db0e3c062816c832b033c159841c82db006c0b6896702ff1e1c9e0416d80360a9c159896d26ba23c43cc94ff0c2e262c4b8979112cd033e51680030096005c00a85af0b6616dc0cb816d019e264c4c3897d12ea11a40c39110819f033c0b680030b6e006c3b4805700aa0acc10483dd31b5033e51685af0b6e033a0b6c5b70b6616bc516823f019e05964c9898712fa15844b640cf80aa000c02b8209002a005c0cb804703f6033c11d818102c90176208805c819f01240228047065d006e001805700aa006c22582088037006c1c788ec8037006c00180c50896267200dc00300ae015400b801500360114023805b07020e3c104819531de0c2463b80a708b2033c4ba8a21144e21c438340cf8036016c22c8015000601540538c7700ae0824067898312f2061c28d980930c22234448896d0ffa1f649d982b330ca259a067c003008a011c1c48eb7130a05fc2e285c3095e033c38f90eb1c3a3f140b69080871f112c001438180060e04b32800c87035994476838f00ae005c001813300aa082400a917707010e3e02b8017000604cc02a8209002a289492583b907034ac4004436f8d56407a1a3c68533010cbe8498fd7037e436a182c9a713960c3c4f642b3852a0c9c361936e847f103c43e838107f908ee4f2824f1545067647a998a80331b0c18240038006006402a805703c2082200cc23b12b60674ab8819d0476256c02a80150032016448892b1252608fc512833b103d06760ce82b31242000c1f1823b12b6015c02a8049008a016402d8345068e24441ea9697073e0dbc4b08417065e1cf414a88f311e2496cc5183ad0cb6198410f895312f60c34cae892f071e4b0c6a7894a871f24fc4a7949f126d087e10f98ee86df000c51684131296208c1c54347833a0acc490800327e620a49d9880911f20cbc5168413129635341c5432f80060f8c02589612fa2254c8c8935512950ace001823b12b6015c02a804b00b2016c208840d07a60f444b0838b12225a5c187828b2f5a02c4197419d8006005c00a92b51216031602380451dd9000e0628017002a000c0ce834680070314490805700aa012c0228209056617342da8961125e0fac8fc91fd09a6000a1a3c045008e1ed4c9a890a818b08ec4ad80c5056625842e3836f31de254a159c23b0752256a062c347121664d40be838f018a0acc49740c5809203142dd838b323624fa1c7c5b712c10dbe02a805b00ae016411d895b2e0a5a5c81197ad12210d1e022804703620f0c1c787b48477015c02a8017002a01140238059068e25841b789530476242c10483f70ad223c43cc95db12360f2c3da8195296a244419d831d0e1d0f2e1a3823b083208ec476836f12a60d1c4b0823b12160fdc2b488f10f32576c48d805500ae0824022804700b26054488833b063a337211dc36f068e254c4b0823b07160fd41e5817d0d5659142b4893711e2253c99b893f163612c42da892e84770f2c0be823b12420dbc4a9834712c20124062892f096214cc2d8893e879708ec1e5892084770dbc4a9834712c25f4447887992bb6246c92d88f511361aac3438055002a44844ee8911273e251414486a12a3608ec31180a731424c9a1e5c36f12a60d1c4b097d111e21e64aed891b302a62441e4c333062a00f21e1c05700aa08221b7c04b06de0d1c4b086b1078624bc49385ad1d9a24fa1e1c34712c24cfc493438f836223b21c4c04b008a011c465436fa322252a1a3c05700aa012c00b8015008a011c516894b0b5e24fc2db890b041216cc497819708d2232a051c6d100aa016416b831701450cbe4a5919112a507c60f885048653100442a42a181660a8201dc03b336e30c20b1cb8707162c240b188b4862b0c5c1c542ed95120a5a15bc46f291d0a963a08317110e100c9848655247d0a869b9891505371ab425484f909b1080e24a95e10eb1078e75d9416839f171c1ba41c3896206349ce83e911be4934c9c882b0e065e62003c69f0ec6519c97a800709fe177c91797f10cf1042638d8108836f16a42ca94790a461d8c03e4155851a12b40c683e9247a1c344d64115a28e336c88440c38786030a084d4d713720422088c8370eed0426291862881fb07ec0bf98a7254e217a071c333007903262c68080805b12b42994003a7da3c9c0718ffb00ae01649ed80e31ff6005c0018faf28860dc47ff400381c63fec0248fef008e3f0c02a81530192000c3e287c7110a0e3c801802d03c24b12016c02d01c63fec025900700923fbc0238fc3062a284c8088757136a4032064c1a70191038e02480470711032680785c71fd1028e19c803c80eb0424a28403da39e001e08a8007216e011c2be803c808704440e794ce800f473c00385c5238d001e05191cb091601d47fb8007019244cc02191cf0016012c63b91c30a5e15743df93f68147170c8e740759096011400380c9239e3df405180752215028e0228007019244cc07181550086473c10187df0fc21f243d780a32e4246fc2a89723238603248998043239e15e42e190fb056e472a051c0c9239e01dc87d8075ae26))))) (q (q (q (ReplayFast.packedGroup 6 0x2d340068be907ee06044f1421f876235e407e8ceb1aee1d1426b80bf209e087c1f18d731a42209c62d43b181fa33ac39784171ae20d2c6ba85db058a0ec207ecd7701fa11cc6bd840f09ad11ce07e84171ae235dcb3283191af103f620b8d711a4203f46bd83eb2a622d3207ec4171ae22d342db80fd17d1105e01a8d76876311cc5f4434b9aee18ec26e9191069635ec26b80350b663cac2e497151d3e1bea1a5c34b1a4222046bc91912e461edc6b9872b0e7a0fc401a83b118b6551493043b1a32218ec35e869d048628d4b39843b0a2211c21a5c88109290b9692d9337116e2d320c1cd770d5621745a68aa71ae103ae1f58a4b0c46060c6ba87390d620b946bb8625262e35cc47a88f111f21ff444d925b107603ac62d951b082d0b960c18d750d621ce41a582e51af228941d88c5b07aa105e23e8b4c8763060c20b8d7485cb0fac0394183830635cc1728d77110227746bc42e5830635cc34285d90e8e188c1f582e5196e1b2430e8247068a684c479881d10062a92172c74707d60a3c18b9a1311ea416417286c71ac5060e3a38623030635e434f861e83070d2c6bb874713f2060c62d434b876235d43a3834a87630fac9aa83b1092b35e42b28b4c876323c492d83b119d62d34d08800d17d10ec64408d7507d64d54478925b07d62d340c389230762316c14483d5136d11f66758341001a64445f44473801a2d32004c009080511be33a866d01da0c4a22ecb4d16ae38445a5440388ce2bc422e8af30806237c91a82ed2fa22bd2233c46715de1174579840311be4dac2378ae7104a3d6c574446f88de16b4575446f88ba2bcc20188df26d6505c572446788ba2bcc20188df246a0bb49ca8af4878b0d041e2445d88ce16a45748ae508ba0bb457a846f11024284577446f95ba0bb457a8af106fe0c74575803d0b1e48bcbf8800a88cf117456e80db15c20bb457a98ef2f5a2bc222ec6a30eee16a4574851b01b62b8439a82ed15ea492c57183410bc617e206dc0db2f262b7206dc2ed15ea036c22e966506122b8c2f18edf15d1117657282ed15ea2bc44fe8ae301061074c92445187a24a4a06dc0db0d2e2b9206dc2ed15ea036c57888812cca2bbc57184178d6264c206dc0db05da2bd457289fd2cc62b8a06dc31d05da2bd435586ff120a2424336869f15ca2bb44fe8ae307a2454c1f18785186e23d447c85eb0c5e18b43fe883b055e10b421480db2e69100eabd8ae4871f1d241c7854085db16cc17643fd862e00f21e5c3c10aa90bb657282ed0b5e2baa1c7c52321be0f044ae42ed95ce0e3c31182ed15e61a4ca0f94170e562234576889b017e611c57843c38b8e0ac21c7d55907860e3c57843c395d21d1405f8aed128e2b92176c2ed15e20c245748ae513f62bb41d6c1cf28cd0bb61d6869f05da2ba4b7a85a90b2a1b442d9955910da0ea414385d70942660cd1a908c875b4bd41c7cae905db0bb42d98ae685db0bb47608af285db16bc040874507522b94005894728ce2bb2001c00305d9073e00181ce8023000c008432b80060caa18dc0030635004e001801286eb000c1ba4233800608ca005c00300150ac600182b08713000c4b14205800608121c0c00315090cee00188148673000c88a432f8006426a182c00321550b66001886285ab000c41642b38006203211fc003122508ee0018a9c836f000c547419580062a220b6c0032de1059600182d48147000c543405b800629fa02cc0030a51015e0018a6c80ab000c533404b8006298a024c00314bd011e0018a588053000c462401b800623ba00bc00325a9005600180288013061c343877111be4dac94189168007000c0048015001a074464a81eb3249005647680098012012c00d800300ae015402c805b002a005c4ca88fb130e268c51685b3132625f427e8975047e059200bc017000500560018015002f00340e8954b19290056025801b132a1aac00489871d9a25e2004c0090096006c001805700aa005c00a85b1132a16b44be8305032e06dc63b80a712f2082492b40458b96404a004c0090036015402d85ad0a29002602b8055008e08242e28047008a015c00b8015032e002411d81328013011c00a8003002e065c0044047808a028c001800d324a0b7a022c04b02da06540238305008a28b42d98164808b05b40ca83050096011c4b680a30092011416c82b2860b012c4ce868700ae015402c805b0b5e16b44d1933d12f9011e0258195133a05b402b805500b2016c02385af0b5a268cd24897c808f012c0ca80150006005c051804500920c0418681970b9217144c382b3008e08fc0c389748567012c02b805900aa016c0ca89a3130e1cec0b6899d0d0e13dc1b7416d8096006c00181d11329028e05188ed03d6028e2e6816d0146012c00d800300ae015402c805b0a2a16cc0ca8975133a15944d1419583a2000a0b6c0a30006065464a8057002e08ec0b685a9026908ee025801b132a000c02a801500b25bb4958833b12ce0c74233419580ae005c099816d8006002600a95b30011028e00d800300aa005402c80a3001a1034880833925620c142e284668147028c1f1804b00ae015402c805b1346012c00d89950d5613dc2b488f511e2226c3cc931512ce60544b895db24962672051c04b0036104411f8995014625b2062c6c530420ee47b0404b8096005400b81b1032e) (q (ReplayFast.packedGroup 6 0x90e07e824304c34faca0a851d1809090e448879d0fb223dc9ca8c7b1812026c0fd81810355074e5b6826108cd01ce07e8035110201340068b6d20422da2026c04d16e6003460781fb0302492c63f9a091af50136003904f249616bc039804d0177073cc77404d96de31f466694f106d9001e9258007209e0132003c1d30486001c0a38dc12f5a340a003c26503a61b4407e82a5001a02ec00342a58da2450a132cc7f03a6341c18e8d7b16e6003460781fb030248cc3eb839f07de20e421341d388a2090c0e98dc08487090c1328c7f054a0f446bd8c7f16e63f1c92a42a5863a341c11380fd16e6003404d8c0f055e07ec0c085dc84cb09340c5404d8da201320c5c6d10b660ea4200800b10aa354cb41818a849b649420886148487179c368876301fa074c22b8243017712b4355831d160200345ce83f7064a060405d42438da200f4917980322860034bf8822d839e633a0e9c6ab0f021b441e880830c2a17fcc92877b2a963f1c199802307c6074c0be800b13c6163c11683771ee62da2101c64104c9062e13b967b0a2a05d42eb413f8aaa12dc2ac40af8b6602ba036c38900da0ce2057c0af1686094c3a297690eca16bc09f85952ab2165c1888f2b0c7208041ba85d7031667545ed8bdd17c200f4b36831d17c666ec5cb42018b2a351c2e385cd02ea05b443b84b70795062e1ba85d70a2a03b419b413f8d961d14bb48791015e2d0c12985af0eca04fc100818b1a7e18e4a47947d06220bf43ac83b50b963bb20c5c13f04021d14935818b0b96171c2e6885510ee03bc962418b8e8a49ac3b2831128fa0dd410188770b923cac42a851533aa09dc076818b1dd9080eadf82431dd908065f199cf17b1062e2968433052e0d9c352970d059504fe3a287910eca0ea4440947d06220dd4a33877b24d604fc40085150b9203b442a9049319e0cdc201413f8bae21dc040884b29a23bb45f040af854a1a4c101860b0d961d143c883e32ed216bc05c8a2b17b634c43a086b3339e34ec6a39559073a188c16f94252caa239c47288df0e22147c290885b275e20749b580af0c220804307839734060934232813f03164af216fc6930e061caca0a8d45111a02fc44d98471a910a9615282030b5e352a152c2030c1616bc1d4874506ea63bca338d4901020ca43ac99ad0bad080e3a29769054a156c3a2860b040611a439f8e3d243e15f42e3800a854b1d143b2855b06220a945eb81991676060484842a582862f5a12cc16729ce282c2aa4185830245e2027c6d1063a038a01dc03b009e16c401d404f85be0e2a01dc03b19660a9420d804f194e678c1a4803b196606146528ca9069632bc2b484f90d1223d48fe889b0b8a1724c23946704b232b21a5cca5007632cc01a8fa519550d2601d8cb3009e0a946588349006a17021a4cca726d223c43cc95ff195d013e5d6803b196616b4655841b054a013c6548ca5030a32c498c97d2830b0c2497a8caf0d4630c41999606809f00ec65990c1196232947d291030d620614657403b807616cc653403b8e8a00ec2db85af017e2eb46558cad194a013caac89471951013e311863b139e2d0a01dc5af194a32ac657803b1952013c65886872ab2188c3f69416809f21b465784010e8a16a42d783a933765bd408885d70b6e0ccc618964d15b62eb418e94d119b900ee01d88df26d64adc652403b8a3632bc0278c9d0076337c658403baf2632941c584f90075013e657840109621cd4aed8cb10752354c652800b0c4613e4a33804f19590c9658a929085cb1654aca42a58a9e42a2121c36b31f5087e366832484371654a2341838e6261ac29b41579136214434484c90dc6024c1869562809b0134071413187e6416207ec05701fa32dc18b86d101c603ae07581571a4103ae0398d7b01fa32dc1fa8057062e1aac36880eb12661b7cb1e81831ae618e41528d7481fb03f46bc805700e635ec39e813102ae316cbd68ceb07a25eec5f499c11699055e07e924b1af104c609888f124b63484c3d8b4c8263015c03997d11af5045e0fe8157085d03f602b80731f2635ea07dd9830bad01ce02b85af010201cc6bc8855073a1d146b880fb1a4203f4bb4842317d20f8c3a18143068a0e5c172881a81fb015c3688cb7062e2aac01e813119d503ee368904f2496072407140738e8a015c2d780810da216cc07d8d21269e32dc18b803d33ae578c07a807281f703ec5f485b31ac6070c02b40fb8ed216bc0288b4c80e70ac42eb405780e603f465b834b1aea16bc6b880571a425f1407d405780e616bc6b8834b1aea03f465b86b5049e0fb402b8c5b10ea201c98487c301f716cc6b14057869603f46bb80730d7e1a7412180fb19d60f3ca5a9815069e086c02b811681f701cc6bb85af1ae203f465b834b1aea0cfc1cf8f51246e188c51a8d6280e70d2c6ba80fd196e1ad46bd873907ea1e14479881d043e0d2c07e8cb71af603ec6bc81271a420fd41a4807318b50d261a580fd196e35ec6ba86b50e720fd43c288f510120df2039caad00e5087e5038cea81f735dc07e8cb71af60d2c6ba87390d6a289407d8ceb07a20f546908c5b061e0d2207dca2501f603944f0839d2476082c62d83d31a4103ee1ac83f5169a00345f480fb30a6348447a924b0ffa202462d93352f56358c5658d7281fb0d2c6ba84171ae203f410f8d7b0d62) (ReplayFast.packedGroup 6 0xc341ca8397048e06cc181841305d90276040839d10a90266473889b19261d145bd8687010224e449e8099073a0e7c1d083a3233a2dd4395875f0c461b7c36e8ecf0be60c8424288ae8133182c475883b11ce226c16b874516f61a1c49c893d085210ac18f83210132091c128983f1a7e58243fb862316ea104c36e8ecf080612140fe87a481331f2c1c94095a496013c581407980f22ab45ba94b507c65e4c5bd872b2dcd01e603c808f96f6049c59f4079967e5e4c58189fd01c901de17897fc80df174c005402b864e0a54c80400780ee03f40378d430056001c0b1833f0486371c34784ad15321ccc1cf8fd90ed6239c47288df11d62144408936b10760d74b408095043a089426584c3091a037c03c8dc50db610c40d3998880f3024c14c9901061a0c9c4f78b73034e109a03bc077089a146c037816300f22d240068e07075e6164434407980ee1134256802b02c60a6404c888d11161e7443588e9011e1dac03c8b9081334adc03b407987a61a8ca0640778a3601bc01580070c46058c696876705322d640068bf5030201e441285a522f235bc2538d85097254d403b407991221f64d1140779b1e18946c9406f800e058c03785ed00ee21a403c8d7b16b2023e28d8e0680f301dc434884d000e01bc2f68163044a17a4018834100560a9c39984ad011e146cac28e0703a614dc26180df091e257c3d187af2da6027403c978a811f188c5b9800d181e6844415879d235e21746de4077811e058cce6928326d635ec5ac928d0cc2027a037c06f0cc201dc9b580991af62d6404fc51b3151026603b8bdf011d025608181010b49023e941936b16e60034be188b680ef01bc14882930caa058c1a080070e66225c3e8880f00ee17dc4e18d41089211145b98a99001a061c607836106ba048408f82730f2607e43cb406f82c60d04399808f0a3614746de806f101e0d741ce89e0811f01bc0b1889700ee35045b99957277e4a3203bc80f068235ecd008b5880df058c941928d16b2058c941928d17be2dca015c00702c61ccc2f385d9005614e428d806f14d229946338d2d0d22089c1a0828d0cc6023c04c92a333ce0ad4138809500ee027c09187b106c22694409880f031e324c94187ad0bee582c22387950722083a04cc341044e146c3998098812b0a341a082270d22146c39987a70f62025415a80998ff61fe440889f125060d741c3960a812b198c03b809e811f146c2478489030501de03b84b3018101be2f3802b0a72058c693802b02c6179c29c806f161900ae0b1873300562dcc5ac8b0d044e4c346f9402b801a001c3118163005601bc63f808f181e026c6e3818103f652b2037c00d0f3605ec5d4402b8e6635ec6338bf50a3604941139a230fa621ac408853b06c615f4562400782c6001c6bd8b59001a2fd40158c672a4e01bc44f402b800e2d640068bf51af6025434281630bce00ac9258d952a5e23a4037c7d7344500ae5ac800d17ea06046bd81251a5a06640158d950ec61b4422b902c800f250c04a816316e6003460780991b8e001c0374099b3fe2dca04ac1630e6607ac07e868f012a371c3b988df26d62dcc00693eb181d02560f580fd02c6001c5b9800d181e01be6a1818706821a3c54a8a990e6601bc0fd83e9112e1f44b6085f10be606ac090811f089211141108225012a02620f5c1631286364c5ac800d17ea06bc6ca9a230faa1f449ce8c931a5a549c9258c6682c7058c67b41d38a3611344e9815f0a6d058e3478d07089a12b450a8a190bb24adc4a1913b17be2234445879d0c4609b4247885110d623a4261958513a613dc06f815f0f464abc0b1998d0da61a9c68d81d30c2e34720e9c69b0de5058e10682a90451030628d828d06824f0c1d940ab81560c4202dc52f00b65f9c53085950ec60304124816f02661c6413d40c18a5e016c058d7e70b2a519c84640aba9ce547469e405b800e0c2400381d300b6552c006405b8156624c02d80b108222e3c5ac8689095a114c5c7852b062e57a41998b0d116a2e2c0608747078d03065868b37067e0e7c15d91a7170a3f3449840b1815616a43bf40ab87a60f4400680ab171e10442d98b630962413c9de816316a902ae1e8800d07a602ac208840d076e58e459b8b0d0a560cfc1cf82bb05162e140588b8b0d3e1d8c25a8c8a81570a8c0f5823311c6413c1e8800d166e0cf42c1829f07a609345c58895170a1a7c7b18455117a02ac00a80c1108e2762126c3d1001a2cdc1cf83d30d9229dc5c2889d08822282119c3d1001a0f4c1e441eb87a200341e9818b1619074e003954b001a074c1e981eb049a10341328af904660fc439e97d1061a23d4479931110b6207457f93dd048e0c04056829b0c610996aa581eb049a160c206838107a60c7401e922f0266086a126c1eb07a6552c0068315009e08ce355923915f107aeaa583d3001a2c2459983f1073e417c58f840d0546475c0558647289a0aaa0e9d6f5000f0134aa5800703a6090c02683d1011e5eec66683f502fa07ac1bc8dba83d70f44b0081932f7633341fa8233066631f418781eb2359090e02683d1144a01340038dc52f2609320e9d6650099023e0269665000e023a039c51705d653c2026c007009a01cc047cc0b249631f45b7808f01f901ce0068b6e809b492c440804d006a01cc1218b2b08ce2da40e981a111e5))) (q (ReplayFast.packedGroup 6 0x280a001c19500060d4426d8058800b212c0029018830f13ac23a846f077d0016002846d01d205bc0ee4005800a48120c1c187157900162369019026e060c1b891d9000a0e1486a418382de03a464041639ede0694829400f804e003a073c3bf01cd055613b8208826f073c8f641318d860bbc37a40ad89e65d1204cc153005e00fc2408de080fb141486f40798e92148c4ae83c72ce101d6056807500f25f4403e8099289223c203ec0750106026499f8b7080f3020c03c80990d5a1a245c88b730e5a674cb7e81632ec62e144738623161a21443a7857480eb073c0568075013201e409885950b82148ca3c807d0ece28e41d78e688263165434485b116fa505c446885111365d942208553026e447203ac13100f2026425486890e9216543568e0b11ea216c44d84d532e6118c311883d276e073c2d8807512b904c6041809900f204c45bd9409147e23d45c4889b0e8e1fbc364818282634cfc04c40ad82aa02b4aac40c985f6510a056c6890132188cc23813102aa032404186ad00f216bc45f885711824cdc46193090c461d143b284a916f623645c486390c7a18fc26a84d908c602b42db80c1062208043228fe51635060e9b9838a82f70ba40a1846903ad055604185ab02a9058e344866f2df9055604181310e8a2dc43b2809900f2100435686890da24894cc1835731d21104bb288530eb22324b20413181321d142db84030542070c1c588db015d048e3bb94670d46051a090d47925be20f2041c1cf01061dda08fc3a902a9020e08f8123023e026403c869f0d46199425486890b52048434f86ad0d12013c5c28b73000e45b4146828b1692020c1c5406f8b9e01ba08fc11f0b92047c368998302621dec34f86a30cca026425486ad00f21a24090804f063a2e140b1862309421b8428a88c334aa21143a393b52a4e1d745b98b3706e242320b1c85d0eb22df439b8747171618948dc41218d5a2c34be888f510b6226c26a997308c60482098c77b0cca1d8c3a283a92f4e0ca4200875903e216dc11f840329a203b409e41218c465ce47e5411f80f2489204cc11f16ca04845b38745026204443bb877b0d460ca457f831d0ec607c41d487450da2026420085b729a2660c1428d53080608fc0abc0ed19b90556200800a8263047c5b2812116ce048e1d483748243047c5b280790d121aac02797d115fe23d447986a311362074a2d86dd0716188c0908b610d9237f4bfe84a7048e68ac59483d502ad048603c86890d56047c5b297d111ea226c36e86230dc60c34a2d838b10a2013c57f86a333022d7c93a844102420f4c59d83eb023e2d940278aff00f25f4447a88510d12226ca2d838b0d561b8c18686dd0c461a8ccc08b5f24ea110409083d31676546c59488f124b6494c3308e1482431a8c2629562823f01e41698b67023e16bc5ae411fa82e507c446879d0e5e1cac42888e916522d7cbb5844129964f0457f407989ee13e403c8769023e2d9c2db85af010200442e384f7010200445ae84032b0e671208fc2d300f1045e98d97d080f313e427b8b6501322d9c027807915fe5e4c59440998752100404ac00b0bad01e627c8b65009e5f4457f88f10d46492c97a8b3b16b60fac1a087352b721cf4bed404f809e23c4be8404f9ed202640278b7b00f21e0404a80832f5a2cb2027c2a7009e045c08f8117053e037c201840d054e1aacc4f83f10351047e06f84030b062a4c311831d054e1b443c08083007a18c4917944b026645c410d837f2285045e06f84030d565f4447a88f11136496c98a93f3167213e42da8b3a82070a9c02740df87ee037c41892350ad1037e04c80df02062dec7bb962e82070fdc39d80df0206178439d912d16ad040e1fb86ab30a623cc9dd881d15261a2c18e873b06de123406f810312b225540a18b570a0653bc28e811727ae09cc133839882070fdc355985311ea1ff4549868b063a1cec1b7848d31ba10b42148ac10e061c140fe81ff04e6614c479881d0e762b5c1cd93d681bf0eb41fb81b101322a4c311831d054e1b443c0842d085207dc1ce875b009e00f43b0871b29ce040cbd680de820716540d8808308323cdc8158f6d0151037e1fb80991526188c3558b2d165e1cecc29862511e62cc440e93bb0e8e037c1c586c929165ff42318143048e159c388939081bf0fdc3558099165a614c47a868b063a0a2c06f81310d8e2ca206fd4a925ce4cd204cca930c463a142124091800e2e12047c09916f202445bd808f16fa2cfc05f85b716ea0394201872b1ef10266048808f167e2dec04c92428123023c5be8b3f075202445bc837531dd024607285b316ba0ea404086ad00161ddc2db86a308060554581408f967e0244581828d00f22de4047888116ee1ac4bc0409180f22de459f808f01221b043b183eb11022894bc98b77057e03944548b2d0e724d545ba8435041623d434787330716324cb3e9565005501e63558b3f01be01e4c988b0281bf1aac59f8b2d06820fac171409f87d60a34bc7409181220facbc9888116062ddc2ed80e5051a2d7434b95ba81230eac3b18781165a027c1c586c3144a0f5c15f955f20ce59f427a864b012200aa060c5b705d9027e1e28b7c813b002c07c85d681330f941a28b7b16fa2064941918d30c64e7c9f9838b0512196c14886cb013a57fc475809910762ddc214842b0e82) (q (ReplayFast.packedGroup 6 0x1bac37286f12bc200e421a80332efe0dac173829d1ec26484306838b00a2169c7d48f3b0aba2ed2019c0950a26009437283d9086a144400580170c8204fca95864b007218ec28680352bc21bc437598ef065e1b14019805f87c241948f390bf23c2689408d40338c82192c01983db0596017cc7f40338c820a641799901087e08542704025812a144c288800b31de0cbc2868017006a44742aa80250506077437786e9007211dc07c98eb006605f405080510b6e0224b3e849d32e2455c298845c811309141f080888143025428983d90a1a06642bf850e811345ec8f591e7217e47748f09a251df100ce00b80950a261444197800b223a155401282830072143401a81dd08ee1ba407c803307b204f404484350d8a100a044c0950a22144c01282830072002c86a8017065e44742aa850d006a077423b86e901f200cc37798eb31de01442db81f507c602241c5849d32e2054447388df275e48d420340898dd21bbc14198ef065e0f643688327081a091426683df01a500ce04a86ef0dd263ac00598ef0a1a0f64bbf8861011200142db81f3064e05241f8818e804b02540058017006a0094bbf803303de5932019c0053496653c88e8555006602541ec815b20fa02848ac913122ba429413880ff0c2645240e981350d32037409880e6814348a488d81012d46028486991cd241e0384b9187cb0aba4872050c48f014242d47d891bd0f9e5c8c2ae91c0814309c4070813524210096d258017001644742aa803301420092019c02f006602e483797232321028604a85130a22002cc778017006a50f4b26816b014201442db8a5502964ddc3068113079a071c8349001228a441c8ff815f08d50096005911d0aaa48b4005802504e209b4133916f0c02461a012c00b007e056c04a80350da200947fa813502b2124c3058633091e1224906403f807e3d020acc00b1fea056c7ca90dd245263a49eb41358da25c8c0e98f950bce120cad1402582b6456479491311fce123c06b973b27ae44f4b918ea0802f0f640b88017012a144c28881b704fe002c029832f03d65a4a00bc17107b200d400b96930cee04d41d296191e5600940db845f0df600a4bf884a50b6a11e2069c03f22f647ac8f38f8523ba3ff40ac80d30445005e0f88f5b017214bc0b883d9006a005caab833905f609241e0864901a2081cb2c837306e20da42a493f922f646cc8f091e7217e09a4097401787b21d4c37d85130a2201bc00b41f182e200d414180f5005206dc11d833903764124b3397e7039e0c2401a80510e363d6c89f89b126063f7c047401783d61a6495596eb002e34f20f5c32f027e05c41de833b1e5e44fa025c1dd09ba09e43a3804b00aa01b470b41dda32213741ec80350a221434238821708760d520ebc52f31de0f6419c832b24d607b433683571fe6689207cc05304fe1edc1ec97170a7e03e4288910506aa0cbc15c821283931b0cb3e81ed0475060e2ce859b060a17248704157a56e0982008c595002104864b78402822f189461b40798e9201e409040db81b62c9c03a8b33022e036c59484b1019266e459b4117806a2cb206dc0db0b5a2cb206dcb2701b62c9428e94150f3a23dc44593bb0a3a032459b873b2fa20fac5999355121a2cc206dc11700de055c59986c101b62cd434d83090de62cac59386231286060a06dc15701b62cca0c1cacb165d055e0ab8b3510160324be88b3682af032459b804f24962be208bcb2702ae2ccc0648b37022e2cd40278ded15f1045e0ab8b330d12032408b8b3681b7032406d8b3682af032459b98ef166a036e06d8b310d6200d45938ecd1659036e56580351eb62c9c8ab941f165903260648b330b6601d459340c981762cd406d8b2b0eca02fc3a283c31a8e1654064813e81b702ec59a8781035d02c65ab80751719024e6f68083012607dc058809303ee633c04981f701b6406206fc0830ec60ef404f8499227d036e04187770d364b2c032806b258e024c0fb877b001a534415640b1af96131a055c08305ca175a049c0ab0126457c0588083093e016e041877b00b61e82058d15f0156036c041800d013602c4a3397e708c2051ca1a804c81b7020c56840b18106667c00680b08157420c8af409f810604cc09d80250a4e29f2041c77b2dda0f443bb869b0106027c06d8c551a52026c0558be103f616240cc8f4d2b1243b206dc0830ef60f4405581990885027e04f80ab01061dec1e896ed0332060c88d409f8156020c3bb869b0ef60f44b76831d013d02ae041877b07a2325204fc199007a48bc2c997f12031020eb76809f01062bf4027815716b1020e3bd96ed013e020c2da83d10156100c0cc8fb30a02100c1d7818d01be2af2055c157013f5bb43bb869b0ef60f443b18b55168a2c2406d809f0b6e16bc17681990156584c047409f968a10dc5c7809f0b6a2d8a06dc7770d361dec31096ed1612519c5c083d1168a2d543b18b6f089a60e490880db087216dc14b8b8f0e6e0faca4e41578eee19943bd83d12dda1d8c20097a70b660ea41948d530bae16dc04180c106ca0e9c0f884e1218a08fc0cc81c902ad074eb13952b0df5033606686c1062506ae3498a2883533bb420141a7800a3c9202ec5bf00b9030e20280c2834b09d41084195800e30820c7d1f723fe431c83491f30a6a046a03ec383219101662dc876500fa) (ReplayFast.packedGroup 6 0x2e0a05bc0071a0902d600385aa8157001c1ed4025b1d20092045c007302501e60948f60806f060401b4043a83656042eb4005800a04f2000c0070b5a0c6c2d8800100f204dc03d804329a25d2c830407b826e534403d9073319e15e479b407bab7e41b479b40798b6200040cc8a3902fa01e42d785ad0b624a7403d93291fc64e543ce88e929fe4f0430b80ab011600d45e7408b869a0be404540ab8b6200d460e408b955a2e8c30d8ba480f7300c25885a30f3a23a4a7f93c10c2e2f4c5d48aad1841000600380ab00020c6c86a80b7000e156c2d880ab0636000486a911b020a0014807807b0b5e457c06a96af0f9a1eec05a82d7083a48141fa808a816f446c082855b0b9a172c9128df7245102ae00380010636008e002896e8003001c2d8831b013216bc0b480230002079c20c920480f3001c18d80ab0b1e16c42d78c2d0b5a001c600817917c601e4456890117a102ae00385b10b5a30042d78c2d0bea3032052c0070195027e00380b88127001c04983190469024e00381c5182d009e39986fc803f061c17f4013b02a064c0094003804e007c001409181fe2df2045c3f32fc5018e46f806281071ce408b405b85ae040a014c3e1000f073c00383a90052020ca33805b000e022c04f857d0b6e16bc2d984a326660204bb880930121027e041808b2d7e519c02d8007012a16dc2d984a32a564cccbb880a501271a6c35f826f0ef9022e04180070b2a5bd418489db0b6602541dc99830222037c69e4029a8ce022c04985950aaa156401480948127001c04985c90b66027a052d8e916de01d407e409f8106001cc77881710a9024e041946700b6001c2eb857d0b5e0204c77809196de2d540528c8f27f9022e00380830b6602ac17280910612022a048c05b000e020c2db8403015659c409c801d2e5e3bb202dc0bb00b5022e07c80de80b7022c003805b0106062a045c1cf000e16bca338083012636240068cf317e203942ec87330589016e08f800781ee0eb400385a90b2a0c2409f805b0bae037c0b8809f1389016e2d4999f00b501361599431285d001e07b83ad000e013406d8b51009a001c045924b15fa03c45aa98ef0b8659a4025404d800e03dc1d68091009a02dc95b851b000e03dc1d680db191e08c2026c0b7000e2dccbd080f7000e013459e40b7839e02dc069800701ee0eb404887770d46001c07d837f01ff013c58140fb8eee1a8cc77800701ee0eb406d8b811a4e2c22069c0f7075a00d442e81cf0c4616c495b8943032a2234091898d183902de07b804d0117073c0694007817603dc1d6876308ae03ec00380fd0a3603fc1fb8a11016e022c67940ff81ee00345e18125039e41f207dc1cf012503e60b980fa81ef073c04140f196b2013c57e40ed8da20f22073c6410b86012a070c3cf026d0376a1d800481b367d493f985280c71dbc3b887030e0a195403183b281a7020c8d540c3868a0fec28e926933ea1474c8e40698d9a030a02cc74d0eca135c2c692ab096a16f402c88550eb201a408440d18ece4fc4076840b0199032e1ee813681730f6c09b40a1837a045204fce230e8e166204cd51d2025022600b886c80d315241e0405f8afa012a01cc1750071012e00b8760804700e401185cb10a9008e006820901d25f9cba080392fe2172c025999f2ce204cc09d810d021e008c02f8545049212d43a3825b00d23e9c044841c80d316a404f405f80460034a5d841900be095c972825b060e1d1c33e829680bf113c32c404b826e0034bf880392fce5d04104816d0b96012c02f806881130f8410f85c080d300341f080e900d21b64566846c80d3107401e91d9083e481202fc0390b960034bf897e72e8208240b680f700960f6c1f0875d0532017c699917d3202090420e97e480bf1d1c3b09a550d420b3c2fe8f5f0b55012e3ae87610e8e073cc77946734a900fe19a8460807300340aa4033972600f2014c5252d29001e0038d8a8033005c00c875c804b21dc07e4019802e1d84324864b040a00d43a285c0802f00940ba801707b200d4014850d0d822b2c2d9803300d2019c07a820701d21bec638863b0ea65ca40e7850527f204fc99982190032107430681d703822eca019c1750b6a0822014c1cf004a005c1ec80350052019c28980f501de081c0748d330df6141431d813f00660864270950308da0482019c0f51a661bec09f875324d618ecaf080e901de0f6400c8039006600fc0ec84d70b8100fe7cc81a7084223842698cbf196a113466140338a0a03a407780f501a218340ec905b0066058c87940398a0a03a407a80d108060e2c30681d9206600cc8568fed037e43ca019c26305b6402c8028fad01323f02014c02502ea005c1ec8035047644742aa8033086a029c36186bd004211e42e686fb005203c4252805308bd00ce01281750412076c0198017004a05d411d82090b6e63bc01a805100720a0c02581b70376077c0f0803f28963a8c956825d00563fca01fc03f004a05d414181b7037600a423d801700be0a9c0e4968306b252d40e39069200247ec901919b23fe3e340af80d904ce37d202fc029303a032c1854039802e00940ba823b223a1554c7780350412014437d8511036e0cbc52a827f09ba014c53784772a56017a019c02502ea07541044025802e0f6401a80950a261444286800b31de009431d864b0ea6)))) (q (q (ReplayFast.packedGroup 6 0x6340cc9090810300ec2d78047007202040e180c08103023c01c8ec916dd01fe03f80470d6e00e429e801a80ff011c7c9807ba67e2d52023c039024e00e41a2804700f62d8c494807e80f700e4023807a80ff24b45b383ff00620e2c20994e9080501ee2d98b8f2bfe237c94198630b6616d41d740718b6a100a023c0a5007200ec0938b671596011c5c297a90715011e286917c80771d1400dc03b003601c409280b9008e02ac03d85950ba262e4927813280f7005c3ae4071803600ec01a808f00e22d44023862b01b5011e023807e80e3006c03880db008e172c3ae4047802e1d5c1d2859b0baa011c37d40718072185c46f936b00f600eccb88035011e12ac1c5984f00e101fe6a3803b24d61d743ad85d10baa192c0b2887680f714342d9803b32e200e403d8b850c2e237c941807f27e62c3203fc5b3003600d4047803905b205d42cc80d480f700e42f780a522fa0e2a00dc01b0a1a02542ce82d90149006e01d8035011e006c5a88125248e2d2a00dc03b006a023c01c801b025212a405c85d90d1e01ec1c5807d022e16dc2018199039e58ea03ec4a90d6e0faccc588f5303e04ec8be967d09ee188c31d8557026101ee14786bb07ce01ec458819d022d01ee2db8a9f0805006e01c8693003601c41c585ef07ce2d9c2db81ab080501c61ec86c300e22d7c30b88e719260294021c0f52f6659f200dc69307b200e409b80a50ee202ac46f927907161b0c8be80f52cfa07b4140801b00d900ee1ec87b700a61904955849b2aae1d6c97494a706cd00e609a8043056201f401c8b490eca1d142db819908060c444b24039807601f4047807f0e8e2d0c01c8b3b08d204d403d8081168a6454630935111e6188c166942f167901ee03e808f0e8e2d0c01c8b3b026a239c1c693af167a165403d408180fe1d1c5a18039026a035c30b8b4080ff00ec03e808f026a351c03f403b80722cec03e808f281223c43cc803b026a005c59c85952dfa2cf203ec039006a00ea03dc03916761d743b087490c46236404740438072172c00c803b968a01d40564039826a16cc5a485ad011e16d420197d3263202b2019c74511b500c672f85b709ae00c49de85af0b66073c019807b0072010c5b14039816600ec01c8b8680f70e2c021c18101ba418488d8e4b00f500ee059808516f200e606e900e8067073c01893bd0b5e16cc5dd8c2317fe305417680dd240a403c1708eb5309d00c62db80430b5e020417680a10066002c0189018806716bc02193bd05da602c019803b2fca52d4ac3825f007201f201dc043301600f417685b30b5e4ef418b803b176a2ee44b484fd17610286097804305da602c0cc80a1007252d401940a18b5e392c9de979f014100c62d780810062025407781cf277a1d94c0592c51d4a5d04bf382d50c9a1d1406740318086173409785cd039e0bb40189012825f16bc0408043025e16dc00582ed23da633ccd29a40825f16bc04085b700164ef40b384a32fca47b4b8080a184be01f2021c5af0102073c2d981b1008602849b190608087010cac0800a806716dc01940a18142561c7df412b831e50ec1e6407b80f60282080c029026d03d6361869d22fa13bc01540f3895a323458d40038ece0f3c00140e7879e036a06ac1171d922dca056c0591a5a03540568d250f0e185a056c0591a5a03540568f931a5102b656580ac81af1edc02980e70c824b7c95690b0815b01646968d1f212a0352053c63b0096170c9024085849e1ad40bd405980b2039406a85b31a3e021469480bf248e349202cc0d5010a34a42dc80bf1a3e349402c868d014d02162d98d1f01aa1a1c04280a79c2203f2042c4010b661d143ae9559050e0214bb48bd5039e27fc59c40858da200ec18b803d33ae5774024809480bf03d4af14045867e622a017c62300bd00868f6901308da164cac480ef109600f415382c705920af4053856d00420214017852f1da23c5488d907d201e460c24b810101ae09a4097804502ee395c24d816d0bce5bac11791d90fe205740954045a0fa3c54297922920ae11ec245848108b6489490f80ad09c900be236901301de029c010884b0ada47b4ac482c7054e164c01e911b20fa403c8c1802f01ae09a409780f3008a48a40af90570f4a63a43f9845f0bce08ba079c47b08b24844243848501e504be1ac835b00724762079d2250baa48a2018c00104d6059c86a91ed0b2600f472c915f00624e644a440319096403c2c9803d01ae14bc00380f30b92138c0539229058e00848c1972d006209a4097921e81c7056c071418f853e52da0c5c6173272372a008c04f0275001e0038010830f001c27d40b1800e02c20bcc007058105ce00381d082e3001c7164051800e01420b5c007315505a6003989e82c7001cc0c415b800e30ea0acc00713350556003899682a3001c4aa414b800e305a0a4c00719a904fe0038c00827b001c5de413b800e2c2a09cc00716f504d60038b468267001c5b84131800e2e22094c00716c904960038b568247001c5c64121800e256208fc0071819046e0038c2c822f001c5c84115800e2f8a089c007184904460038c28821f001c663410d800e3752084c0071b6504160038ce081ff001c6f340fb800e357207cc00717a103de0038bf281bf001c67a40d5800e34aa069c007174d032e0038c1e8177001c68940b9800e) (q (ReplayFast.packedGroup 6 0x2d61fc8002816728d400140aba3ea000a052c7b70005028e8f8800281431374001409da792000a04dc641000502263618002810b1b0400140838d3a000a03dc699000501ce368833280cb1b44917405f864e000a02cc50d0005015e196800280a31bd400140498df6000a021d04f0b66010c00180490b6e015c646805080af1a1c0048ab70b5e2ed2028c043071607940c285af19810126021810f07161e042db806d03f607940c088910fba217c2d78148803b05340a780650039010e16b800308020c5c01e803b80be0274af14039af3e0902013c6850105006600c8094801b17640134003807200ec0218003030200e4006803b00a2012401c869300b101460018039001a00ec3b6877111be4dac0c285af1a91003601d800d014500ee00680030076026c5c788df26d606140008dd680770624001400d801a000cab48038801b000c39e84092a1600e2001c0390112028403d8051001a0214052873d00760d34001807318fa68a49e08ccd11be238c9b599f700ad029601d808900f600341a680510ece12d2050c03b011201ec006834d014201443b38085096a371203dc07b16c616d4044403b807616c4044403b80760222050c5b7011101762d7805c811301ec00485b300f6002405085ad182901ee01c807b010a302c84a8c2b0b5e3054c27888d0f3a4ebc47486172ab230743118639011101ee2db80390b62014403d8b8e8147357c01c809b11be4a0cc3d8042813755f401c408991b2308a02ec05d0061021604480850146677401c4089810a022405280a32b16026a052c089036202148b18039010a028c39e80890e5a551c32785068137026c01c872d24c232140c594ff0179021601c809b01122c3c05280851a92413c2d98cd30322368a052c0a5013602240d8852f0072006c06487450b660f1c5b19503047a605401940a58136022401c80a5025a2de2052c18134461f443ec936b11d62a3204dc09b0b5e028e0448d932a7200e204dc0392196022629780390136028c04485af1855028e051852f182a00e47648be10b66002482780a518465fb44f38c1c814b2f848278bbb0ac23052051cc15014300e418c8c2a813700e429785b10b6e01441a14039807200040914039807204440288122807306c404d803901fd026e0868161024500e62d9874502120434088803107c6050c28e84b10072103c0828123016606040e6403982861d0c01c80fa8017163c005409383d250ea00ec01d018d01b6007811a80c700cc0694049a73a018a010c403004255ec46f936b009200d40ab40218042012401a80e501d60c640d7806d17e900860248035006e100c9e088df26d6024c04d80208093004c0244021816a3e84be580208127039418c984f17ea023e2d980088093012401a83f10632024c5658f5b182222cc6094049806a30640f18bf4803316cc00c402f8eae005a007c08f005e04440b18745001e1004071803d1aa6073c11c86712bba012405185d6801f032c0178111011e04f4050816311361abc34286df0c4626cc089983f317600f49de95dd001e4b6a050c88d0b6600242d7984f0295023e2d9904f0b5e052c00481152502100a017c013023e02fc06580f7128600bc89d406d8d7e07b43a2818300d901c62d68008809754cc201400980e22f5c1f2813f009600245ff407180962ffc09f808f178a0284601904f01c2040c03840a180962ffc7c9813e811f012c5ff813f244e576c5d888df209e48d4be88c02809700d45f38bf900962fdc7ad801317fa4084601404b806a2fe45f3813f0e5a5bf428c88e510d6023c025857d298614dc8518bfa811f04fc3118641111e2fea044c5ad011242545fb40898b5a1cb484a83f12dce00d45ff407f803662440a681a880fb00cc03e80310822029203ec03302e62c3201bc033006e00cc01a805106322c0a02ec05d003500de2db844b161900ce0198037161a00dc03883f700fa01fc0448afd03c64c649aa8f5b1905022603e807f006e2bf416981e3190901f603883f7218200dc580403380fa00dc038803107c6006c58080330b662bfc0598e110d76504c32a86830d0e13dc4028b09061a288a01bc071006e06040188137014a0ee40e7911a806f01c401b80710302022463f99d118cd0226038807f006e3224042c51d030226642d0403787ee00da03fc07f01031d9c0e7838e80ff0004021407d8b5e02940e785b3006201c48278259026e0ee403ac96f2b022592038c07d173a01d45cf80711752004c2d98ba51bde2e6a03ec07f00e22ea439690870ee6237c9b5882500f901fe0388ba9017e2e943438e1100fb16cc5cd407580e216bc5d4407186322e7c84a8b9b07e201d45d1939511e21e6403840758e7a47bc15b8ba5028e1cacc6e4071aaf62e62023c3b9026d004e2ca80888007004c3a480028077014400d4021835a008201cc0c31d7a67d200dc0430036045c2d9803b0161006e021812500721e04023808f00e202c4094801b0e8e05e4098838b0bb601f2038c04700860494047803907d6010c256851d00e2048c00d87470b3e484c0984071811e12b401c83eb0d5603640384047808600d42d680b08087027c03f80a5007202040238b8f2f220f645ac957b170a239cbd48c9300860e2a023c08100fe011c267807516b1020604080c10e8a16bc3b2886d09a2023c01c81b10286) (ReplayFast.packedGroup 6 0x67a01dc045001200ec026c0db2bb60684472403b8032006c0048039296a03b400a8017053e0c741e6803d00ca55e401d8f36808b006400d804300722df200cc01b0b5a01142d8808100861a1c09b801916e638445b3404ba44e036a022c5ad016100fe49d80b8807764ec08580a88073006409b403182e601440b980092efe17340188033aa3a3cda018d77b0b9a08b2015c5d7000e3db2013c3310bad007ea8680da803b09f44f980488007020c14a80f500be03ac07d801f0192000a00cc01b009e4b4406d83cf0065005e013807c800b06c404c80048027004c08d805c802700242d787650e8a073c00b80130332006c1888004802f172c2e680188027413c0e785b30e8a004c00485af00621d9400b801d016e0f1c188950300e9005e00480170eae59342e48049206201e200ec009226a00ac7fc8093003a43f40d990b8805700240da81b921fa4d8c85c4015806604ea007c3b907760f3c04182990ece0344425800f0ce60054066945900ce041401c8108802b017c01580c1020a4b72007c2990ece038c05a812a80175bcc38e4009801e002c00a803b008600fc5e995db11ca2044004804b181d0026005803b008600fc00a8bd3244e2efc14f95db11ca20443978045023a56b410e88e71136324c3b3804d0012308402c8053184d016601f803b00861d9c00a8bd30016576c47288e71136489c5df872f102256b410e8045023a0a7c02680091842176446f874704a63dac3118ecf08825ba460c964f0a2e1f9a029c00b0e5e5484afd851708821f9a004c00b0d0e2474d1e86a10c460b745fa81cb0dbe1b74004830d09ee01a41679725000d013600a81008077005404f402185ae00ec1fe4015802a00840268be5015a02bc20a8030809b003c01fcf930015008609b800b00420f3c031803f004e018c18e803d009a001a01fc403007e04dc1e78063063a009c01e806500a64064b1a901280a75d24ae298ce807f014c00a800b007e16bc5f2909500e1014e00a800b007e2f6c18c8be5015a1a4c55b808e807f002c1588137079e018c0108027863a043401e40158806427c005400f8042002e036873d07e2002c08f949d01ed002e01f80cb00da100c00580f9001e240428e80090b5a052a005c09d069a002c3b380f700da12d4087814b2042044a007c06d0e7a283c47880a6801700fc065809d00da0fc439e931711e2002c07c8a0f0a2e003c08987670e8e0a5c1a9806d01f25eb403182990e7a0fc498b88f3103a68ac12386ab24720c3405e95eb2586094c42583b705a1003e03683f10e7a4c5c479881d01f255dc4788a0f020e68ac399839f067e204447a889b275e05640aa80270c4a0d1c12583210f5211fc2af814502a60d7a005c09d0ece0d3400584b5029601b4355808a801701b439e83f1262e23d4649803f0196047c00a81130016188c00740158c4a003e9da80f68017002c007809d069a01b401f87670e8e1b2400a97fd302a034c9698f7f073a0dec3af82fb2ef1003e04e800f083a04f4a5a805b01a500563b3874706d60d3414b86c9114a5ff421e8255002a0234028d4d1026d002e04e834d001e01b439e83f1007e032c342830d004e30dc08986230e8e0144a5a80d300e6019414f825328820f3406c80dd009e5714161800b208d014620e82f700ed00fe036873d07e200fc98b88f500c2034c44d805101ee01b401f86ab0b5a3b340a54051801266d407b403f80c2034c04e876700da0fc403d805901f20d3405388f910760294029809b046e028c0448051073a02ec9a681a5233a18642488323007d02ee050811301aa035a028c429061a0142051c06d0e7a04f4ae680bb11a90166069806d07e21cf41cf923b027a028c12393dd103a0162053d84300d9028e044829f00f601b405081130d6248e4186800301a20412030c137013a2ab407c839f0ece003c036840300c20edc20e805910222074a999a2b023e091c69f84b50226052c358808b9d9a03da02cc06d07e220d447984291c1615a49aa830d0d6e044c00480590185018604e8aad01f20e7c3b3806d07e21cf403093dd103a20d447984290ad24d54c6f830d022604f407780c280c3027455680f900da091c030830d24721ae435580c102790186123809d155a03e4350806d00c204f404586b924720c5c0514061813a100c03680610d9a2404004409d813a04540368a73030e006a04ec00f083201b41f880a7001e01b408a873d068a56dc09e841902261ac4c98978100c60a2404180c1013a017c95699268177028404540b78b5e02dc021809e816f0e744368781017e02dc081915701fa507c1cf8d00816f02fc1ce886d073e02ec06f80b7227650b44a14003b2c6000a021c6d1008500ee368803a806f00dc001411bacbe000a00cc019000500860108002805f00bc00140a7814e000a07ac0f50005035e06b8002809b1b4402641118896000a009c0130005005e00b800281a30344001410f9eb6000a066c0cd000502c636880b0821b1b44bf94109b202000a082c203000500ae0158002806b00d40014103835e000a07fc1ed000503ee0d1800281df066c00140a98da202a2075d17d0005038e25c800281bb1b44ccd40d98da2672206acacb0005033e16c800281931804001405380a6000a063d191000502fe05f80028187623400140c1b2ce000a05ec6d102c5))) (q (ReplayFast.packedGroup 5 0x5e0b98005002205cc0028001298204da000c00102e600149b18009002e073c83040178b9605cc00281cf002a03a442580872eb25f9c99981970232155422c8024800b05cc0e78009000a0004ac38022802b17340b9800900de00c4002401180860662006c017003e045c008803502721cec28e800d27c6005409480d50171005600b8011024a007c08b803502721474a0a879d11ee1cec0a881210f164d5432d81311552043c099400d801a002400b801f0812045a006c01b002200d400b800d069a007c08b80190276004409c873b07e200541c588d5048e093c0508130802b005c09c851d003e045c39d88e302fa22242da8128801b005c06d80150272147400b801f022e1cec00c813b0022003405c80d5128204a200fc0110025006600d80170022006400981168033005c14c87670022006407184df09da031c09887390d62005c0928011010a020c05581cf019e02cc07f80570b3a00bc02a87eb2eba05bc2aa81328033004400b8129006a356409c4017802e0c6400c8015002e002446780e4803316d400c8015002e039499f8b5c8033006c00c801f01c2036c39794a5002d007e0088036803305fc00bc011002600d40204015806a004600d8015002210341c580ed002e04dc91380e6802f006400d8043022e0054008840d071604e409280210b2a0dfc0994011802a006c0218017003e045c35597d111ea226c008817130021b7c81f838a8023006400f81390a3a006c0218117002252d406d97d111e61cec00b812909623184299813102fa05ac19e919f007d007e00c801b0086007c14f8039012205a40be802c8073006400d8043296a036caed88df25a22df4472872f002e147401c817d02d60cf4c2080972c9e2e2c5c286391e2d00e600c801b008600ea00fc01700360e2c07688ff296a036a00bc01b002e007c1c580ed296a012a00fc01f002e005400c801b0086238c0be8039296a036c968803b96fa03cc5ac40398032006c00a801f11c605f400b8043012200b607980f0803f006c021834d0e36188c7b5806b22e6512c01e86d504f2005c08082390532036c34392d12bb60c5c5c288e70716189444d96091715005e31180190036010c09c811700221cec02797d1296a23cc06d881d002e3f6c8b9806b04fe512c1f89a2b2aee45fc01e814106420c5c11540178032006c021811700220a6409c83cd02fa00b409240158032006c0218015022e5f44479881d001204e400f801b0086005408b80e10021005600c801b007204dc01d83b9008a0f3c0768015002e0c7401e806505ea01fa022c045009a002201dc019003604dc004803b069a65041dd80db203a) (q (ReplayFast.packedGroup 2 0xa003c419008e0012001c005001600443b38111006a00249b18007018a3d84be580030839001e002800b022200d43b3884b30420eec007803100520254003801d0b361674a818c39004e0122008cc9b0009002e00a8173039e00240028011002e025400c91ed319e212c0054019802a005c00281cf0055) (ReplayFast.packedGroup 1 0x1a002c0008013000500060088005008e0002001c375001604440028003021655ac00480070066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39382 : (runProg 6 (evenMask 217) (s39382,get4 s39382 0) p39382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h46 h64 h78 h91 h96 h102 h109 h111 h112 h122 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s39382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,(R Z7005 u46 46),(R u1 Z8 1)⟩,⟨(R u32 Z770 32),Z4270,(R (R Z7790 u64 64) u128 128),(R u32 Z770 32)⟩,⟨Z1568,Z5010,Z1568,Z1568⟩,⟨(R Z2607 u122 122),Z6006,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3727,Z7173,(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),Z4551,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5159,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),Z6330,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3926 u102 102),(R (R Z7358 u30 30) u46 46),(R u1 Z392 1)⟩,⟨Z1176,(R Z4758 u78 78),Z1176,Z1176⟩,⟨Z2042,Z5373,Z2042,Z2042⟩,⟨(R u57 Z2916 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u45 Z603 45),Z4082,(R Z7542 u46 46),(R u45 Z603 45)⟩,⟨(R u27 Z1343 27),(R Z4890 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2246,(R Z5676 u102 102),Z2246,Z2246⟩,⟨Z3211,(R (R Z6838 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R Z7058 u30 30),(R u65 Z30 65)⟩,⟨Z873,Z4380,(R (R Z7832 u64 64) u128 128),Z873⟩,⟨(R u32 Z1612 32),Z5046,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,(R (R Z6098 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z251,Z3783,Z7196,Z251⟩,⟨(R u117 Z1065 117),Z4602,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),Z5202,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z6402,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z452,(R Z3996 u78 78),Z7402,Z452⟩,⟨(R u32 Z1202 32),(R Z4782 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5522 u102 102),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2941 121),Z6716,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z653,Z4119,Z7625,Z653⟩,⟨(R u32 (R u27 Z1399 27) 32),Z4915,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5720,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3341,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z914,(R Z4469 u102 102),Z914,Z914⟩,⟨Z1712,Z5077,Z1712,Z1712⟩,⟨(R u124 Z2703 124),Z6174,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z321,Z3827,(R (R (R Z7256 u30 30) u64 64) u128 128),Z321⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨Z1940,Z5259,Z1940,Z1940⟩,⟨(R u117 Z2835 117),Z6486,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4025 u78 78),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u27 Z503 27)⟩,⟨(R u57 Z1242 57),(R Z4820 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z5547,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6767,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z717,Z4166,(R Z7669 u46 46),Z717⟩,⟨Z1485,Z4938,Z1485,Z1485⟩,⟨(R u111 (R Z2453 u109 109) 111),Z5778,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3413,(R Z6913 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,(R Z7128 u30 30),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R Z4505 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u102 102),(R Z5133 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2735 53),(R Z6254 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,(R Z7297 u30 30),(R u4 Z351 4)⟩,⟨Z1146,(R Z4735 u78 78),Z1146,Z1146⟩,⟨Z2007,Z5308,Z2007,Z2007⟩,⟨Z2882,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z563 4),(R Z4048 u78 78),(R (R Z7488 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1313 u30 30),(R Z4854 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2210 u47 47),Z5586,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z6789 u46 46),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u111 Z741 111),Z4214,(R (R Z7750 u30 30) u46 46),(R u111 Z741 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z4975,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5862,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z6938,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R (R Z7026 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4290,(R Z7799 u46 46),(R (R Z805 u78 78) u96 96)⟩,⟨(R u27 Z1572 27),Z5016,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2611 u122 122),(R (R Z6026 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7180,(R u65 Z213 65)⟩,⟨Z1023,Z4570,Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5164,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3975 u78 78),(R (R Z7369 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1180,(R Z4764 u78 78),Z1180,Z1180⟩,⟨(R Z2056 u48 48),Z5384,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u45 Z612 45),Z4098,Z7576,(R u45 Z612 45)⟩,⟨(R u27 Z1349 27),(R Z4896 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5694 u102 102),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6849,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7063,(R u65 Z34 65)⟩,⟨Z885,Z4386,(R (R (R Z7845 u46 46) u64 64) u128 128),Z885⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5052,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2672,Z6114,Z2672,Z2672⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3789,Z7218,(R (R Z279 u78 78) u102 102)⟩,⟨Z1082,Z4614,Z1082,Z1082⟩,⟨(R u53 Z1874 53),Z5225,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),Z6416,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z462,(R Z4005 u78 78),(R (R Z7422 u64 64) u128 128),Z462⟩,⟨Z1215,(R Z4788 u78 78),Z1215,Z1215⟩,⟨(R u121 Z2123 121),(R Z5528 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6736,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4125,(R Z7639 u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1441 u91 91) u96 96),Z4920,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2386 112),Z5738,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3355,Z6886,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,Z7087,(R u68 (R u65 Z117 65) 68)⟩,⟨Z924,(R Z4474 u102 102),Z924,Z924⟩,⟨Z1724,Z5084,Z1724,Z1724⟩,⟨(R u124 Z2709 124),(R Z6194 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z329,Z3831,(R (R Z7264 u64 64) u128 128),Z329⟩,⟨Z1122,Z4705,Z1122,Z1122⟩,⟨(R Z1948 u46 46),Z5267,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6494 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z541,(R Z4030 u78 78),(R Z7464 u46 46),Z541⟩,⟨(R u57 Z1253 57),(R Z4825 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2169,Z5555,Z2169,Z2169⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6773,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z729 u47 47),Z4174,Z7680,(R Z729 u47 47)⟩,⟨Z1497,Z4943,Z1497,Z1497⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5802,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3422,(R Z6922 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3707,(R Z7141 u46 46),(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R Z4511 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,Z5138,Z1782,Z1782⟩,⟨(R u117 Z2739 117),(R Z6280 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,Z7301,(R u68 Z365 68)⟩,⟨Z1155,(R Z4741 u78 78),Z1155,Z1155⟩,⟨(R u111 Z2012 111),(R Z5352 u102 102),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2895,Z6582,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z577 68),Z4053,(R Z7497 u46 46),(R u68 Z577 68)⟩,⟨Z1317,(R Z4859 u78 78),Z1317,Z1317⟩,⟨(R u111 Z2220 111),(R Z5658 u102 102),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3158,(R (R Z6805 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u111 Z746 111),Z4234,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u111 Z746 111)⟩,⟨(R u32 Z1556 32),(R Z4992 u102 102),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2573,Z5954,Z2573,Z2573⟩,⟨Z3477,(R (R Z6945 u64 64) u128 128),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R (R Z7036 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4305,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1595,Z5023,Z1595,Z1595⟩,⟨Z2635,Z6042,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3741,(R (R Z7187 u64 64) u128 128),Z225⟩,⟨(R u53 Z1041 53),Z4581,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),Z5182,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z6364 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3980 u78 78),(R (R Z7382 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1186,(R Z4770 u78 78),Z1186,Z1186⟩,⟨(R u112 Z2073 112),Z5389,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2928 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z637,Z4103,Z7586,Z637⟩,⟨(R u27 Z1359 27),(R Z4903 u78 78),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R u124 Z2278 124),(R Z5703 u102 102),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3259 u128 128),(R Z6859 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3614,Z7069,(R u4 (R u1 Z38 1) 4)⟩,⟨Z894,Z4398,Z894,Z894⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5059,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2690 u60 60),Z6134,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z291,Z3799,(R Z7228 u30 30),Z291⟩,⟨(R Z1098 u30 30),Z4674,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5233,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2817 53),Z6430,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z482,(R Z4009 u78 78),(R Z7430 u46 46),Z482⟩,⟨(R Z1229 u96 96),(R Z4794 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2138,Z5533,Z2138,Z2138⟩,⟨(R u57 Z2954 57),Z6743,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z705,(R Z4141 u102 102),(R Z7646 u30 30),Z705⟩,⟨(R (R Z1471 u30 30) u61 61),Z4926,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z5746,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,Z7096,(R u4 Z158 4)⟩,⟨Z940,(R Z4480 u102 102),Z940,Z940⟩,⟨Z1735,Z5105,Z1735,Z1735⟩,⟨(R u53 Z2722 53),Z6214,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3839,(R (R Z7286 u64 64) u128 128),Z334⟩,⟨Z1126,Z4714,Z1126,Z1126⟩,⟨Z1981,Z5279,Z1981,Z1981⟩,⟨Z2859,(R (R Z6532 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z546,(R Z4035 u78 78),(R (R Z7473 u64 64) u128 128),Z546⟩,⟨(R u121 Z1271 121),(R (R Z4843 u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z5573,Z2180,Z2180⟩,⟨(R u124 Z3086 124),Z6779,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z733,Z4185,(R (R Z7687 u64 64) u128 128),Z733⟩,⟨Z1533,Z4950,Z1533,Z1533⟩,⟨(R u112 Z2493 112),Z5809,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3451,Z6926,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3716,(R (R Z7151 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),Z4530,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,Z5144,Z1813,Z1813⟩,⟨(R u117 Z2743 117),Z6298,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,Z7321,(R u68 Z372 68)⟩,⟨Z1160,(R Z4747 u78 78),Z1160,Z1160⟩,⟨(R u111 Z2021 111),(R Z5358 u102 102),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2904,(R (R Z6600 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z586 68),Z4060,(R (R Z7511 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1326,(R Z4866 u78 78),Z1326,Z1326⟩,⟨(R u111 Z2228 111),(R Z5663 u102 102),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u111 Z750 111),Z4246,Z7771,(R u111 Z750 111)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z4998 u102 102),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2581,Z5970,Z2581,Z2581⟩,⟨Z3493,(R Z6972 u30 30),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7049 u46 46),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4311,(R Z7823 u46 46),(R u65 Z851 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5028,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2659,(R Z6062 u30 30),Z2659,Z2659⟩⟩,⟨⟨Z243,Z3776,(R Z7192 u30 30),Z243⟩,⟨(R u117 Z1058 117),Z4587,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z5189,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2780 117),Z6378,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3986 u78 78),(R (R Z7391 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u32 Z1193 32),(R Z4775 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),Z5411,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4114,Z7597,(R (R Z648 u78 78) u109 109)⟩,⟨(R u27 Z1366 27),(R Z4909 u102 102),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u124 Z2284 124),Z5711,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3331,(R Z6870 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3618,Z7074,(R u68 (R u65 Z64 65) 68)⟩,⟨Z903,Z4406,Z903,Z903⟩,⟨(R u65 Z1694 65),Z5067,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),(R Z6154 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z306,Z3808,(R Z7244 u46 46),Z306⟩,⟨Z1103,Z4685,Z1103,Z1103⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5249 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2821 53),(R Z6454 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4013 u78 78),(R Z7444 u30 30),(R Z491 u78 78)⟩,⟨(R Z1233 u96 96),(R (R Z4814 u78 78) u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2158 u46 46),Z5541,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3010 57),Z6749,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z710,Z4149,(R Z7656 u46 46),Z710⟩,⟨Z1476,Z4932,Z1476,Z1476⟩,⟨(R u111 Z2444 111),Z5756,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3385,Z6908,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,Z7109,(R u68 Z162 68)⟩,⟨Z966,(R Z4494 u102 102),Z966,Z966⟩,⟨(R Z1760 u102 102),(R Z5127 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2728 53),Z6238,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,Z7293,(R u4 Z341 4)⟩,⟨Z1134,Z4731,Z1134,Z1134⟩,⟨(R Z2001 u47 47),Z5298,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2871,(R Z6546 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z555 4),(R Z4043 u78 78),(R Z7479 u46 46),(R u4 Z555 4)⟩,⟨Z1288,(R (R Z4848 u78 78) u102 102),Z1288,Z1288⟩,⟨(R Z2188 u122 122),Z5579,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),Z6784,(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨Z737,Z4190,(R (R (R Z7729 u46 46) u64 64) u128 128),Z737⟩,⟨(R Z1548 u96 96),Z4969,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5816,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,Z6934,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3722,(R Z7163 u46 46),(R u1 Z181 1)⟩,⟨(R u68 Z1004 68),Z4546,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,Z5151,Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z6310 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R Z7339 u46 46),(R u68 Z379 68)⟩,⟨Z1165,(R Z4752 u78 78),Z1165,Z1165⟩,⟨Z2033,Z5363,Z2033,Z2033⟩,⟨(R Z2909 u128 128),Z6630,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4076 u102 102),(R Z7522 u30 30),(R u68 Z592 68)⟩,⟨(R Z1337 u122 122),(R Z4872 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2235,(R Z5670 u102 102),Z2235,Z2235⟩,⟨(R (R Z3206 u122 122) u128 128),Z6823,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z760,Z4257,(R (R Z7781 u64 64) u128 128),Z760⟩,⟨(R u27 Z1564 27),Z5003,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2598,Z5986,Z2598,Z2598⟩,⟨Z3527,(R Z6988 u46 46),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R (R Z7008 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z780 u48 48),Z4273,(R Z7792 u46 46),(R Z780 u48 48)⟩,⟨Z1569,Z5011,Z1569,Z1569⟩,⟨(R Z2608 u122 122),Z6010,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7176,(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),Z4552,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z5160,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z6334 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z396 1),Z3966,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1177,(R Z4759 u78 78),Z1177,Z1177⟩,⟨Z2046,Z5376,Z2046,Z2046⟩,⟨(R u57 Z2917 57),Z6653,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u45 Z606 45),Z4084,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u45 Z606 45)⟩,⟨(R u27 Z1346 27),(R Z4892 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2264 u48 48),(R Z5678 u102 102),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6839 u30 30),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7059,(R u65 Z31 65)⟩,⟨Z877,Z4381,(R (R Z7836 u64 64) u128 128),Z877⟩,⟨(R u32 Z1614 32),Z5047,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,(R (R Z6100 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z254,Z3784,Z7197,Z254⟩,⟨(R u117 Z1067 117),Z4604,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z5207,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),Z6406,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z456,(R (R Z4001 u78 78) u102 102),(R (R Z7410 u64 64) u128 128),Z456⟩,⟨Z1205,(R Z4783 u78 78),Z1205,Z1205⟩,⟨(R u121 Z2112 121),(R Z5523 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2942 121),Z6725,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,Z4120,(R (R Z7626 u64 64) u128 128),Z654⟩,⟨(R u32 (R u27 Z1400 27) 32),Z4916,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5721,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3351,(R (R Z6883 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,Z7084,(R u4 (R u1 Z92 1) 4)⟩,⟨Z915,(R Z4470 u102 102),Z915,Z915⟩,⟨Z1717,Z5079,Z1717,Z1717⟩,⟨Z2704,Z6182,Z2704,Z2704⟩⟩,⟨⟨Z323,Z3828,Z7257,Z323⟩,⟨Z1115,Z4701,Z1115,Z1115⟩,⟨(R Z1945 u46 46),Z5262,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2836 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4026 u78 78),Z7455,(R u27 Z512 27)⟩,⟨(R u57 Z1244 57),(R Z4821 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2164,Z5550,Z2164,Z2164⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6769 u30 30),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z719,Z4169,(R (R Z7672 u64 64) u128 128),Z719⟩,⟨Z1487,(R Z4940 u102 102),Z1487,Z1487⟩,⟨(R u112 (R u111 Z2481 111) 112),Z5782,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3415,(R (R Z6916 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,(R Z7132 u30 30),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),(R Z4506 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5134 u102 102),Z1765,Z1765⟩,⟨(R (R u53 Z2736 53) u61 61),Z6258,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,Z7298,(R u4 Z352 4)⟩,⟨Z1151,(R Z4737 u78 78),Z1151,Z1151⟩,⟨(R u111 Z2008 111),Z5309,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2883 u64 64),(R (R (R Z6568 u30 30) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4049,Z7490,(R u4 Z564 4)⟩,⟨(R Z1314 u30 30),(R Z4855 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2212 u47 47),(R Z5653 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z743,Z4218,(R (R Z7755 u30 30) u46 46),Z743⟩,⟨Z1553,Z4977,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5864,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z6939,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R Z7027 u46 46),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4294,(R (R Z7807 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1573,Z5017,Z1573,Z1573⟩,⟨Z2613,(R (R Z6028 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3737,Z7181,(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),Z4572,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z5178,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),Z6350,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3976 u78 78),(R Z7373 u46 46),(R u65 Z418 65)⟩,⟨Z1181,(R Z4766 u78 78),Z1181,Z1181⟩,⟨Z2062,Z5385,Z2062,Z2062⟩,⟨(R u57 Z2922 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u45 Z614 45),Z4100,(R (R Z7577 u64 64) u128 128),(R u45 Z614 45)⟩,⟨(R u27 Z1352 27),(R Z4897 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u112 Z2269 112),(R Z5697 u102 102),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6851,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7064 u46 46),Z35⟩,⟨Z887,Z4387,(R (R Z7848 u64 64) u128 128),Z887⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5053,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2673,Z6118,Z2673,Z2673⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3791,Z7220,(R (R Z280 u78 78) u102 102)⟩,⟨Z1088,Z4616,Z1088,Z1088⟩,⟨(R u53 Z1877 53),Z5226,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2808 53),Z6418,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z464,(R Z4006 u78 78),(R Z7424 u30 30),Z464⟩,⟨Z1218,(R Z4789 u78 78),Z1218,Z1218⟩,⟨(R u121 Z2125 121),(R Z5530 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R Z6738 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4126,(R (R Z7642 u64 64) u128 128),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z4921,Z1447,Z1447⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),Z5739,(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3357,(R Z6891 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,Z7088,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z926 27),(R Z4475 u102 102),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1726,Z5087,Z1726,Z1726⟩,⟨(R u124 Z2710 124),Z6198,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z330,Z3833,(R Z7274 u46 46),Z330⟩,⟨Z1123,Z4706,Z1123,Z1123⟩,⟨(R Z1949 u46 46),Z5268,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2847 117),Z6498,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4032 u78 78),Z7468,(R Z543 u91 91)⟩,⟨(R u57 Z1254 57),(R (R Z4838 u78 78) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z5557,Z2171,Z2171⟩,⟨(R u121 Z3036 121),Z6774,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z730 u47 47),Z4176,(R (R Z7681 u64 64) u128 128),(R Z730 u47 47)⟩,⟨Z1498,Z4946,Z1498,Z1498⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5803,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3425,Z6923,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,(R (R Z7144 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R Z4512 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,Z5139,Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,Z7302,(R u68 Z366 68)⟩,⟨Z1156,(R Z4742 u78 78),Z1156,Z1156⟩,⟨Z2013,(R Z5353 u102 102),Z2013,Z2013⟩,⟨Z2897,Z6594,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z580 68),Z4054,(R (R Z7500 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1319,(R Z4862 u78 78),Z1319,Z1319⟩,⟨(R u111 Z2222 111),(R Z5659 u102 102),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6806,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u111 Z747 111),Z4238,(R (R Z7764 u30 30) u46 46),(R u111 Z747 111)⟩,⟨(R u32 Z1557 32),(R Z4993 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2575,Z5958,Z2575,Z2575⟩,⟨Z3488,Z6960,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7037,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4306,(R (R Z7817 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1599,Z5024,Z1599,Z1599⟩,⟨Z2639,Z6050,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3756,Z7189,Z228⟩,⟨(R u53 Z1043 53),Z4582,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),Z5185,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),Z6366,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3982 u78 78),(R Z7384 u46 46),(R u65 Z427 65)⟩,⟨(R u32 Z1187 32),(R (R Z4772 u78 78) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2076 112),Z5406,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z639,Z4104,(R (R Z7587 u64 64) u128 128),Z639⟩,⟨(R u27 Z1362 27),Z4904,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u112 Z2279 112),(R Z5704 u102 102),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R (R Z6862 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3615,Z7070,(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,Z4402,Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z5061 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u60 60),Z6138,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z301,Z3801,Z7229,Z301⟩,⟨(R Z1100 u30 30),Z4676,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5234,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2818 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4010 u78 78),(R (R Z7433 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R Z1230 u96 96),(R Z4795 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2145,Z5537,Z2145,Z2145⟩,⟨(R u57 Z2955 57),(R Z6744 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,(R Z4142 u102 102),(R (R Z7648 u30 30) u46 46),Z706⟩,⟨(R (R Z1472 u30 30) u61 61),Z4927,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z5748,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3376,Z6902,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3677,(R Z7103 u46 46),(R u68 Z159 68)⟩,⟨Z950,(R Z4489 u102 102),Z950,Z950⟩,⟨Z1736,Z5109,Z1736,Z1736⟩,⟨(R u53 Z2724 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R Z7288 u46 46),(R u4 Z335 4)⟩,⟨Z1127,Z4718,Z1127,Z1127⟩,⟨Z1984,Z5281,Z1984,Z1984⟩,⟨Z2865,(R Z6534 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z548 4),(R Z4036 u78 78),Z7474,(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),(R (R Z4844 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u122 122),Z5575,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 Z3087 124),Z6780,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z734,Z4186,(R Z7688 u30 30),Z734⟩,⟨Z1535,Z4951,Z1535,Z1535⟩,⟨(R u112 Z2495 112),Z5810,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3454,(R Z6928 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z175,Z3718,(R Z7154 u46 46),Z175⟩,⟨(R u4 Z990 4),Z4533,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,Z5146,Z1814,Z1814⟩,⟨(R u117 Z2744 117),Z6301,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R Z7328 u46 46),(R u68 Z373 68)⟩,⟨Z1161,(R Z4749 u78 78),Z1161,Z1161⟩,⟨(R u111 Z2023 111),(R Z5359 u102 102),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2906 u128 128),Z6602,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4066,Z7514,(R u68 Z587 68)⟩,⟨Z1328,(R Z4867 u78 78),Z1328,Z1328⟩,⟨Z2230,(R Z5666 u102 102),Z2230,Z2230⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z6819 u30 30),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u111 Z751 111),Z4248,(R Z7772 u46 46),(R u111 Z751 111)⟩,⟨(R u32 Z1561 32),(R Z5000 u102 102),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2582,Z5974,Z2582,Z2582⟩,⟨Z3495,Z6973,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R (R Z7052 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z859,Z4312,(R (R Z7826 u64 64) u128 128),Z859⟩,⟨(R Z1603 u96 96),Z5042,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2660,Z6066,Z2660,Z2660⟩⟩,⟨⟨Z248,Z3778,Z7193,Z248⟩,⟨(R u117 Z1059 117),Z4588,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z5192,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),Z6382,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z436,(R Z3988 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),Z436⟩,⟨(R u32 Z1196 32),(R Z4778 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5414,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u121 Z2938 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4115,(R Z7601 u46 46),(R (R Z649 u78 78) u109 109)⟩,⟨(R u27 Z1367 27),Z4910,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5713,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3333,(R (R Z6873 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3619,Z7076,(R u68 (R u65 Z65 65) 68)⟩,⟨Z908,Z4414,Z908,Z908⟩,⟨(R u65 Z1698 65),Z5071,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2697 124),(R (R Z6166 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z310,Z3809,(R (R Z7247 u64 64) u128 128),Z310⟩,⟨Z1104,Z4686,Z1104,Z1104⟩,⟨Z1928,(R Z5253 u102 102),Z1928,Z1928⟩,⟨(R u53 Z2822 53),Z6458,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4014 u78 78),(R Z7445 u30 30),(R Z492 u78 78)⟩,⟨(R Z1234 u96 96),(R Z4815 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2159 u46 46),Z5542,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),(R Z6760 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z711,Z4150,(R (R Z7659 u64 64) u128 128),Z711⟩,⟨Z1479,Z4933,Z1479,Z1479⟩,⟨(R u111 Z2445 111),Z5757,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3386,Z6909,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R Z7114 u46 46),(R u68 Z163 68)⟩,⟨(R Z967 u91 91),(R Z4496 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1761 u102 102),(R Z5128 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2729 53),Z6242,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,Z7294,(R u4 Z345 4)⟩,⟨Z1135,Z4732,Z1135,Z1135⟩,⟨(R Z2003 u47 47),Z5302,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2878,(R Z6550 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),(R Z4044 u78 78),(R (R Z7482 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1302,(R Z4849 u78 78),Z1302,Z1302⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6785,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u111 Z738 111),Z4198,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u111 Z738 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z4970,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5855,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,Z6935,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3724,(R (R Z7166 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u68 Z1006 68),Z4548,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z5152,Z1818,Z1818⟩,⟨(R u117 Z2749 117),Z6314,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z384,Z3898,(R (R Z7342 u64 64) u128 128),Z384⟩,⟨Z1169,(R Z4754 u78 78),Z1169,Z1169⟩,⟨Z2034,Z5364,Z2034,Z2034⟩,⟨(R Z2910 u128 128),Z6634,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z595,Z4078,(R (R Z7527 u30 30) u46 46),Z595⟩,⟨(R Z1338 u122 122),(R Z4874 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2239,(R Z5671 u102 102),Z2239,Z2239⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z6825 u46 46),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u32 Z761 32),Z4258,(R Z7783 u46 46),(R u32 Z761 32)⟩,⟨(R u27 Z1565 27),Z5006,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2599,(R Z5990 u30 30),Z2599,Z2599⟩,⟨Z3530,(R (R Z6991 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R Z7018 u46 46),(R u1 Z12 1)⟩,⟨(R u112 Z791 112),Z4274,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u112 Z791 112)⟩,⟨(R u27 Z1570 27),Z5012,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2609,(R Z6014 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z208 65),Z3732,(R Z7178 u30 30),(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),Z4554,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z5161,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),Z6342,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3973 u78 78),Z7364,(R u1 Z398 1)⟩,⟨Z1178,(R Z4762 u78 78),Z1178,Z1178⟩,⟨(R Z2052 u48 48),Z5380,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),Z6654,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u45 Z608 45),Z4086,Z7573,(R u45 Z608 45)⟩,⟨(R u27 Z1347 27),(R Z4893 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2266 u60 60),(R Z5679 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6844 u30 30) u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7061,(R u65 Z32 65)⟩,⟨Z879,Z4382,(R (R (R Z7839 u46 46) u64 64) u128 128),Z879⟩,⟨(R u32 Z1623 32),Z5049,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,Z6106,Z2667,Z2667⟩⟩,⟨⟨(R Z275 u78 78),Z3786,(R Z7198 u46 46),(R Z275 u78 78)⟩,⟨(R u117 Z1069 117),Z4606,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,(R Z5223 u102 102),Z1865,Z1865⟩,⟨(R Z2805 u102 102),(R Z6410 u30 30),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z459,(R (R Z4002 u78 78) u102 102),Z7411,Z459⟩,⟨Z1211,(R Z4785 u78 78),Z1211,Z1211⟩,⟨(R u121 Z2117 121),(R Z5526 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2943 121),(R Z6727 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,Z4122,(R (R (R Z7629 u46 46) u64 64) u128 128),Z657⟩,⟨(R u124 Z1435 124),Z4917,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5723,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R Z7085 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z916,(R Z4472 u102 102),Z916,Z916⟩,⟨Z1718,Z5082,Z1718,Z1718⟩,⟨(R u124 Z2706 124),Z6186,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z327,Z3829,Z7259,Z327⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨(R Z1946 u46 46),Z5263,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R Z4028 u78 78),(R Z7457 u46 46),Z515⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4822 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2166,Z5553,Z2166,Z2166⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6770,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z722,Z4170,(R Z7674 u46 46),Z722⟩,⟨Z1495,Z4941,Z1495,Z1495⟩,⟨(R u112 (R u111 Z2482 111) 112),Z5785,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3417,Z6917,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3694,(R (R Z7133 u30 30) u46 46),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R Z4509 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,(R Z5136 u102 102),Z1771,Z1771⟩,⟨(R u117 Z2737 117),Z6272,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,Z7299,(R u4 Z353 4)⟩,⟨Z1153,(R (R Z4739 u78 78) u102 102),Z1153,Z1153⟩,⟨Z2009,Z5312,Z2009,Z2009⟩,⟨Z2891,Z6570,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z566 4),Z4050,Z7492,(R u4 Z566 4)⟩,⟨Z1315,(R Z4857 u78 78),Z1315,Z1315⟩,⟨Z2213,(R Z5654 u102 102),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6796 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 Z744 111),Z4220,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u111 Z744 111)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z4978,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5868,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,Z6940,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R (R Z7030 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4297,(R Z7808 u46 46),(R u1 Z817 1)⟩,⟨Z1593,Z5019,Z1593,Z1593⟩,⟨Z2623,Z6034,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3738,Z7182,(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),Z4573,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z5179,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z6358,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3977 u78 78),(R (R Z7376 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1182,(R Z4767 u78 78),Z1182,Z1182⟩,⟨(R u112 Z2064 112),Z5386,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2926 57),(R Z6674 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u45 Z615 45),Z4101,Z7579,(R u45 Z615 45)⟩,⟨(R u27 Z1355 27),(R Z4899 u78 78),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u124 Z2271 124),(R Z5700 u102 102),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u111 Z3256 111),(R Z6852 u46 46),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R (R Z7067 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,Z4388,(R (R (R Z7851 u46 46) u64 64) u128 128),Z888⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5056,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2678,Z6126,Z2678,Z2678⟩⟩,⟨⟨Z281,Z3792,(R Z7223 u46 46),Z281⟩,⟨Z1095,Z4618,Z1095,Z1095⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5229,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2809 53),Z6422,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z466,(R Z4007 u78 78),Z7425,Z466⟩,⟨Z1221,(R Z4790 u78 78),Z1221,Z1221⟩,⟨(R Z2131 u109 109),(R Z5531 u102 102),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2952 57),Z6739,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4133,(R Z7643 u30 30),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4923,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5742,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3359,(R Z6897 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3671,(R (R Z7094 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u27 Z932 27),(R Z4477 u102 102),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1729,(R Z5103 u102 102),Z1729,Z1729⟩,⟨Z2715,Z6202,Z2715,Z2715⟩⟩,⟨⟨Z332,Z3835,(R Z7279 u46 46),Z332⟩,⟨Z1124,Z4708,Z1124,Z1124⟩,⟨(R Z1950 u46 46),Z5273,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2848 117),Z6526,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4033 u78 78),Z7469,(R Z544 u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z4839 u78 78) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,Z5558,Z2175,Z2175⟩,⟨(R u121 Z3037 121),(R Z6775 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4181,(R Z7683 u46 46),(R Z731 u47 47)⟩,⟨Z1499,Z4947,Z1499,Z1499⟩,⟨(R u112 (R u111 Z2489 111) 112),Z5806,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3427,Z6924,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3712,Z7145,(R u68 Z172 68)⟩,⟨(R u4 Z986 4),Z4514,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,Z5142,Z1789,Z1789⟩,⟨(R u117 Z2741 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R Z7303 u46 46),(R u68 Z367 68)⟩,⟨Z1157,(R Z4745 u78 78),Z1157,Z1157⟩,⟨(R u111 Z2014 111),(R Z5354 u102 102),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2898,(R (R Z6597 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z581 68),Z4056,Z7503,(R u68 Z581 68)⟩,⟨Z1320,(R Z4863 u78 78),Z1320,Z1320⟩,⟨Z2224,(R Z5661 u102 102),Z2224,Z2224⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z6807,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z748,Z4240,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z748⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z4996 u102 102),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2576,Z5962,Z2576,Z2576⟩,⟨Z3489,(R Z6967 u46 46),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7038,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4309,Z7821,(R u65 Z845 65)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5025,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2649,Z6054,Z2649,Z2649⟩⟩,⟨⟨Z237,Z3763,Z7190,Z237⟩,⟨(R u117 Z1053 117),Z4585,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z5186,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),Z6370,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3984 u78 78),(R (R Z7387 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u32 Z1190 32),(R Z4773 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2079 u102 102),Z5407,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2935 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4108,(R Z7588 u30 30),(R Z646 u78 78)⟩,⟨(R u27 Z1363 27),Z4905,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z5707 u102 102),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3321,(R Z6865 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3616,(R Z7072 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,Z4404,Z897,Z897⟩,⟨(R u65 Z1689 65),Z5063,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u60 60),Z6146,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z302,Z3803,(R Z7234 u46 46),Z302⟩,⟨(R Z1101 u30 30),Z4677,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1909 117),(R Z5247 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4011 u78 78),(R Z7440 u46 46),(R Z488 u78 78)⟩,⟨Z1231,(R Z4797 u78 78),Z1231,Z1231⟩,⟨Z2151,Z5538,Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,Z4145,(R (R (R Z7651 u30 30) u64 64) u128 128),Z707⟩,⟨(R Z1473 u61 61),Z4928,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z5749,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3380,Z6905,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3679,(R (R Z7106 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z956,(R Z4490 u102 102),Z956,Z956⟩,⟨Z1746,Z5111,Z1746,Z1746⟩,⟨(R u53 Z2725 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3841,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1128,Z4729,Z1128,Z1128⟩,⟨(R Z1998 u47 47),Z5283,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2866,(R Z6538 u30 30),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z551 4),(R Z4041 u78 78),(R Z7475 u46 46),(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),(R (R Z4845 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u122 122),Z5576,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u124 Z3088 124),Z6781,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u111 Z735 111),Z4187,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u111 Z735 111)⟩,⟨Z1544,(R Z4967 u102 102),Z1544,Z1544⟩,⟨(R u112 Z2498 112),Z5812,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3455,(R (R Z6931 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3719,(R Z7159 u46 46),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),Z4538,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z5147,Z1815,Z1815⟩,⟨(R u117 Z2745 117),Z6302,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,(R (R Z7331 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1163,(R Z4750 u78 78),Z1163,Z1163⟩,⟨Z2026,(R Z5361 u102 102),Z2026,Z2026⟩,⟨(R Z2907 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4068,Z7515,(R u68 Z589 68)⟩,⟨Z1331,(R Z4870 u78 78),Z1331,Z1331⟩,⟨(R u111 Z2232 111),(R Z5667 u102 102),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3204,Z6820,Z3204,Z3204⟩⟩,⟨⟨Z752,Z4250,(R (R Z7775 u64 64) u128 128),Z752⟩,⟨(R u32 Z1562 32),(R Z5001 u102 102),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2583,Z5978,Z2583,Z2583⟩,⟨Z3498,(R Z6978 u46 46),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7053,(R u65 Z28 65)⟩,⟨Z864,(R Z4373 u102 102),(R Z7828 u46 46),Z864⟩,⟨(R (R Z1604 u91 91) u96 96),Z5043,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2661,Z6078,Z2661,Z2661⟩⟩,⟨⟨Z249,Z3780,Z7194,Z249⟩,⟨(R u117 Z1062 117),Z4598,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),Z5194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2783 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z440,(R Z3993 u78 78),(R (R Z7397 u64 64) u128 128),Z440⟩,⟨(R u32 Z1197 32),(R Z4779 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5417,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2939 121),Z6714,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4116,(R (R Z7604 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1394,Z4911,Z1394,Z1394⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5716,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3337,(R Z6874 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,Z7077,(R u4 (R u1 Z89 1) 4)⟩,⟨Z911,Z4418,Z911,Z911⟩,⟨(R u65 Z1700 65),Z5072,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2700 124),(R (R Z6168 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z315,Z3823,(R Z7248 u30 30),Z315⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨Z1931,(R Z5257 u102 102),Z1931,Z1931⟩,⟨(R u117 Z2833 117),Z6470,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R Z4015 u78 78),(R Z7447 u30 30),Z493⟩,⟨Z1235,(R Z4816 u78 78),Z1235,Z1235⟩,⟨Z2160,Z5545,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z713,Z4154,(R Z7663 u46 46),Z713⟩,⟨Z1481,Z4935,Z1481,Z1481⟩,⟨(R u111 Z2446 111),Z5760,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3388,Z6910,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,(R (R Z7117 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z968 u91 91),(R Z4497 u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1762,(R Z5129 u102 102),Z1762,Z1762⟩,⟨(R u53 Z2731 53),Z6246,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,Z7295,(R u4 Z346 4)⟩,⟨Z1137,(R Z4733 u78 78),Z1137,Z1137⟩,⟨Z2004,Z5303,Z2004,Z2004⟩,⟨(R Z2880 u64 64),(R (R Z6554 u30 30) u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4046 u78 78),(R Z7484 u46 46),(R u4 Z560 4)⟩,⟨(R Z1310 u30 30),(R Z4850 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2198,Z5582,Z2198,Z2198⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),Z6787,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨Z739,(R Z4206 u102 102),(R (R Z7744 u30 30) u46 46),Z739⟩,⟨(R (R Z1550 u78 78) u96 96),Z4973,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5856,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3467,(R Z6936 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3725,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z187 1)⟩,⟨(R u68 Z1008 68),Z4549,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5153,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),Z6322,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z387,Z3907,(R Z7349 u46 46),Z387⟩,⟨Z1172,(R (R Z4756 u78 78) u102 102),Z1172,Z1172⟩,⟨Z2036,Z5369,Z2036,Z2036⟩,⟨(R Z2911 u128 128),(R Z6638 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z599,Z4080,(R (R (R Z7530 u30 30) u64 64) u128 128),Z599⟩,⟨(R Z1339 u122 122),(R Z4875 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2242,(R Z5674 u102 102),Z2242,Z2242⟩,⟨(R Z3208 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4265 u102 102),(R (R Z7786 u64 64) u128 128),(R u32 Z764 32)⟩,⟨(R u27 Z1566 27),Z5007,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2602,Z5994,Z2602,Z2602⟩,⟨Z3531,(R (R Z6997 u30 30) u46 46),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3539,(R (R Z7021 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u112 Z793 112),Z4278,(R (R Z7796 u64 64) u128 128),(R u112 Z793 112)⟩,⟨(R u27 Z1571 27),Z5015,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2610 u122 122),Z6022,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z3733,Z7179,(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),Z4566,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5163,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3974 u78 78),(R Z7366 u46 46),(R u1 Z402 1)⟩,⟨Z1179,(R Z4763 u78 78),Z1179,Z1179⟩,⟨(R Z2055 u48 48),Z5381,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2920 57),(R Z6658 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u45 Z609 45),Z4088,(R Z7574 u46 46),(R u45 Z609 45)⟩,⟨(R u27 Z1348 27),(R Z4894 u78 78),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5693 u102 102),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z6847 u30 30) u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7062,(R u65 Z33 65)⟩,⟨Z882,Z4384,(R (R Z7842 u64 64) u128 128),Z882⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5050,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2670,Z6110,Z2670,Z2670⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3787,(R (R Z7201 u64 64) u128 128),(R (R Z276 u78 78) u102 102)⟩,⟨Z1076,Z4613,Z1076,Z1076⟩,⟨Z1871,Z5224,Z1871,Z1871⟩,⟨Z2806,Z6414,Z2806,Z2806⟩⟩,⟨⟨Z461,(R (R Z4004 u78 78) u102 102),Z7412,Z461⟩,⟨Z1212,(R (R Z4787 u78 78) u102 102),Z1212,Z1212⟩,⟨(R u121 Z2119 121),(R Z5527 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2944 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z663,Z4124,(R Z7633 u30 30),Z663⟩,⟨(R u124 Z1436 124),Z4919,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5724,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,Z7086,(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,(R Z4473 u102 102),Z917,Z917⟩,⟨Z1720,Z5083,Z1720,Z1720⟩,⟨(R u124 Z2707 124),Z6190,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z328,Z3830,(R Z7261 u46 46),Z328⟩,⟨Z1119,Z4704,Z1119,Z1119⟩,⟨Z1947,Z5266,Z1947,Z1947⟩,⟨(R u117 Z2844 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4029 u78 78),(R (R Z7460 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4824 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2167,Z5554,Z2167,Z2167⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6772,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z728 u47 47),Z4173,(R (R Z7677 u64 64) u128 128),(R Z728 u47 47)⟩,⟨Z1496,Z4942,Z1496,Z1496⟩,⟨(R u112 (R u111 Z2484 111) 112),Z5788,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3420,Z6920,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,(R (R (R Z7136 u30 30) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R Z4510 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1776,(R Z5137 u102 102),Z1776,Z1776⟩,⟨(R u117 Z2738 117),(R Z6278 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,Z7300,(R u68 Z361 68)⟩,⟨Z1154,(R Z4740 u78 78),Z1154,Z1154⟩,⟨Z2010,Z5339,Z2010,Z2010⟩,⟨Z2892,Z6578,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z574 68),Z4052,Z7495,(R u68 Z574 68)⟩,⟨Z1316,(R Z4858 u78 78),Z1316,Z1316⟩,⟨(R Z2215 u47 47),(R Z5657 u102 102),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6797,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z745,Z4230,(R (R Z7759 u30 30) u46 46),Z745⟩,⟨(R u32 Z1555 32),(R Z4991 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2560,Z5871,Z2560,Z2560⟩,⟨Z3475,(R Z6942 u46 46),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z833,Z4298,(R Z7813 u46 46),Z833⟩,⟨Z1594,Z5020,Z1594,Z1594⟩,⟨Z2634,Z6038,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R Z7184 u46 46),(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),Z4574,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z5181,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),(R Z6362 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3978 u78 78),(R Z7379 u46 46),(R u65 Z422 65)⟩,⟨(R u32 Z1184 32),(R Z4768 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2066,Z5388,Z2066,Z2066⟩,⟨(R u57 Z2927 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u45 Z618 45),Z4102,Z7580,(R u45 Z618 45)⟩,⟨(R u27 Z1358 27),(R Z4900 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5701 u102 102),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u111 Z3257 111),(R (R Z6855 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7068,(R u4 (R u1 Z37 1) 4)⟩,⟨Z890,Z4397,Z890,Z890⟩,⟨(R (R u32 Z1631 32) u64 64),Z5057,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2679,(R Z6130 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z290,Z3794,(R (R Z7226 u64 64) u128 128),Z290⟩,⟨(R Z1097 u30 30),Z4620,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1881 53),Z5231,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2810 53),Z6426,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z476,(R Z4008 u78 78),Z7428,Z476⟩,⟨Z1224,(R Z4793 u78 78),Z1224,Z1224⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨(R u57 Z2953 57),Z6742,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4134,(R Z7645 u30 30),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4925 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5745,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3373,(R (R Z6900 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3674,Z7095,(R u4 Z154 4)⟩,⟨(R u27 Z935 27),(R Z4478 u102 102),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1734,Z5104,Z1734,Z1734⟩,⟨(R u53 Z2721 53),Z6210,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z333,Z3837,(R (R Z7282 u64 64) u128 128),Z333⟩,⟨Z1125,Z4713,Z1125,Z1125⟩,⟨Z1977,Z5276,Z1977,Z1977⟩,⟨Z2857,(R (R Z6530 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z545 u91 91),(R Z4034 u78 78),(R Z7470 u46 46),(R Z545 u91 91)⟩,⟨(R u121 Z1270 121),(R (R Z4840 u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z5572,Z2177,Z2177⟩,⟨(R u121 Z3039 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z732,Z4182,(R (R (R Z7684 u46 46) u64 64) u128 128),Z732⟩,⟨Z1531,Z4948,Z1531,Z1531⟩,⟨(R u112 Z2491 112),Z5807,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3713,(R Z7148 u46 46),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),Z4520,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,Z5143,Z1808,Z1808⟩,⟨(R u117 Z2742 117),Z6294,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R (R Z7306 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1158,(R Z4746 u78 78),Z1158,Z1158⟩,⟨(R u111 Z2018 111),(R Z5357 u102 102),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2901,(R (R Z6598 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z583 68),Z4058,(R Z7508 u46 46),(R u68 Z583 68)⟩,⟨Z1325,(R Z4864 u78 78),Z1325,Z1325⟩,⟨(R u111 Z2226 111),(R Z5662 u102 102),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z6814 u46 46),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u111 Z749 111),Z4245,Z7769,(R u111 Z749 111)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z4997 u102 102),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2580,Z5966,Z2580,Z2580⟩,⟨Z3491,(R (R Z6970 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z7048,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4310,(R (R Z7822 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5027,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2658,Z6058,Z2658,Z2658⟩⟩,⟨⟨Z242,Z3775,Z7191,Z242⟩,⟨(R u117 Z1056 117),Z4586,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z5188,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z6376,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3985 u78 78),(R Z7388 u46 46),(R u65 Z430 65)⟩,⟨(R u32 Z1191 32),(R Z4774 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,Z5410,Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R (R Z6709 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4113,(R (R Z7593 u30 30) u46 46),(R (R Z647 u78 78) u109 109)⟩,⟨(R u27 Z1364 27),Z4907,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u124 Z2282 124),Z5708,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3327,(R (R Z6868 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3617,Z7073,(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,Z4405,Z899,Z899⟩,⟨(R u65 Z1692 65),Z5064,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z6150,Z2693,Z2693⟩⟩,⟨⟨Z303,Z3806,(R (R Z7237 u64 64) u128 128),Z303⟩,⟨(R Z1102 u30 30),Z4678,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1913 117),(R Z5248 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),Z6450,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z490,(R Z4012 u78 78),(R (R Z7443 u64 64) u128 128),Z490⟩,⟨(R Z1232 u96 96),(R Z4798 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2157 u46 46),Z5540,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2999,Z6748,Z2999,Z2999⟩⟩,⟨⟨Z708,Z4146,Z7652,Z708⟩,⟨Z1474,Z4931,Z1474,Z1474⟩,⟨(R u112 (R u111 Z2437 111) 112),Z5752,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3382,(R Z6907 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3680,(R Z7108 u30 30),(R u68 Z161 68)⟩,⟨(R Z964 u91 91),(R Z4493 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1752,Z5114,Z1752,Z1752⟩,⟨(R u53 Z2726 53),Z6234,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3854,(R (R Z7292 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1129,Z4730,Z1129,Z1129⟩,⟨Z2000,Z5284,Z2000,Z2000⟩,⟨Z2869,(R Z6542 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z554 4),(R Z4042 u78 78),(R (R Z7478 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1282 u91 91),(R (R Z4847 u78 78) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2186 u122 122),Z5577,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 Z3098 124),(R Z6783 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z736,Z4188,(R (R Z7704 u64 64) u128 128),Z736⟩,⟨(R (R Z1547 u78 78) u96 96),Z4968,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5813,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3456,Z6933,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3721,(R (R Z7162 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),Z4545,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,Z5148,Z1816,Z1816⟩,⟨(R u117 Z2747 117),Z6306,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,(R Z7333 u30 30),(R u68 Z378 68)⟩,⟨Z1164,(R Z4751 u78 78),Z1164,Z1164⟩,⟨Z2030,(R Z5362 u102 102),Z2030,Z2030⟩,⟨Z2908,(R (R Z6628 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z590 68),(R Z4074 u102 102),(R Z7518 u46 46),(R u68 Z590 68)⟩,⟨(R Z1336 u122 122),(R Z4871 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2234 111),(R Z5668 u102 102),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6821,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z758,Z4252,(R Z7778 u46 46),Z758⟩,⟨(R u32 Z1563 32),Z5002,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2585,Z5981,Z2585,Z2585⟩,⟨Z3505,(R (R Z6981 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,Z7056,(R u65 Z29 65)⟩,⟨Z869,(R Z4374 u102 102),(R (R (R Z7829 u46 46) u64 64) u128 128),Z869⟩,⟨(R u32 Z1611 32),Z5045,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2663,(R Z6086 u46 46),Z2663,Z2663⟩⟩,⟨⟨Z250,Z3782,Z7195,Z250⟩,⟨(R u117 Z1064 117),Z4601,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R Z5196 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z446,(R Z3994 u78 78),Z7398,Z446⟩,⟨(R u32 Z1200 32),(R Z4780 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5521 u102 102),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2940 121),Z6715,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4118,(R (R Z7611 u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z4912,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5719,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3339,(R (R Z6877 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,(R Z7078 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z913,Z4420,Z913,Z913⟩,⟨(R u65 Z1703 65),(R Z5076 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2701 124),Z6170,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z317,Z3826,(R (R Z7253 u30 30) u46 46),Z317⟩,⟨Z1113,Z4692,Z1113,Z1113⟩,⟨Z1937,Z5258,Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R Z6478 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4016 u78 78),(R (R Z7449 u30 30) u46 46),(R u27 Z499 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4817 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2161 u46 46),Z5546,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3013 57),Z6764,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,Z4165,(R (R Z7666 u64 64) u128 128),Z716⟩,⟨Z1484,Z4936,Z1484,Z1484⟩,⟨(R u111 Z2447 111),Z5774,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3390,Z6911,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3689,(R (R Z7127 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z969 u91 91),(R Z4498 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1763 u102 102),(R Z5132 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2732 53),Z6250,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,Z7296,(R u4 Z347 4)⟩,⟨Z1141,(R Z4734 u78 78),Z1141,Z1141⟩,⟨(R u111 Z2005 111),Z5306,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2881 u64 64),(R Z6562 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4047 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R Z1311 u30 30),(R Z4853 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2204,Z5583,Z2204,Z2204⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6788,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u111 Z740 111),Z4210,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u111 Z740 111)⟩,⟨(R Z1551 u78 78),Z4974,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5859,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3726,(R (R Z7172 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),Z4550,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5156,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z6326,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3911,(R Z7353 u30 30),(R u1 Z389 1)⟩,⟨Z1175,(R Z4757 u78 78),Z1175,Z1175⟩,⟨Z2040,Z5372,Z2040,Z2040⟩,⟨(R u57 Z2914 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z602,Z4081,(R (R Z7538 u64 64) u128 128),Z602⟩,⟨(R Z1340 u122 122),(R Z4889 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2244,(R Z5675 u102 102),Z2244,Z2244⟩,⟨(R Z3209 u122 122),Z6831,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4266 u102 102),(R Z7787 u46 46),(R u32 Z766 32)⟩,⟨Z1567,Z5008,Z1567,Z1567⟩,⟨Z2605,Z6002,Z2605,Z2605⟩,⟨Z3533,(R (R (R Z7000 u30 30) u64 64) u128 128),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39382 ok39382)
