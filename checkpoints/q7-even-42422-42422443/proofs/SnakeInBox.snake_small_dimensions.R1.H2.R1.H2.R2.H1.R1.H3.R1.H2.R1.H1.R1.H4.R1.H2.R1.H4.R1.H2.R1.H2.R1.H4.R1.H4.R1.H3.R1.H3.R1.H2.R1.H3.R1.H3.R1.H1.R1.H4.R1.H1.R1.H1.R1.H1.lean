import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36885 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506487) (lf 8191102054232423186464) (lf 90119)) (node (lf 6641602578041397330052) (lf 11543543852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 1022407284896333838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892579) (lf 7010438366023221690382) (lf 1892579) (lf 1892579))) (node (node (lf 1646761) (lf 3440993) (lf 8191327236412815376420) (lf 1646761)) (node (lf 33538393350157) (lf 1035926877187637300) (lf 33538393350157) (lf 33538393350157)) (node (lf 102157552558725185994768402) (lf 1044959918455324698) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941613) (lf 936856484162600974) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 11543085063) (lf 114361960480828) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 1144016568390025274) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 124807320944700) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 936856484565254164) (lf 1859795) (lf 1859795))) (node (node (lf 10805747853) (lf 1144034161046044762) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276699) (lf 1080981566367072342) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 8191210135125922136086) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3309885) (lf 8560118000500578123808) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1008901980485500974) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1044959917650018318) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 7969687072256372719630) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 936856485773213734) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 102262634922038) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133264076821) (lf 1022408385884373028) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927727) (lf 7010438369321756573716) (lf 7449927727) (lf 7449927727))) (node (node (lf 3691192343) (lf 12080701492) (lf 8191246185913173721150) (lf 3691192343)) (node (lf 33538930286613) (lf 1008926169741606990) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769417) (lf 1022424880303865918) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 8117261029244364079126) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612439) (lf 126452897874022) (lf 6375612439) (lf 6375612439)) (node (lf 4228341807) (lf 15033204832) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418639) (lf 8117288045344570212364) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 720660606801412122) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3457357) (lf 936857584882204704) (lf 1105927)) (node (lf 11879653543) (lf 117659421818926) (lf 11879653543) (lf 11879653543)) (node (lf 119860392116362) (lf 1044959918052671508) (lf 119860392116362) (lf 119860392116362)) (node (lf 66528037642313) (lf 738668408241160206) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973581) (lf 3473779) (lf 8117423173124600873008) (lf 1140973581)) (node (lf 131403519221903) (lf 119854821228598) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704738771093) (lf 124805710315558) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194289) (lf 8560009907512451268628) (lf 16175194289) (lf 16175194289))) (node (node (lf 3825475609) (lf 12483354682) (lf 8191345268403510935620) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627771322520) (lf 1044959921408114758) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13872496543863466164280) (lf 7010501420816051503126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613441822734) (lf 17046741118) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1564849) (lf 1144040757646000230) (lf 1564849) (lf 1564849)) (node (lf 53332690051105) (lf 828739301277106188) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457315) (lf 7010591495007622332442) (lf 3457315) (lf 3457315)))) (node (node (node (lf 598041) (lf 3473751) (lf 828752495416639524) (lf 598041)) (node (lf 3959775267) (lf 837768493448773684) (lf 3959775267) (lf 3959775267)) (node (lf 132506252353737) (lf 1130525562327777302) (lf 132506252353737) (lf 132506252353737)) (node (lf 811051) (lf 8191147080333092323342) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3441023) (lf 999900278654730296) (lf 1204243)) (node (lf 62125695672337) (lf 954865381221711930) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 1022435874480783408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 8560081965106489327636) (lf 811091) (lf 811091))) (node (node (lf 6107127819) (lf 14228168788) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136281) (lf 131955623329876) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 5460875833932270125068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783967) (lf 8117360108436166410262) (lf 17114783967) (lf 17114783967))) (node (node (lf 11476967587) (lf 1008900880973873196) (lf 11476967587) (lf 11476967587)) (node (lf 6778691653) (lf 76972458213388) (lf 6778691653) (lf 6778691653)) (node (lf 123709890961617) (lf 8191327223218675843084) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440943) (lf 1044949473094860826) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 7010555469509138186272) (lf 155659)) (node (lf 810742502202318980) (lf 131952938975276) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575395639430) (lf 1022418280012775438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 64328477483077) (lf 7969669057857863204878) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 1812045835) (lf 3375461) (lf 8191147093527231856678) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1144013269855141940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 1022418281220735008) (lf 14295916691) (lf 14295916691)) (node (lf 893029) (lf 972891878251495438) (lf 893029) (lf 893029))) (node (node (lf 83418980840614172431630340) (lf 1008901983103090734) (lf 999906875724562492) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 1144016568390189114) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 124807857881148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1044949472692207636) (lf 2007157) (lf 2007157))) (node (node (lf 87971266199692) (lf 1080987064931844192) (lf 87971266199692) (lf 87971266199692)) (node (lf 1126004372998078618) (lf 139652339056726) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001999) (lf 6124994649384040972300) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 936857584211116054) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3178821) (lf 990879885126238240) (lf 1335443)) (node (lf 1384489) (lf 8264979110216524578862) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1022408384810631188) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 6051252710184853962766) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 3506539) (lf 999913477626380326) (lf 11610988683)) (node (lf 34637904994343) (lf 117653516173366) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726246480931749908) (lf 124805576097828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 936833394820726804) (lf 16175194343) (lf 16175194343))) (node (node (lf 83573018345606) (lf 102263641554998) (lf 999913479236993086) (lf 83573018345606)) (node (lf 93091568025198314593337380) (lf 1144037459110920270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509781) (lf 1022435875420307518) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800631) (lf 6493974572352735019030) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127759) (lf 1144040758115811430) (lf 1812127759) (lf 1812127759)) (node (lf 69823216672815) (lf 15033368672) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 738667308729532428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293461) (lf 7969714100451206758426) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3440975) (lf 990906277968969760) (lf 581639)) (node (lf 12416524453) (lf 123156980039726) (lf 12416524453) (lf 12416524453)) (node (lf 1495254456089526340) (lf 1022408384944848918) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 131957033582792) (lf 8560027918612425900046) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3288473613) (lf 3375481) (lf 972891880533196848) (lf 3288473613)) (node (lf 131404458745999) (lf 1144037459110920246) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117540287063797563540) (lf 124808529756198) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 936838892378947604) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780631) (lf 1089614) (lf 990910679236706392) (lf 10805780631)) (node (lf 34638441930791) (lf 1008922871475208276) (lf 34638441930791) (lf 34638441930791)) (node (lf 50033349713947) (lf 122059750137950) (lf 50033349713947) (lf 50033349713947)) (node (lf 1040507) (lf 747680005542428694) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 783720896786710572) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515681) (lf 17046683768) (lf 1515681) (lf 1515681)) (node (lf 12986944728738600517664) (lf 8560117989505461846028) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260709) (lf 855768595756974106) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3211609) (lf 7969822192339821985828) (lf 1253511)) (node (lf 12550774955) (lf 12080234548) (lf 12550774955) (lf 12550774955)) (node (lf 131955422724240) (lf 1022407285701640218) (lf 131955422724240) (lf 131955422724240)) (node (lf 1941731) (lf 8191183109130111352846) (lf 1941731) (lf 1941731))) (node (node (lf 5570207763) (lf 1105925) (lf 8560145035292481929272) (lf 5570207763)) (node (lf 11879702701) (lf 1144016568389845050) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 1044959919931719728) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 7969822183543728963604) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 1008923973335646294) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 8265123247394833252438) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 6493893502061884063756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114587327) (lf 7010591492808599076886) (lf 17114587327) (lf 17114587327))) (node (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 954873085387358340) (lf 1022425976460066828) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890896033) (lf 666610814203101198) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 6125057710773940551712) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 8117360113933724549152) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 6862999539014284247086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1022424877082640398) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 5903651735997144842254) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3506533) (lf 8560118003799113007142) (lf 10403029131)) (node (lf 97318390243469) (lf 9371981916323250487348) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1022424878290599968) (lf 14698569923) (lf 14698569923)) (node (lf 16108069036) (lf 8191327224318187470862) (lf 16108069036) (lf 16108069036))) (node (node (lf 14295408787) (lf 11678048302) (lf 122059750096956) (lf 14295408787)) (node (lf 12550840499) (lf 116556286296142) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 124809065988156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 6493947550754970746902) (lf 7852564565) (lf 7852564565))) (node (node (lf 120956615032972) (lf 1144037459715145824) (lf 120956615032972) (lf 120956615032972)) (node (lf 33539064504365) (lf 9371954915616207143002) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338127) (lf 8191029985643268849676) (lf 6510338127) (lf 6510338127)) (node (lf 3260681) (lf 999913476552638486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3342661) (lf 7969849211738563002400) (lf 106501)) (node (lf 7046766631) (lf 1008901980485697582) (lf 7046766631) (lf 7046766631)) (node (lf 647243) (lf 124804502355988) (lf 647243) (lf 647243)) (node (lf 66528037642343) (lf 720654009731645454) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3408241) (lf 936849889374437424) (lf 5301739535)) (node (lf 91277957943850287122169894) (lf 1008922871206674486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 124808529739812) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 6125039689778361270292) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 1089590) (lf 8560262132181328658494) (lf 1253401)) (node (lf 101716973740181) (lf 16107044942) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509721) (lf 1022435875822960708) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 7231844335302459260950) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375563279) (lf 16107044871) (lf 6375563279) (lf 6375563279)) (node (lf 17114325179) (lf 126451891093604) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465621479638) (lf 8191093036038052151308) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3408159) (lf 8191093043734633545754) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1630343) (lf 3375445) (lf 8560262115688654241824) (lf 1630343)) (node (lf 15637881001) (lf 126455514972206) (lf 15637881001) (lf 15637881001)) (node (lf 12249124504285399777292) (lf 124804636573718) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1080992019110232232) (lf 8117315068041846112270) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456911) (lf 3473785) (lf 8117540266714912718896) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 126451891093558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834291348) (lf 1022418282294476848) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132506789224625) (lf 6789149498030877360148) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393365) (lf 963886877550231636) (lf 1044956073788506204) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 1035944469373681748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584816600607743361050) (lf 1022438076188426328) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 936839992024809494) (lf 2056411) (lf 2056411))) (node (node (lf 15100813457) (lf 7822230229749414133804) (lf 15100813457) (lf 15100813457)) (node (lf 5570601027) (lf 1022398488668962828) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212121) (lf 936853185493450764) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227943) (lf 7969849208440028119066) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3359067) (lf 855774093315112996) (lf 1253509)) (node (lf 11745452171) (lf 8855401024664405458996) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 124804905009178) (lf 1728595) (lf 1728595)) (node (lf 1958091) (lf 990869989521588238) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 837764092583575559) (lf 936857586492817464) (lf 10403094675)) (node (lf 11879702673) (lf 9371909862027747311674) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 1022424879901212728) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 855765297222090772) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868939) (lf 14362402902) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638710399003) (lf 9371954913417183887446) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869909) (lf 8190993956846249820172) (lf 6241869909) (lf 6241869909)) (node (lf 2089201) (lf 8560117995003019984918) (lf 2089201) (lf 2089201))) (node (node (lf 88253503491431971867082756) (lf 8265096202707324796972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834057990211) (lf 1022439170599796748) (lf 47834057990211) (lf 47834057990211)) (node (lf 15101272225) (lf 8559955861018387841038) (lf 15101272225) (lf 15101272225)) (node (lf 3277107) (lf 7010501426313609642016) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 7010591498306157215776) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 98967723868206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 1022435872199081998) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 7010456380421731205134) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3457383) (lf 936853187238281254) (lf 11476787339)) (node (lf 792728653582860428) (lf 1144013269855305780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369477) (lf 1022438072430329888) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211023) (lf 5903633724897170210836) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136316053) (lf 954862082686615559) (lf 999920069864292412) (lf 117110136316053)) (node (lf 12550824083) (lf 1008923970718318670) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 124809468690492) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443408564) (lf 7231817313704694988822) (lf 16443408564) (lf 16443408564))) (node (node (lf 4228128795) (lf 131948912345093) (lf 4228128795) (lf 4228128795)) (node (lf 1564735) (lf 14630715482) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 6493974566855176880140) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 8191345243114743496726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3342663) (lf 7305793446681575456800) (lf 1155205)) (node (lf 3825606697) (lf 7896161322331974303790) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 124808529608724) (lf 6107553867) (lf 6107553867)) (node (lf 62129454227529) (lf 7969714093854136991758) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 79174434898054) (lf 3506545) (lf 114361020940336) (lf 79174434898054)) (node (lf 97318524510351) (lf 1035945568885194806) (lf 97318524510351) (lf 97318524510351)) (node (lf 134705007239381) (lf 1044959919126413348) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488510992432) (lf 7231844334202947633172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 139647037456438) (lf 972891881875374148) (lf 5972893719)) (node (lf 134702591025301) (lf 8043744303011894837332) (lf 134702591025301) (lf 134702591025301)) (node (lf 8265118743802991411352) (lf 124808530018374) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 66528440295513) (lf 8191075027137100775446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6375858199) (lf 983047) (lf 6375858199) (lf 6375858199)) (node (lf 12819308721) (lf 139646433427556) (lf 12819308721) (lf 12819308721)) (node (lf 139653010940118) (lf 8560036924712169029644) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178785) (lf 8560036932408750424090) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335879) (lf 3490133) (lf 6789194542823244169252) (lf 335879)) (node (lf 3959791659) (lf 1144009971320422446) (lf 3959791659) (lf 3959791659)) (node (lf 12322920488879339946054) (lf 138002669158422) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 909411) (lf 7010555459613533536270) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3416479) (lf 882806686598266936) (lf 14026940557)) (node (lf 62125695688749) (lf 1144046255204073526) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1022425978875985968) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 8560036929110215540756) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 1035944471588290644) (lf 8560289170271767347292) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 8855473099850629562452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350171) (lf 1022439175968505948) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 6789194535126662774806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2886000675) (lf 8855247897879028072492) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1022407284762116108) (lf 14161600707) (lf 14161600707)) (node (lf 15101321433) (lf 8560172032700990390284) (lf 15101321433) (lf 15101321433)) (node (lf 3440941) (lf 8191237158922709663770) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3490139) (lf 936853187104063524) (lf 1384593)) (node (lf 1417261) (lf 981883682867068980) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1022435873004388378) (lf 5704933395) (lf 5704933395)) (node (lf 2056395) (lf 7969849201842958352398) (lf 2056395) (lf 2056395))) (node (node (lf 12013723795) (lf 1035922479140667399) (lf 1044949475108126776) (lf 12013723795)) (node (lf 11879686289) (lf 123157785346106) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 1022438074040942648) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1044916484390223892) (lf 2023603) (lf 2023603))) (node (node (lf 14832378011) (lf 1008926172358901850) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124558541550600218) (lf 14362116182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 6789068428839538032652) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 1044917583901851670) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552483) (lf 963864886311043116) (lf 95119098552483) (lf 95119098552483)) (node (lf 118210990497987) (lf 1022401787338113038) (lf 118210990497987) (lf 118210990497987)) (node (lf 827491) (lf 6124994650483552600078) (lf 827491) (lf 827491)) (node (lf 3359031) (lf 6789149504627947126816) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 8560036935707285307424) (lf 155655)) (node (lf 774711505958748292) (lf 8855473077860397006892) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035937878814244998) (lf 1022408384407977998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859779) (lf 7231799294908138962958) (lf 1859779) (lf 1859779))) (node (node (lf 7379454317793767374980) (lf 3473761) (lf 8560280132286187012132) (lf 7379454317793767374980)) (node (lf 59927477755949) (lf 1080962874132430900) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 1022407286104293408) (lf 14430150867) (lf 14430150867)) (node (lf 7584194661) (lf 8191237152325639897102) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 1144008872278605868) (lf 990896377800671292) (lf 1220629)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 107758783856700) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 936857584076898324) (lf 1859763) (lf 1859763))) (node (node (lf 14832378005) (lf 1144034161180262490) (lf 14832378005) (lf 14832378005)) (node (lf 105015911211163) (lf 131955757547606) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 8559955859918876213260) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 8560145016600784257046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3326269) (lf 855771894291857440) (lf 1204363)) (node (lf 1035920284480454790) (lf 95665565122606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1022399588717477908) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 8117261024846317568014) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3359083) (lf 8191246172719034187814) (lf 1155085)) (node (lf 1062946280693858444) (lf 12482723894) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 1022413883442593828) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735119) (lf 936831195797438484) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691175955) (lf 1144013269854748677) (lf 8560181067388035842110) (lf 3691175955)) (node (lf 31339638464533) (lf 14630469710) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769369) (lf 124808529952830) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 8191048005539336503318) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128783) (lf 15435874309) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 1144037459110953056) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376054863) (lf 8191075021639542636556) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3490125) (lf 7969885240535582031904) (lf 122887)) (node (lf 12416524455) (lf 8265123225404600696878) (lf 12416524455) (lf 12416524455)) (node (lf 5033730061) (lf 1022401787874983958) (lf 5033730061) (lf 5033730061)) (node (lf 66528037642281) (lf 7010501416418004992014) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731791) (lf 3506547) (lf 8191210149419573297200) (lf 2214731791)) (node (lf 105015105904783) (lf 14630469686) (lf 105015105904783) (lf 105015105904783)) (node (lf 134705007206597) (lf 1022421580158320678) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175177961) (lf 6789140490831622602772) (lf 16175177961) (lf 16175177961))) (node (node (lf 5972959257) (lf 1144016568860000314) (lf 972891882009591878) (lf 5972959257)) (node (lf 1098977826827436180) (lf 9371909876321398472788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 124809066971224) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 936838892513165334) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 139653412798566) (lf 1564833) (lf 1564833)) (node (lf 53332690018337) (lf 7231952416195958210572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 936849887898042394) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3490135) (lf 7010591500505180471332) (lf 598057)) (node (lf 3959775243) (lf 102266661453876) (lf 3959775243) (lf 3959775243)) (node (lf 132506252353681) (lf 1044959918186889238) (lf 132506252353681) (lf 132506252353681)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3473791) (lf 1044936275599523896) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 963872580610670650) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 1022438073504071728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 7010591491709087449108) (lf 811059) (lf 811059))) (node (node (lf 6107389979) (lf 14228185172) (lf 6107389979) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 14228062292) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675162) (lf 5534662810227242549260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783935) (lf 8191147084731138834454) (lf 17114783935) (lf 17114783935))) (node (node (lf 12013838499) (lf 1035922479140749356) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 124803965485068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305049) (lf 8191345237617185357836) (lf 15101305049) (lf 15101305049)) (node (lf 3457327) (lf 8191327230915257237530) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3309881) (lf 7231916398394055458848) (lf 286731)) (node (lf 1368103) (lf 11543707692) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 78071969841166) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 8117243010447808053262) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885787659) (lf 3391845) (lf 8560081975002093977638) (lf 2885787659)) (node (lf 97318390292645) (lf 8855473082258443518004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 87967574491168) (lf 14698602707) (lf 14698602707)) (node (lf 7315693613) (lf 990906276761010190) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981059645083369476) (lf 11677319173) (lf 114362497417276) (lf 10182981059645083369476)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571222) (lf 13959454780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 8191345242015231868948) (lf 8121131109) (lf 8121131109))) (node (node (lf 990879889287708812) (lf 123154228772960) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1126004372998013082) (lf 1008926170010091610) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701911) (lf 6493929530858903093260) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3195205) (lf 999887084515196960) (lf 1597587)) (node (lf 2751782949) (lf 8855274920576303972398) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022413882368851988) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 6125039686479826386958) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11611021453) (lf 3539307) (lf 1044949473900167206) (lf 11611021453)) (node (lf 26941189316623) (lf 639030) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 1022421580024102948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114734831) (lf 8191048004439824875540) (lf 17114734831) (lf 17114734831))) (node (node (lf 963853893275631750) (lf 123154362794038) (lf 1044949475510779966) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 126450683117646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441764553) (lf 1044959920871243838) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986798679) (lf 6789122477532624715798) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228079639) (lf 1144040758250029158) (lf 4228079639) (lf 4228079639)) (node (lf 8523341879) (lf 1144037459111116896) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862875) (lf 7010501415318493364236) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326229) (lf 8117288053041151606810) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3457359) (lf 999913477223727136) (lf 1171591)) (node (lf 15637749925) (lf 9371954891426951331886) (lf 15637749925) (lf 15637749925)) (node (lf 1495245658788495372) (lf 1022413882503069718) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 131957033582760) (lf 7010510423617259749390) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 3288604689) (lf 3408249) (lf 990906279042711600) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 126450683117622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002018649834406036) (lf 1022435873809694758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 8117306064141126238228) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 638983) (lf 999917878491463768) (lf 12416393367)) (node (lf 34638441930775) (lf 8486511196778003169364) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608357357961290) (lf 124809469624414) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 7010510428015306260502) (lf 1007707) (lf 1007707))) (node (node (lf 1319065) (lf 95669054717996) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 16845135932) (lf 1450145) (lf 1450145)) (node (lf 1585320401457348640) (lf 855760899175579660) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309861) (lf 114359544545306) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3277145) (lf 8117396144929766834212) (lf 1384583)) (node (lf 11611234443) (lf 954862083760619572) (lf 11611234443) (lf 11611234443)) (node (lf 131956429430928) (lf 1022408385213284378) (lf 131956429430928) (lf 131956429430928)) (node (lf 1941707) (lf 8560117990604973473806) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 936856486981173304) (lf 1812127763)) (node (lf 132503030849709) (lf 8265096210403906191418) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 101161714024504) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 8117396136133673811988) (lf 2056437) (lf 2056437))) (node (node (lf 14698111115) (lf 117656804687958) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 119861129461846) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 7010402336126691033100) (lf 1810525) (lf 1810525)) (node (lf 140204310257855) (lf 936849887629606934) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8338730055520019054755) (lf 9371783753541599313964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 124808529543180) (lf 116561454579844) (lf 116561454579844)) (node (lf 15101304993) (lf 7010429358823966933006) (lf 15101304993) (lf 15101304993)) (node (lf 3244337) (lf 6493992592248802672672) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 8191147090228696973344) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 810743597149618222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1022425976594284558) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 6125012664882062114830) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3359079) (lf 990883183661121574) (lf 11476770955)) (node (lf 130304007577765) (lf 1080962874669400116) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1022425977802244128) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 8560262105793049591822) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 1144009971790233646) (lf 127557308317756) (lf 117110136283283)) (node (lf 12148170915) (lf 14227767374) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 120952923586620) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 6789095455934860443670) (lf 7852564533) (lf 7852564533))) (node (node (lf 120957017686156) (lf 126452763508836) (lf 120957017686156) (lf 120957017686156)) (node (lf 1423171021246464044) (lf 14630551642) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523620447) (lf 5903651734897633214476) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 1044949472826425366) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3162439) (lf 8117423164328507850784) (lf 172037)) (node (lf 3288670245) (lf 1035923578652573742) (lf 3288670245) (lf 3288670245)) (node (lf 614467) (lf 1022421578950361108) (lf 614467) (lf 614467)) (node (lf 62129454243913) (lf 7010483402019495477262) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301723147) (lf 3441009) (lf 8191183127821809025072) (lf 5301723147)) (node (lf 91277957943850287122169870) (lf 1035944469373550646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 1022435873675477028) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114718383) (lf 6789122476433113088020) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 442375) (lf 8191345265104976052286) (lf 1677910037)) (node (lf 99517816152213) (lf 983118) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 1022438074846249028) (lf 123709622493385) (lf 123709622493385)) (node (lf 17114783959) (lf 936836693489877014) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858203) (lf 16107233392) (lf 6375858203) (lf 6375858203)) (node (lf 17114325167) (lf 15435874404) (lf 17114325167) (lf 17114325167)) (node (lf 123160269373654) (lf 7010510422517748121612) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440927) (lf 6494001596149522546714) (lf 3440927) (lf 3440927)))) (node (node (node (lf 57349) (lf 3391829) (lf 8191345248612301635616) (lf 57349)) (node (lf 8560118009301034123428) (lf 9371981913024715604014) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1495254456089477132) (lf 1022424877619511318) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 131957033337000) (lf 8191102044336818536462) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 14026940559) (lf 3506553) (lf 8191327243009885143088) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 15435874358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 96763667513392) (lf 1761367) (lf 1761367)) (node (lf 16174948529) (lf 7010510426915794632724) (lf 16174948529) (lf 16174948529))) (node (node (lf 14563877013) (lf 1008922871206674439) (lf 1044957173300133982) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 1080980466318475348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 999917871176597592) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 7969741119849947774998) (lf 2056379) (lf 2056379))) (node (node (lf 1843361) (lf 8043591158634331406380) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 1022399588180606988) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 8191210129628363997196) (lf 15101321437) (lf 15101321437)) (node (lf 3309863) (lf 8117423161029972967450) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3391835) (lf 114360215633956) (lf 1384581)) (node (lf 12550758563) (lf 117659824472116) (lf 12550758563) (lf 12550758563)) (node (lf 5839167571) (lf 1022421579353014298) (lf 5839167571) (lf 5839167571)) (node (lf 1958059) (lf 999877188910546958) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 981879285692973100) (lf 972891881070067768) (lf 12013707411)) (node (lf 16174686383) (lf 119859250413626) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 1022425979412856888) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 114359141892116) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 1144031962022789206) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064422427) (lf 1035945568885309526) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 8559928838321111941132) (lf 6510321749) (lf 6510321749)) (node (lf 2089185) (lf 855766396733718550) (lf 2089185) (lf 2089185))) (node (node (lf 88255274378863047984037892) (lf 954857687056285740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151012419) (lf 1044959917515800588) (lf 56630151012419) (lf 56630151012419)) (node (lf 15101206689) (lf 5682272792713718054926) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 936838893184253984) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 936849888300695584) (lf 1138823)) (node (lf 96218610196643) (lf 9371756733043346669614) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399367) (lf 1022438071222370318) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 7231817309306648477710) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3506535) (lf 8117423167627042734118) (lf 13624270987)) (node (lf 1062946280693907620) (lf 139650057355316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369429) (lf 1022439171941974048) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 6124994653782087483412) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295670933) (lf 981883680853491719) (lf 1044957166320730172) (lf 14295670933)) (node (lf 837768498751226002) (lf 117655797940302) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287332425) (lf 138003608223804) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 7305604289999667413014) (lf 2023543) (lf 2023543))) (node (node (lf 6375612443) (lf 819205) (lf 6375612443) (lf 6375612443)) (node (lf 34638576148527) (lf 1144034160576233562) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 6789122472035066576908) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 8560289131788860375062) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3375437) (lf 936856485370560544) (lf 1220741)) (node (lf 7046832169) (lf 954858786567913518) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 1022435872601735188) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227497) (lf 8117288046444081840142) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95667176464518) (lf 3359091) (lf 990888681219260464) (lf 95667176464518)) (node (lf 105015240155303) (lf 117655797940278) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510599237781) (lf 1022413883576811558) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662171696) (lf 936836693355659284) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214797333) (lf 102263507845178) (lf 999913479639646276) (lf 2214797333)) (node (lf 828761849185206420) (lf 8265105231896812109908) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008925627905638552) (lf 1022435875957178438) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 66528305946681) (lf 8560009908611962896406) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375858191) (lf 1106040) (lf 6375858191) (lf 6375858191)) (node (lf 12819308705) (lf 17046683748) (lf 12819308705) (lf 12819308705)) (node (lf 139652943790294) (lf 7010555458514021908492) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211553) (lf 7010555466210603302938) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204817) (lf 3359063) (lf 7010555471708161441828) (lf 204817)) (node (lf 3154468899) (lf 139649654702126) (lf 3154468899) (lf 3154468899)) (node (lf 12322920488879339945998) (lf 1022435872735952918) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 909387) (lf 936845489046159374) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3359103) (lf 114361557811256) (lf 14027071633)) (node (lf 62125695688745) (lf 983094) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775720983) (lf 114361021259824) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 7010555462912068419604) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 116556286296071) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 1035944470581657684) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1130525567025397852) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902398014) (lf 792716001816215574) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422871587) (lf 810742498980167724) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1022408384273760268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 972891878117277708) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 936857584479551514) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3539291) (lf 936856485638996004) (lf 1646737)) (node (lf 24741897609229) (lf 119858847760436) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1022438072027676698) (lf 6107619411) (lf 6107619411)) (node (lf 2056363) (lf 8117423154432903200782) (lf 2056363) (lf 2056363))) (node (node (lf 14161207443) (lf 1035922481355735084) (lf 8117540271112959230008) (lf 14161207443)) (node (lf 16174686381) (lf 9371954898024021098554) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 1130525564609478712) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 936853186030321684) (lf 2056419) (lf 2056419))) (node (node (lf 10403094669) (lf 1035947770123173978) (lf 10403094669) (lf 10403094669)) (node (lf 94905178115550791936065562) (lf 8855473100950141190230) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305045) (lf 666609714691473420) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 936853186164539414) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063587) (lf 117659287601196) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007083520195) (lf 1130488178395004942) (lf 127007083520195) (lf 127007083520195)) (node (lf 843875) (lf 6493929531958414721038) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 7305658338692754096160) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286727) (lf 3178809) (lf 6789194540624220913696) (lf 286727)) (node (lf 810740302977712260) (lf 1035922480349102124) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466154191170060422) (lf 792711606386950158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 7305586271203111387150) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3490145) (lf 6789194543922755797030) (lf 1138699)) (node (lf 33538124849165) (lf 98964100382772) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 1022408385615937568) (lf 14698586323) (lf 14698586323)) (node (lf 925805) (lf 936857583674245134) (lf 925805) (lf 925805))) (node (node (lf 10182836929063844724740) (lf 1144008872412823596) (lf 999903577189630012) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 124807723647036) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 972891878654148628) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 123154362826848) (lf 14832377997) (lf 14832377997)) (node (lf 102816351084699) (lf 14362280022) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 5682272791614206427148) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 936856484699471894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3350935) (lf 114359947198496) (lf 1335435)) (node (lf 1035923583082487942) (lf 11677384750) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 1022405086275698708) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 8191048001141289992206) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3020038157) (lf 3391851) (lf 972891879862108198) (lf 3020038157)) (node (lf 1433647) (lf 1144016568389681206) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1022418281489170468) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735087) (lf 8191029990041315360788) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 1144013270325116980) (lf 972891881472720958) (lf 5838921751)) (node (lf 33538661720085) (lf 1144034160575987790) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 138002669486142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 8559982887014198624278) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612431) (lf 15436128358) (lf 6375612431) (lf 6375612431)) (node (lf 8523341883) (lf 126458870415456) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 8560009903114404757516) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 7231844337501482516506) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3359055) (lf 8560181050895361425440) (lf 188423)) (node (lf 15637749927) (lf 119858445107246) (lf 15637749927) (lf 15637749927)) (node (lf 7315628101) (lf 1022405086409916438) (lf 7315628101) (lf 7315628101)) (node (lf 108807751456828358694338600) (lf 936838891976294414) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473615) (lf 3539315) (lf 936856486444302384) (lf 3288473615)) (node (lf 105015105872015) (lf 1035951066443415606) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330671253) (lf 1022424878693253158) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 7010501419716539875348) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 119855827861582) (lf 990906280519106630) (lf 5973155865)) (node (lf 1098979476296204436) (lf 981901275053113428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52233044189211) (lf 124809335406684) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543862660726840) (lf 8191093041535610290198) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6509830169) (lf 17046757502) (lf 6509830169) (lf 6509830169)) (node (lf 12416589985) (lf 16107110512) (lf 12416589985) (lf 12416589985)) (node (lf 53332555800609) (lf 936849886958518284) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 8191183115727181119514) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3539287) (lf 7231952429390097743908) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 9371783757939645825076) (lf 11745468587) (lf 11745468587)) (node (lf 131956429430984) (lf 1022405086678351898) (lf 131956429430984) (lf 131956429430984)) (node (lf 109412288176133264657432618) (lf 7010591488410552565774) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812111379) (lf 3506559) (lf 936853188446240824) (lf 1812111379)) (node (lf 11216124826914795094032) (lf 1008908577555464250) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215052822) (lf 1022439173015715888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 679987) (lf 7231952420594004721684) (lf 679987) (lf 679987))) (node (node (lf 12550627475) (lf 1144030862511161428) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 1144030862041350228) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029609626) (lf 5903597691702104670220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114718431) (lf 8560081966206000955414) (lf 17114718431) (lf 17114718431))) (node (node (lf 11476983971) (lf 11543167020) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1022421578413490188) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961569) (lf 5534689832924518449166) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506479) (lf 8191345245313766752282) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 936845490254118944) (lf 286739)) (node (lf 30239724199971) (lf 139649520484396) (lf 30239724199971) (lf 30239724199971)) (node (lf 4899528773) (lf 124804099702798) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 8191029986742780477454) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812062219) (lf 3424613) (lf 936849888703348774) (lf 1812062219)) (node (lf 97318390292621) (lf 1035926878395613236) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 124805307662368) (lf 14430134467) (lf 14430134467)) (node (lf 892973) (lf 999913476015767566) (lf 892973) (lf 892973))) (node (node (lf 10182981059645284720644) (lf 11678031918) (lf 118761215164476) (lf 10182981059645284720644)) (node (lf 3959840787) (lf 963886874261880910) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 15235416124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131093) (lf 8560280123490093989908) (lf 8121131093) (lf 8121131093))) (node (node (lf 120957017735316) (lf 15033475168) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126002723126591642) (lf 8486511200076538052698) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338135) (lf 936831195260567564) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 972891878788366358) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3260741) (lf 1044923081459990560) (lf 1597603)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 1022418280415428628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755045) (lf 6493974567954688507918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 3285391) (lf 8191345251910836518950) (lf 774698310208405636)) (node (lf 34637904994319) (lf 139646433083446) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237843) (lf 1022424878559035428) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194287) (lf 8559982885914686996500) (lf 16175194287) (lf 16175194287))) (node (node (lf 117657945956486) (lf 8926462006) (lf 8117540274411494113342) (lf 117657945956486)) (node (lf 93091568007182266614972436) (lf 819278) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441764505) (lf 1022425980218163268) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798647) (lf 720658407778156566) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375563287) (lf 16107044869) (lf 6375563287) (lf 6375563287)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 7231862344203410636812) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 8191075029336124031002) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3490127) (lf 1044949473497514016) (lf 1237127)) (node (lf 12416589993) (lf 11677761582) (lf 12416589993) (lf 12416589993)) (node (lf 1495254454881517580) (lf 1022418280549646358) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1080992019110232232) (lf 7305658328797149446158) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956877) (lf 3424633) (lf 999913478297468976) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 819254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 1022438072832983078) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 8191093040436098662420) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563877015) (lf 1105998) (lf 1044953874765250648) (lf 14563877015)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 138003609157726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 7231871356900223533078) (lf 1007675) (lf 1007675))) (node (node (lf 15100813465) (lf 6862999537914772619308) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 124807724097604) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401457315872) (lf 114358605021196) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 999883785980313626) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3293529) (lf 8191183121224739258404) (lf 1646727)) (node (lf 11745452195) (lf 116560312827956) (lf 11745452195) (lf 11745452195)) (node (lf 1080987069898621072) (lf 1022418280818081818) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1941675) (lf 855761998687207438) (lf 1941675) (lf 1941675))) (node (node (lf 5570256915) (lf 810742494416699399) (lf 7969876246530466807864) (lf 5570256915)) (node (lf 11879702697) (lf 116560715481146) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 124806918275128) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 8191183112428646236180) (lf 2007267) (lf 2007267))) (node (node (lf 14698373275) (lf 1035945571099918422) (lf 14698373275) (lf 14698373275)) (node (lf 101716906541208) (lf 9371927891819419615318) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555817045) (lf 936826797213990924) (lf 53332555817045) (lf 53332555817045)) (node (lf 9408965512754617893054) (lf 7969822184643240591382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 11543363628) (lf 1351717) (lf 1351717)) (node (lf 116561655931012) (lf 1022435872064864268) (lf 116561655931012) (lf 116561655931012)) (node (lf 15101272273) (lf 936830095883141134) (lf 15101272273) (lf 15101272273)) (node (lf 3260721) (lf 6789140497428692369440) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560081971703559094304) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8486313017503677579310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 114358739558414) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 6493947546356924235790) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3408231) (lf 999890383050080294) (lf 13624254603)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 124808529707040) (lf 1744981) (lf 1744981)) (node (lf 7584211047) (lf 8191345238716696985614) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 1144009971924451374) (lf 990910671452045372) (lf 12147957909)) (node (lf 12148170899) (lf 1144030862041055310) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 124809334456380) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 693636810013884438) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813719) (lf 126450683117575) (lf 2214813719) (lf 2214813719)) (node (lf 173726931304500) (lf 126458467762266) (lf 173726931304500) (lf 173726931304500)) (node (lf 52232909938767) (lf 8191048000041778364428) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 8191327228716233981974) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3211591) (lf 8191210140623480274976) (lf 303109)) (node (lf 3825541157) (lf 11677581358) (lf 3825541157) (lf 3825541157)) (node (lf 745547) (lf 1022424877485293588) (lf 745547) (lf 745547)) (node (lf 62129454243881) (lf 7231844330904412749838) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301985295) (lf 3457393) (lf 8560118009296671146032) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 116556286296118) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785941) (lf 1022438072698765348) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 720657308266528788) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 1105974) (lf 8560289153779092930622) (lf 2214797335)) (node (lf 101716973625493) (lf 139646433427534) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 1022439174357893188) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577781975) (lf 7969714098252183502870) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228046863) (lf 983045) (lf 4228046863) (lf 4228046863)) (node (lf 140200551866543) (lf 16107044964) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479638) (lf 936839991353720844) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3490079) (lf 7010510430214329516058) (lf 3490079) (lf 3490079)))) (node (node (node (lf 139271) (lf 3424597) (lf 8560289137286418513952) (lf 139271)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 1022425977131155478) (lf 43435743043599) (lf 43435743043599)) (node (lf 893003) (lf 8560036925811680657422) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 3187075) (lf 8191345257408394657840) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1144040757645852726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 124806381404208) (lf 48934106587207) (lf 48934106587207)) (node (lf 8892402629997261095088) (lf 936839991890591764) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416458905) (lf 1008922873824018516) (lf 8191345279398627213400) (lf 12416458905)) (node (lf 93696104703966975552176150) (lf 116556286427220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610379350227) (lf 1022439175700070488) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089087) (lf 8191102048734865047574) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 810742497637990444) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1022401787203895308) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 936856484028383244) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 8191210137324945391642) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3440987) (lf 990882084149493796) (lf 1646725)) (node (lf 12550758539) (lf 8265123228703135580212) (lf 12550758539) (lf 12550758539)) (node (lf 6107603027) (lf 1022424877887946778) (lf 6107603027) (lf 6107603027)) (node (lf 1859787) (lf 1044913185855340558) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 981879282806915079) (lf 990906279579582520) (lf 14161191059)) (node (lf 132503030849681) (lf 1008908577824047162) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441649815) (lf 124808529903672) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 990873288056471572) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 1144031962157006934) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665770) (lf 1080981565830103126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890978005) (lf 5903624713299868942348) (lf 123709890978005) (lf 123709890978005)) (node (lf 1974497) (lf 114359276109846) (lf 1974497) (lf 1974497))) (node (node (lf 88255274414891845003001860) (lf 116559775957036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 1022398488803180558) (lf 56630687948871) (lf 56630687948871)) (node (lf 8302034753247350751392) (lf 5903633721598635327502) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424565) (lf 8191093047033168429088) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 7969822190140798730272) (lf 1204359)) (node (lf 127005338427555) (lf 837765192095285294) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1022439170734014478) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 7305604285601620901902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476885643) (lf 3178857) (lf 8191210143922015158310) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 102259816349750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 1130525562998865952) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735143) (lf 6493929535256949604372) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 12080685108) (lf 936856487383826494) (lf 7822230218758660702340)) (node (lf 1482805) (lf 14362001486) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 127550328954940) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 936833394954944534) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780943) (lf 1089636) (lf 2214780943) (lf 2214780943)) (node (lf 4228341815) (lf 139652607492186) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 7305631306099873546252) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 6493974574551758274586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3391821) (lf 8191237162221244547104) (lf 1351813)) (node (lf 7046897705) (lf 116559910174766) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1022438071625023508) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 8191075022739054264334) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95667109314694) (lf 3391859) (lf 999895880608219184) (lf 95667109314694)) (node (lf 97318524477583) (lf 14362001462) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771141) (lf 1022418281623388198) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194345) (lf 7969714097152671875092) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410069) (lf 12482723845) (lf 1044949475913433156) (lf 3825410069)) (node (lf 1098979476296319140) (lf 963886875201421396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 977398781112287384) (lf 1022438074980466758) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 66527500640313) (lf 6789140491931134230550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551960982613844508694) (lf 139646903238776) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1564857) (lf 131956831289446) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 936845488911941644) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 936845489851465754) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335889) (lf 3408215) (lf 8191147092427720228900) (lf 335889)) (node (lf 3959808043) (lf 12080037940) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339913230) (lf 1022438071759241238) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 909355) (lf 7969786151448175050766) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3383707) (lf 972878680487854136) (lf 14027202705)) (node (lf 62125695688721) (lf 139646433427510) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 124808529838128) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 936845489448812564) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 116557293224020) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 126458065109076) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 1044959922884509788) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 7010555464011580047382) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87650737709102135901454371) (lf 98967589650476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 1022413881831981068) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 999913475881549836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359023) (lf 972891879056801818) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384601) (lf 3318163) (lf 990906278237405220) (lf 1384601)) (node (lf 33538393350181) (lf 8486511179185817124916) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586627) (lf 1022439171539320858) (lf 6107586627) (lf 6107586627)) (node (lf 1663147) (lf 8191210130727875624974) (lf 1663147) (lf 1663147))) (node (node (lf 12013756563) (lf 11543085061) (lf 8191327247407931654200) (lf 12013756563)) (node (lf 16174686377) (lf 102262635266106) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 1044959920468590648) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 8191210134026410508308) (lf 2056403) (lf 2056403))) (node (node (lf 14832328853) (lf 14630821978) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124557991190806554) (lf 1035945570093285462) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160135155924) (lf 7231790286609372577804) (lf 123160135155924) (lf 123160135155924)) (node (lf 3227907) (lf 7969849206241004863510) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499043) (lf 119858310889516) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 1022405085873045518) (lf 127008023060679) (lf 127008023060679)) (node (lf 811075) (lf 6789077437138304417806) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 936839992695898144) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548871) (lf 3227961) (lf 792721499374354464) (lf 548871)) (node (lf 810742502000967812) (lf 126455380754476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575462789254) (lf 1022413881966198798) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 59930430971941) (lf 936831195394785294) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1006739467) (lf 3514795) (lf 8117360117232259432486) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 12080414772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916739) (lf 1022413883174158368) (lf 14295916739) (lf 14295916739)) (node (lf 7584194605) (lf 8191246159524894654478) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981044251920580612) (lf 95666571755566) (lf 114362363183164) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 12483231802) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 108858295500860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 999913476418420756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832279693) (lf 1035951068658057312) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998078634) (lf 1144031961552978006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338139) (lf 5903633720499123699724) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3547567) (lf 972865486348320800) (lf 1597579)) (node (lf 1035923583015338118) (lf 1144009971319881774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 1022407285298987028) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 8559982882616152113166) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 990906278371622950) (lf 9887652990688889487364)) (node (lf 26941189349391) (lf 116553870327862) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632900) (lf 90166597746724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449731119) (lf 8559964871516177481748) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 1144013270459334708) (lf 990906279982235710) (lf 84023517546404981246148614)) (node (lf 64325524299797) (lf 15033172046) (lf 64325524299797) (lf 64325524299797)) (node (lf 103972048106303450790821912) (lf 972881979761164350) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 6125039690877872898070) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858209) (lf 15436144742) (lf 6375858209) (lf 6375858209)) (node (lf 4228309039) (lf 131956428636256) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 6789140486433576091660) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 936836693758312474) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3408207) (lf 972891879459455008) (lf 319495)) (node (lf 11879653541) (lf 9371927869829187059758) (lf 11879653541) (lf 11879653541)) (node (lf 6241689613) (lf 1022407285433204758) (lf 6241689613) (lf 6241689613)) (node (lf 132506789404873) (lf 8191093037137563779086) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731789) (lf 3252619) (lf 936857585955946544) (lf 2214731789)) (node (lf 131403384938639) (lf 15033172022) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 1022425978204897318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177937) (lf 7231862348601457147924) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893333) (lf 123154362794062) (lf 1044949476047650886) (lf 10268893333)) (node (lf 31339772796967) (lf 119860995244116) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278171) (lf 138003474939996) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496542763149099064) (lf 8560027923010472411158) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6509830161) (lf 6641611587432091074604) (lf 6509830161) (lf 6509830161)) (node (lf 1515697) (lf 139654083887216) (lf 1515697) (lf 1515697)) (node (lf 1585320401457348696) (lf 8191183108030599725068) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 8560117997202043240474) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3178841) (lf 936849888569131044) (lf 1187975)) (node (lf 11611234467) (lf 963869282075787316) (lf 11611234467) (lf 11611234467)) (node (lf 123159329702032) (lf 1130491477735243802) (lf 123159329702032) (lf 123159329702032)) (node (lf 1958125) (lf 936849887092736014) (lf 1958125) (lf 1958125))) (node (node (lf 3422724115) (lf 3539327) (lf 8191210153817619808312) (lf 3422724115)) (node (lf 11216124826914660876304) (lf 12482887738) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038389123694614) (lf 1130525564072607792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 936849887495389204) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111123) (lf 981902375437156438) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 139652204838996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224362949183415074970) (lf 6124958620587021942796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114718399) (lf 828744798835245078) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013854883) (lf 1144008871808253996) (lf 12013854883) (lf 12013854883)) (node (lf 109964384813188) (lf 1022424876948422668) (lf 109964384813188) (lf 109964384813188)) (node (lf 15101305041) (lf 5903624714399380570126) (lf 15101305041) (lf 15101305041)) (node (lf 3522863) (lf 8560289133987883630618) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 7969786161343779700768) (lf 548883)) (node (lf 56628540203047) (lf 810743594062610478) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 1022421578547707918) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 8559964868217642598414) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3457381) (lf 8191183122324250886182) (lf 9597722763)) (node (lf 95119232770189) (lf 126455917625396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1022421579755667488) (lf 14430134419) (lf 14430134419)) (node (lf 16175177901) (lf 1044949472289554446) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925139) (lf 11677319175) (lf 120960238452796) (lf 12147925139)) (node (lf 92484965266054652776169490) (lf 1008922871206674510) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 118753900298300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 5903651740395191353366) (lf 8121131061) (lf 8121131061))) (node (node (lf 120957017735308) (lf 15033491552) (lf 120957017735308) (lf 120957017735308)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 8117243009348296425484) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 990906277297881110) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 936853186835628064) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 9371783754641110941742) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 81370504724500) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 6789122473134578204686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1171471) (lf 3375473) (lf 8560280133385698639910) (lf 1171471)) (node (lf 34637770711055) (lf 963886874261880886) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307530437) (lf 1022425978070679588) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718439) (lf 6051252713483388846100) (lf 17114718439) (lf 17114718439))) (node (node (lf 117657878806662) (lf 442373) (lf 8191327250706466537534) (lf 117657878806662)) (node (lf 101716973740197) (lf 15435874382) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 124808530001988) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986667575) (lf 7010483406417541988374) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228079631) (lf 16107217008) (lf 4228079631) (lf 4228079631)) (node (lf 12819325103) (lf 1080990361923141732) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 936838891842076684) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 8560009910810986151962) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3342675) (lf 8191327234213792120864) (lf 1368199)) (node (lf 15637815465) (lf 1144009971320258606) (lf 15637815465) (lf 15637815465)) (node (lf 1495254456089526284) (lf 82470016352278) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 128108541313192) (lf 936839991487938574) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10805715087) (lf 3449251) (lf 1044949474571255856) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 139646433263670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002017000365523092) (lf 1044959919260631078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 6494001592850987663380) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805780629) (lf 139647037456462) (lf 999920077514719324) (lf 10805780629)) (node (lf 34638307581975) (lf 9371954912317672259668) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 127558584238184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 7305658333195195957270) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 810742496161595436) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 1022395190134030348) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098144) (lf 999876089398919180) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211559) (lf 936853186432974874) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3342681) (lf 8560118002699601379364) (lf 1187973)) (node (lf 12550791339) (lf 8043744285419708792884) (lf 12550791339) (lf 12550791339)) (node (lf 1080987069898621072) (lf 84669039607834) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958115) (lf 114358739238926) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 810742499986800684) (lf 8117450199120411656248) (lf 10134659219)) (node (lf 132503030849705) (lf 117660227125306) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653084887) (lf 1022421581366280248) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 8560117993903508357140) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 7969633027961332547596) (lf 6510321755) (lf 6510321755)) (node (lf 17114734817) (lf 8191183113528157863958) (lf 17114734817) (lf 17114734817))) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022438071088152588) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 8191020979543525720078) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 738678303845810208) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 828750296393383968) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 810743598491795502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 124808529559566) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 6789095451536813932558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3424615) (lf 1044926379994873894) (lf 10403045515)) (node (lf 130303739076749) (lf 12080578612) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076883) (lf 1022435873407041568) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523751535) (lf 8560289127390813863950) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295441557) (lf 98965106638900) (lf 999917870841004092) (lf 14295441557)) (node (lf 12550824099) (lf 981902372551442510) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 122052435230780) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443416757) (lf 7010456384819777716246) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214813711) (lf 126452897726564) (lf 2214813711) (lf 2214813711)) (node (lf 173726931255340) (lf 131956025983066) (lf 173726931255340) (lf 173726931255340)) (node (lf 69825364451415) (lf 6125039685380314759180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 8560262110191096102934) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3293511) (lf 8560145022098342395936) (lf 565253)) (node (lf 7046766629) (lf 1144009971320078382) (lf 7046766629) (lf 7046766629)) (node (lf 614411) (lf 1022425976996937748) (lf 614411) (lf 614411)) (node (lf 66528037642341) (lf 936836692953006094) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 783705509597364358) (lf 3482023) (lf 855780690384879664) (lf 783705509597364358)) (node (lf 97318524510375) (lf 14227767350) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237829) (lf 1022439172210409508) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662171752) (lf 7010483405318030360596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3825410071) (lf 139646903238710) (lf 936857587298123844) (lf 3825410071)) (node (lf 134702591025317) (lf 17046683726) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638600) (lf 1044959921273897028) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139654554501334) (lf 8117288050842128351254) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 6375530511) (lf 1089656) (lf 6375530511) (lf 6375530511)) (node (lf 139650796044462) (lf 983140) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010940122) (lf 8191102043237306908684) (lf 139653010940122) (lf 139653010940122)) (node (lf 3522847) (lf 8191102050933888303130) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204807) (lf 3473749) (lf 8560036937906308562980) (lf 204807)) (node (lf 3154485291) (lf 11677925422) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 124808529625110) (lf 52232104501263) (lf 52232104501263)) (node (lf 892971) (lf 792711603769704462) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3219847) (lf 855785088431390776) (lf 11879456909)) (node (lf 1450033) (lf 16107044918) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 1022424879364341808) (lf 48934106587159) (lf 48934106587159)) (node (lf 958563) (lf 8191102047635353419796) (lf 958563) (lf 958563))) (node (node (lf 14563942553) (lf 116557293060180) (lf 8560289168072744091736) (lf 14563942553)) (node (lf 93696104730989123407757334) (lf 14227898452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610379350219) (lf 1044959922616074328) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529118) (lf 8560036930209727168534) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 8486313016404165951532) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1022405085738827788) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 7969876222341210996748) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 8560145018799807512602) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3473755) (lf 999889283538452516) (lf 1253521)) (node (lf 6862972516324592599178) (lf 8486484157588052852788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933443) (lf 124808529657882) (lf 5704933443) (lf 5704933443)) (node (lf 1859755) (lf 936853185627668494) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 94564711235591) (lf 999913478834339896) (lf 10403111059)) (node (lf 11879686313) (lf 8855446063959214129210) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 1022435875017654328) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 999880487445430292) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 1008926172224684122) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665754) (lf 117655798054998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 6051198665889813790732) (lf 15101305051) (lf 15101305051)) (node (lf 17047617760) (lf 999881586957058070) (lf 17047617760) (lf 17047617760))) (node (node (lf 88255274414894044227608580) (lf 8265105209906579554348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 1022399588314824718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 6051207674188580175886) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 8560027928508030550048) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 8191183119025716002848) (lf 1335431)) (node (lf 783718705347707014) (lf 963865983540707374) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 1130525561790906382) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 936833394418073614) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3211625) (lf 8560145025396877279270) (lf 13624369291)) (node (lf 1062946280693907596) (lf 1008908577555300406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076869) (lf 1044959918857977888) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927759) (lf 6789077440436839301140) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 12080021511) (lf 936857586895470654) (lf 1237015)) (node (lf 33538930286629) (lf 1144031961552699470) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865737) (lf 127558583386172) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147495) (lf 7969687076654419230742) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128791) (lf 1106020) (lf 4228128791) (lf 4228128791)) (node (lf 69823216705591) (lf 1035951066443448416) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 936836692818788364) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 6789122479731647971354) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3440973) (lf 8560172043696106668064) (lf 1613957)) (node (lf 11342766245) (lf 963865985822670894) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1130525562193559572) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 8560009904213916385294) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 3424627) (lf 936853187909369904) (lf 1187857)) (node (lf 105015240155279) (lf 1144031961552699446) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307415701) (lf 91266109374502) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194321) (lf 8191075026037589147668) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972893717) (lf 12483338298) (lf 8191327254005001420868) (lf 5972893717)) (node (lf 1098979476296319124) (lf 8486466160781729382484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008925627905540248) (lf 1022439174492110918) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 738672806287671318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613844508686) (lf 17046683653) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12819243169) (lf 15436021862) (lf 12819243169) (lf 12819243169)) (node (lf 53332690051161) (lf 8191147079233580695564) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277089) (lf 8191147086930162090010) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3424599) (lf 8560081973902582349860) (lf 598033)) (node (lf 3154468875) (lf 1144013269854765108) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644899552838074382) (lf 1022439171270885398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811083) (lf 8117360104038119899150) (lf 811083) (lf 811083))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 990893079265771576) (lf 7674638256168252850316)) (node (lf 62125695672361) (lf 17046683702) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 114361021456432) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 8191147083631627206676) (lf 974899) (lf 974899))) (node (node (lf 6107127827) (lf 14227767301) (lf 6107127827) (lf 6107127827)) (node (lf 66524279136309) (lf 1080980466855444564) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 1044959923018727518) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457101795695841518534718) (lf 936845489583030294) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 9371756731943835041836) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 828739303894351884) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321377) (lf 1044949472155336716) (lf 15101321377) (lf 15101321377)) (node (lf 3408175) (lf 999913476821073946) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646745) (lf 3375457) (lf 1044949473765949476) (lf 1646745)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1130525562596212762) (lf 6107586579) (lf 6107586579)) (node (lf 9224444023323630321834) (lf 8560145012202737745934) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161240211) (lf 11543814188) (lf 8191345261806441168952) (lf 14161240211)) (node (lf 16174686353) (lf 12483067962) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 104460248924220) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 8560145015501272629268) (lf 2056371) (lf 2056371))) (node (node (lf 14832328845) (lf 14630838362) (lf 14832328845) (lf 14832328845)) (node (lf 105015911276715) (lf 126458199326806) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 936830095748923404) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 8117423158830949711894) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 1130491476929937422) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 675618013457858574) (lf 811043) (lf 811043)) (node (lf 3473719) (lf 7969741125347505913888) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p36885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3afc191901e9f4b38d479881a91f493eae7d58f37035238ea40bc817104e4a7a956c8db11111f862fd86a10e5a083c30c42b18fc20ac2955c7f70fb722dc3ed52a986b60cea8bac25d22e94a9e23d85970a99212e45b884aa54b165c3ab52a386361c1a950c2fb05454a7e4738758a53b00ec01e9182a5370ca4447c88f116e1fda94cc039007a0bac132829ca52f38bc1918de6917f233c23888bea31f463c37347dd91ba1f7294ac22b199d4a4e3548620a30315cc8c05291807600fc26684cf0a2615ac2e3487190e2237443f85c6912f225c4678848a51f22dc447528d8d3a185a3c7c8c70f1e0192945c14b01050aee15d82208f5b23543d648bd91b222f437347918f2201923d1c8690f2f235c3d144ff8f2e13fc173528980ca029c93b878ca50f1ef40e45285a50a16042c18585163d4a169428b290b2a2dc2942c5970b362c62590cb210b422da2941cb6d0b122c92940c58b0b1e2c5a93fd27f0ade15c45a6527f971e15cc5a3446388c6020a93ec307061229723fec8cf0ff949ee3899279919e22fe45f86e6a4ef235c3cb527581b6020a3c8c791020e22b43d351e580ca479443547c7918e1f1a939c57116ad49c60ac8082a4df0bfc17e8082a4db0bac935c6ad05a113461bc92630aa5132626486ef09a149a692085670cfe124c248826b04ce00ba933c3d907a6131a932c74b0612058c8be854d24c7205c413887aa4c31d341cf8884a30f461c438523f8e5e48fa42fc8cf10bd497e34c8665114a116292ec8871099496e06e8082a4b3209c40b525785d20b3292ac2e905a1494e3ff8899916e22628fbc74d073e47da928c5d908c9493e35a8776a49b11ec2c0854aa4971d340b185870a9d4926905867ea48f05b41c5524582da45ba422c8dd1089490e392869d0ead490633a87010acd48fe0928358a47b0fd430b521381a202e28afc42501050e363a9915d071a457c18b8319242548ee8f28064a2bb1d4c33e827304ea457291cc7bd100f231c40348a5914a2364423523790da202e43e880aa46b11ec27152338d2e1d5a453c8a70cc948c635682cca4231d4c3828317063248442b4522f8ea6158c382838e87171d4c13783af071548b6137867ea433486442f522b8de21c1426543878ea609bc1da86b3070e1be43b652298a26132a913c8dd10e1489635291928ebb1d243ae52238d461d72910c0b51cf9487e0928f80910b1ca43ad47858f0a22128f3c06523ce0d9a90ec0f7025d14ee3a9838a8a6f14dc03f853aa437121c244802e8a1f04941d3820f1e95142628786f70a11486646788e08eb31d24392869d0eb1186e2fd861a9147180430282208f131e2445186648fbf199415888a511b21f7a43cc78510f1485e3a9838ca42b23644395213887e484621e802ea41f1d5c235c46b10e5483690088e0a417180c302802ea4131c9c2d08756908322dc4205207847a08dc831520591b622ba8ffc68723fe1ae43ee88dd115d480e23a85710a95203e34b87e78e921d623c1c1e7044d1e0613782d088ab17ec40788130f021e0c3ef8895114e0ad430d84550cc91e1e3c387e68fc31f84900c8cf112d47fe12b82d9056147f63398667053545968b28664a3f7199443b88b7114d47e617d829aa3ef0c241ba51f584ba0c241be51f3829a04a23abc7490ead47c62a5844f10e2237441d47e3916e1f8a8f7c7e3116e238a8f6c21f0d62088a8f5c0ef023947a6027821f0d6246728f3c80923cb22b43c851e387a6100a8f0c03f012a02b21a2c03d047e077c102433b86761bc41a251df809e090415d821ea3bb1e8c46b87baa3b7122c2b140f381ea03cc38351d986220e1a8ebc41b08d1475637c87050a0d474e27484ef0e0d47368e69046a3a34744802823d2029474611c823b2041473e8238417209947362079040a39700ec0a880828c3b180430e867ea393077c10151c180a247028e3c5d708cd471630183e6a38746f433f875102e546fe120823f053540fe8df904ca07340e4822840d207d40e62088415207147061eb8400a37f105481d51bd8ea609a433f51bb82b210ac8db51ab84ca46aa7f4cfe9200608ac7fb4fe9846208dc7f451b9845a08ec80151b7809e090c04151b584720d8a8d9c17b1d6946c62af867e89ff235c3f444f989fe13e438351af883611b28d6c6cd08dd46ae35882cea353014420f8082a34f18043a787310e0d46960ba8342a34706041a151a1877a0f1c804519f88521b3432847c591ae1f128cec23f009e077c111519b857646660278241044920ce46a8832a32f0df40e0880f11b21ec28cac3a1016a06fa8c9c7490e520eac3af51918852020a8c7c8bf119e20428c6c48b0ea215a421e8402901b2374406518b8e920c24394837d22f21d628c4d17b0b8d461e46e887e88d71e0446f446588ca01ec23551858862113a8add15b0ad145be3a9916ea2e717e4389868b22e5460e1888342a30314542e3517f823606328bec16306f945ee46d887e837b04940de517991be45de46c880ea2eb0c1c1ba517383de18428b8c753070d45be134838aa2db0d7c3a1516b8e921d6c46f878110e610d434691690dc2152a8b4c7490d4a095c3ac91678cca237c8b2c8d91149458e184837a91b7237446d51618f0a23928afc5670e0a0e328aec56722b71244249802e8c97162421883f508b1192632480810c95) (ReplayFast.packedGroup 6 0xa6a9a7c3af26051c5638a9278a4334864271534d91b6152c32d8756a6970f84344871108e6129c42b8851251e20b430684e1269318a41f7861ea68f09a49a2c16d242d4d0e05892baa6831214263533f8d62187a99ec1e304010e360b6838ca6771a4433f533987a6100299bc19509c5218e34485150e2211cc2b983e1094e112442088568fe3218c3f853358d5e1cc420e842b0c3d4cce35787310c4e187c1228652a6631b8c466532f8906131a996c245043d4cae90a854aa6531c2c306532791aa1cfc992c85b11914c8e3a483a5060e1d7c45e88dea64321e43f8531f812e02da98ec0ef02514c6e07b9319829604a298bc70b0c5a1d0298ac269242d4c4e1288650a62319cc29d489b887211ec44a889b242a4974431855308be06a4273530f85a20b4c1368222a61b217c43a51318fde1e327cbd0511f2e067c898530b812e02f2984c78d0fde0b92983c62d23ff1a248ff530591be4854455530384de45c2980c5790ac14bfe09387ad0efd4bf604b9212a5f7025c05c52f981b611a297bc2f105da020a45ac56f086a22d297ac4850ac14bce2b792e2a5e3461c2e452ef8c1a4bb6253885911214bae06980baa5d3212c43b52e78a3a15b42e352e589da14fa971c4350a954b8642592baa5b7091c10452a788ea4a8621c854aa51b0be417b8082a4d303dc09452658e1a147439f525f886a153a926c78d0fde0b9a91ec5a92407122c2b051ff87c218328fac5190e7d47c612e837ca3df093c32851c79092217c27051b381a202ea8d0c3d30809465e3bc877ea31b145c39f48ab886a22aa22ac6a708a9462e3a8926889a31d34268517d8862497a8bac74b23e1458e3a69196a2c3012c96d515b873a499246ec2d923fd23663a8915a91af0e9c8f748d58e5648f2467c051231923363a6917c918f0e7c8c5464b8d3e192a462c5fb22c1230e3a69174918317ec94648bb8d1e4a8215dc04f057522de3a492a6916b1d2c92648ad873647d2442c749110922ae3a592029153109c8e348a782ee46ca449c3c9234118362fc860c820b00cc08246178bf6185a0f9c03503e507d601a81f483e300d40f843e3806e0f8a053c031014d049e0228126821300cc0844213808e084a10ac0470429084602382108433011c10c410d806604320fbc03503ed085e0238216821700cc08541078066041a445c74d22c50fde02483f68eb71d243ad46198bf6186241ec8d91079214e46c8852910f2364445479591ba1e5242dc8dd112520b646e885a8ff323743fc4011915a0042413c8ad10591f2645687c88f3722b43cd47ed915a1fb23bec8c70ef91f4646387d08f4b231c3d24803904e200a3dbc8270f6d218e443886290b3221c42c4843910e210a3dac8870f69228645b88a683bb22dc0ee488d916e22d243ec8cf11991fd646787f490ab233c42a4825919e2232240c825090120c6412883090df20944374839904a20e2427c87d1141208643e88208fdf21f43f747d390fa1f4a3e5c87d0f951dee46b877a9057235c415481b91ae206a3bcc8d50ef11f3646a87cc8dcf231437347f191861b9a3e0c8c10dcd1e5645d86e68ccb22ac332479391521992240c84f09010c3e3f8830e83bb1f040ee40658f2a01923c6c79300c91e2e3c680648eff1e2c03240118efe00423bec77d00211dee3bd8010a5bf0f84344871108a2028c15081ed0c210de62cf83a502c60ddc372874906f2198c36f865d0ebe21ce46f88d910e6154a911c74924450dd63a6837486fb1d341be43778e9a0dda1bdc74d06f51d7e3a4875e8a9f1d2c2a745538e96154a2a5c74b0a9515363a5854c8aa31d2c2a8460f8bf2183a308c5f90c214b3602892cca597012c96552af8c064aba8f9c04d23e5484e0259212a5271804949526d84ca49b23c1c04f0f0547a611f91e8a3db013c8f651eb807647aa8f1c05123c54876026921ca4131a8c90451db8ea2476a8ecc75323b1472611f91c8a33f09448cf421f809e087a110c04f0441088e0278222844f013c113440580a21012204c0510811100e028840288030144200440780a2101a3b6c74f0ed908960278224840700f410145658ea215922b1c7510ac50e3e3a9838e8ad31d442b445618ea215822b3c7510acd07ae30281ea87b7180c1ed40bd809602f2313c6010c4d04ae026812a825f0134097412d809a04b205dc04b017502de02580b68173012c05c40ad807202b208ec03b023904a602681288c4b180431246238c02188a310c6010c41187e300861e840300f41004209807a0822102c03d0409081e01e820687cf00fc1f343eb807e0faa1f4c03f07d10fb601f83ec87131d4c1c452cf80964b3a94cc68f253149063a892409147013c45151c5807e4712452c8a50cc91de63bc8010a5bb032c80d52db816e026496cc09b0cfd4b5e383810101414b5633b827504e61c1c969c48d091e00ba050c6770cea028490552d18326063404880aca2c31a7430c484d8e921a8c22d875f22c22132967c0d325954b361eb8402a597026c05c52c98096013c16752c78e961d3457951ef8d4a169c05a919323de0ad2962c68b03de0a1a961c74b0e922e72960c0510a114afe3028677040a0a7295ec5f90bf62eca95dc43108b54ae695992b0a56f09a40bb829ea56b120c26652b38b1e161459152b1964e166c5c752af883a108c1ed529f9fea)) (q (ReplayFast.packedGroup 6 0x10fc90852a58e4e4a92943c78f250d52f62188458a97718dc39f54b98c6e1d02a5bc8e110fa1cfaa5ad25911ce1f9aa59c5a923b552c606482e3014e49dc3f454afa90e1cfaa56c73f264a185a24dc7e70cba0dd2195c7f510fa49e4195849b0e8552ae3a094a990fa22caa53c7350c3d529639e84a6a94722843e054a1a51e21daa4fc8431121527621283eca9370c143ca5499884a0f9aa4bc84b08b1525612c8374a927077c10f54778d2e1c7431b94770fcd524621e83e6837b0eac0de548f910e22c2a09d41311c1523630794870e81522e241853ea91318dc3065487910e232aa42c8db0fcd520e18a810f067d5206151829f03fa09ac017547f890a15e49bf547d82360ceaa3dc8db0ead51e69028756a5ab1d4c96a5477a40a1adaa3ac9ff13ea15b44fe40fb81f603e438354738d620b32a38c31704e6485aa37c10528db0d8ca35c80b0f5151a601683e6a8cf052c121836ca8cb20e43ea54638f9a084415280b6a8c3031c018804501c61e42a2fc33502395176215864e8f5f20e43d74f8b809201147c5545b8d5e1db2a1dd43b0f85516603e853ea8af0374237545580ee14faa29c0d908d95146a278106880f107c20349f98dd21bdc26549f393e6147428c89ee93e727cc28a89f8a89f20c43d5544d82ae14faa25c62b16f95126208878ea88f19ac33e829aa88b0da41e6544384a24f7aa20c4af097a1c1aa1fc5ed08dd50f6189836ca8771f341095415819a5052a1cc0fd0e0d50de0718106a86b078c102479d80c2017c03181f10f961ea43ce9433820a0024053542b80c2017c005800d285550c627a812aa85f17b42a0542d8f32029aa15c0a727de041aa14c0e5020d509e2808400a84b1e5c0835423869a075c10a5421811e033405c541f8db61b8ca0ec7e722f20dd2a0dc2470409506638b811b067e0d0ca0bc2490405457e01f915ea82b023c056541390fa1d02a08c7210a321604270540f8e2e486c266540d8e461c8455e540b8f2a2322a04c0c501864032763c033006e00d47634217845a085a665cd3b199618546ab54078942041aa02c6f90e0a142a8d0c4192341500e43e88e0a803075c0f853ff8522080a986cc41064a32e28add15b0aee4c343bb48d7841e235a9fec3ef08b94fee0a4812ca7f3033c05d53f7835238ca986d3f70b564c329fbd30d0b5e15642bc84650ed22e9c5c18b610a2a14dc9c991251fba06ac7c653f5846e48ea9f9c47327694fc634493aca7df1e6c3d34451886a1142435d23b10d54fb638e875a90d721ac29353eb81ee04aa9f4c6dd0cb6152a9f3c30506a54f9612b939aa7c704941a953e18e2e1c1a36fc87b10f2496447286dea7bf10ac32953dd83de1c4c30753db875622129ecc30524f14f5e331837ca7ab45dc46653d3875a1d6a36fc3a50eba1d6c32e86df06f94f461d693cf8d4a1d729e6c3a104ba23329e5c265053d4f2613282d0a78f0b5c0e183cca78b07bc19453c188ea15329d6c3e10c214b5618892d523b14dde08d9376a71310e4353845ea4431abc313515b8ad62b5c5cb9221160a0e74184816322b62f1c9c4854f0cc6196c466917923254e26184839d2759456e5cb9221160a058c56b839d261a456c1d993691faa1ccc90e921f1705456e58281630e9615ac52a915b115a15ec40a9389174d48865cb930d15ae48845e383ab0e521d6c46f921511c6212c2b584350a9e05741c58a55271a2cc2910cad707620e1c52a83a724421db439993c1170548861c38a550ce614ec985922116614f0e107923e8f0f02d421882b50ccb1e1c33253c1a726487a9dfd2d5242d4ef639a8706a777023c01753698d664da29dcc3af27414ede3519192a61b174c98653b5824a4ece28b84e2a763051c09453af8622485a986d30d0b6d4eb643d887924b22394466865d23254eae394887510f249e4472865923254ea639a8620a4a7494c1a8538b86220e22986cad70afa4c345cb53598e2e046c266530d8ed21d943a7856b0e962e9c5e2843516624c34582839d0612058c9c5924b14aa21dc43d884b24b20df412a865d04b24aec50480af24a94c365d3930d1706120c3918435136626bc2b5935914aa09bc9d0838b26062a540ae817d02ca05a43788703062e1c3c1af854f005e21dc43a884110fa1d0c28984cd07ba0f5422486810cfd4d661d39358a61b1c8c092847b0a324c3445a5359854a119459880b51cee4c2c9ac53a784ea14ea986d30d09c54e961ce83092747058c1be866324954e8613791d8a73f04947be539d90fa1d0a9cdc0b50d4e0aca9ccc26505d20a7a9cbc19503323df29cac81d0f4a04129c9c12f243a03e41c45391861248fa9c7c08100fa15029c6c0b50d4e4aea9c5c163115a20549c4c879086a492a8adca55160a2d8412e847522b54e1e33e829ea46b04943979234a70b10e405a86a708b54e0e1848376a70305340964a2b874e0e745155249848608920b7c17102de0e0c924537f8e2e046c265537d88320f9a9bdc3e709914de624184caa6ef1c5c19f537584e645c29b9c07708dd4dc6188833ea6234c443b6536f87821db29b6cf95033a3a429b5c14902514da61d9876ca6cf1e5c3c5536580ee15029b1c3b126a94d8612c830706f54d7e1349170a6bb0c44383535b90f223943ad53598a764d5e04c80bca6ab09a48ec535384e609d490d535183fa) (q (ReplayFast.packedGroup 6 0x459e2fd91670eb1589e0ce81a11cd157ce18a95f28f4704fc3d153858b3a4e12b12c59b0a9d588e235875eac4310ac2a05271849a49c2b0fc6b10c4558761f380270159586e1238200ac33093c329561789ee04aab0ac4270a79584e212864eac231cd4312560f83ae07ca163c271058e4b62b06c0d325f5501e072813f280d582e34786d4a857034498f479da8561e72b04c3230219581e35a8468ac0b4ccc32456038bde1502b00c03f01b2020caffc02107cd57f63f687beabf703640564895849e2252afcc09f013a19faafbc1a51bfd57d61e983e6abe70c4c01755f1805a080aaf7c0d308cd4df64fc84c926fa143293ac14924e94d763a9935cabdb4c548de95eb82d2059490555e981a24582af3c4310891579620d840296db579458f859d16d957962d1859916495156124829885a701eca2a42cb85a619cc16542b38d360acaaf1c26505d2539414f55e191ce1d72aefc5650ace122c2dc55dd8d660ecc13783cb05a1576e74884dd1d0d06f62d281bcabb3180c1f455d7ab9e06faaead23322f61732ae9c0cf25f5574624585af0ac106f69ed81bd2b9f1ed447255cd85e649aaae5c3cb0da957263958517264d571e12e88c6ab8b1aa430f5437826650da59ec60b1679570e3168366a87309e410340ff81fe50e2ae0c28f0cfd56fe20e8082ab7b012494355bb8d6a1192adcc4290d8a194aadbc0d3017156d64058366854717940ab854085330a6433682a2ab6717842a0540f8046007400a8029281d1ebe09387af07ed56c60ab9572a84b149ca128868ab5f05641b642c187ee0b041f155ad883e100aad5c41b080156a620f8400ab4f0f4c20c83e8ab4b108c29c55a384a2020aad0c579090a159aacfc0cf017156762bc85b2ab37109ca785599883a1002acbc7bb03915656077812aa353092c8d45593890a158aac8c4270bde14faa24c0492891563e00a801d010556360f1831aab17004c00d8082866f0cdc1978706a86749dca195589827a0c848da946ba8d60432ac3c07700f614fc2418540ab0b109ca6f558387aa0f9a8d6c4290bce46b2ac0c32f04090ce6128864e8663047419883390e0d50a609d9428812b024c04a867eaaff13c4abb557d884e05342788538aaf700cc0e487bb0f7a1e5c3c78003020d55e621283e8a9b308fca6c479180661e42abbc14d27d555d62418510aae700e406a8082a87f109ca1f42c1905620d215cc2b9058219faab8c0d9012a02b2ab7c07700fe119aab6c4250ca555ae3c6880b06c555a63e982148f47041c3d18524aacf03dc8f953398456075c0fa519188324ce244ac0dd2321221e3078887112955966ab85c31abd558e04b920aaab319dcaac55619862329467683251859557e0618c16aabb102ca9d9536aab7236c3ad55598542506c14f5557984a04fc64b55558da611925a8c63116a1554e190813d020955462139456aa9f223443b551f8c02553c1f0951eaa9f18dc31683e116b154e63008a81150a18c45415537aa6e353a94ad539252a32e2aa6c3252801552e3678648aa93050c09d8c3aaa8f19dc30086052a8b46fc1115527819a549aaa1c03d00720a82aa0d23b0e7a20241b3553f8112029aa0dc6052835512e0a984bb0a812e060628c1696ef18045c0944b16ed546e300873d2a352a4e5498a8caa7b0c945354c31aa7a30c418f8c26aa7b0c841918ca8985333041908c28aa77179ca295539846e08c46505537882a34baa98d5310f1554d60638beaaa671e3c3c5879928671e5ca1955318f2e0432a97c4c507d554b65bd8b770c622dd2a95c33529dd54a602380431805549e04780b6aa4b5494674822d199d549611d8231197553f620e94fcaa47325461bcd430b86352a5becc3709ba308a1bdc8a110260dea5bdc60116e62df431b8b7aa8ef1a0ca3b55219866128c690551f8c022d7ca8ecb550c562d6aa8dca8d150a2a4e3158a92aa332a0ca8bc62d151553be30294eeaa2b33e439e8d50aa27182c64855118092011462a550f8196493259fc601167e18b459e550d8dea1c04300860308061432a85c4a514d5542664a95079a8a17146a155058cc61542a81c60504960812977c68907c24bbaa80cc910946325aa7fc603096e0fa295fc06f00f2036406e92bea9fb180430184ed080953ee21083e6a9f30d3462254eb807653aa461c42128a5205e1d18817118553de3bd87e8a9eb088c16654f3868a0b32a78c0d908cd2c662d38b18a9df09241024b218eaa4a145904d559912320c1918c249a7f34fc6aa84dd18bd53b61208220a9d703c4048920aa9d3180403f807d0c99539e0b58167005d48de34b871d0fcd47968f2852486cb0d9491b8526a9cb199c33682d0a9c7079c18d5431829a50c2a70c41d0a79537e06d84668a0b03ec09444fd89fa141438354dd81f604baa6dc243044547ae0a391eaa9b3077c100541188f650429bac31726e95226313932d0c3d05c60b893a6a17b1c2ca444dcf9b9e41dc13f90bca9af1b4c1e654d5819e4c7a908c7052421534e33e827304ea23629ced39d11c1534639487e6a8f751ec46454cf8e6a4b529f0c48327c15336464874291ab17ec46a54cb836a38c22aec1490255155638285550aba45741c754c9a30e4b9aa63c3050e5e1e52a62c5af0ed9530ea5486b6a64f1a642fd8631264d53060a5812ca97f01dc09452118ad2) (ReplayFast.packedGroup 6 0x5cbe33e8566ae5b00f401d8342ae571acca62c73329895ca61ad83e10e1a209442a93ad23fe07b439e833b020612aa8b3c69d22cd5c9e8048f5d033a3962907c6f90ed91f7e2fd86a1041e1f7a186d20f11550c2e186830b0ef21f0c0f846df82c6167c36f854cae4b1a943f34b198b4a2c62518c6a514615c8e31b90bd093e1cfab90c46b2541126e40888e10935507e330941eae3f59a446f52b1a5622e442ce8b28ae3b058c36f96da94631a8c518522d8d5a48b2b1fc6ad2c7d5c6e2118540ae33142c284848d08055c5e0b6938aae2b0c44b8557139cf63dfc0ce9032ae2310841f6570f82c643ea9e0d67329114bc62b692f127815c362c194c92df95c2e1da9302a9371c8ca4d56fd8ada5bf2b84c6af0c3d5c1e390940b23195c1621183ecae07234439f56c988ea5b22b80c7330a0d461e8c388aaadff033c8b056fd8b064a9ab7dc299030e0ceab7cc73d20594ece23993b2adef09949e4966f2842077c14e54a5a3fe0f84a5256f5a82a062227ec05125a613f408056f38cea1c1aa90d5f30e0d4f8e39793e29a53548469444a987c212a2b78c4970e855bbe35388a089331cfc24c90bcaddb013c0288626add7020411056e98b3a4a9a195c723060a0caab73c16d2ca15b960ae9650adc7077c11046198d2a18c438f8618adc315dc0b694b2adbf039408256dd8c621c7c3a056db82c65a6ab6cc6990d714a8e015802d254512a625484510206028c0c456d7887e10f4af9802f03fa0cf2b6ad49f08a315c4228518d8e1a4632b3bc70d2ced5b1638696c4ada71a6435b56d187c242f28c6c72123195b3e03f807d0ca55b3634c86370d060f84a47d0bd291e1adab65c8110aa2197c93c56c9ad0e43eab31c6212cc6189ab63c63117655b162fd871f2cd1594e1899652ad871abc3988620ad4b03c408e56878e9a21d443d927924b219841be432b8e1a0caa87dc5712d0d226e1fa889b11a943b687696a521f5415682a8e3f036e3ceab29c2672ca55b0601e803905315afea2d8648ad7b05cc0788192ad77082c31053b38e424ecab5cc02b02e55ade07f8172ad0b0f84b4254a18ae252829ecc72327b14a4e39a9292ad6b02d42ce8e68ad67035c05656b1a0263e740d68f28ad5f1a344504f3182f60cd414c4e359c6a06dc79856ad9e6a06dc71c56ab9c623cb40db902a87ab0f5422050eda1f6128425290ecad5338ec79b81b720a557deb5395f71eed5a9e0d0819d1ce55a8eb1396a2ad4b3b9424f8ee8ad47407c79581b71c5d589eb138f6f034a37f2b50cf9f203e06b4795569f9d323afc0db8de6ad3b368c6b281b71b0d5a6e23a859d0872154ab4cc6990d755a5e2ce88aaad2b06946fd5693841e59aab48c3b52d1f09bc29d54d3a9a6484490b568d978a5a2e5da862d17795a2631b8bbea9431c441f094a12d0f11d4b4352dfa51e210496f5687886a1542b42c6830c6e42f4a4786b8a94352843085683a63204a408a833ead030f541f5567f8d361ae2b3ec19301ae4b42b3dc3d507d159e62bb94b2acef1c8428b8742aceb054c08e567380a20ffc017485b90b622bab38d2fb059548be0a6812aa1f743ec77584a321dd1596917867d0ac959be166921305a959b68ea91f30a2159ae38f86950c6218649928740acd31d2c23a88bcab931c34ae45667a9a648441c756659132186a995d2a508f6165c99588deacc7107c32956618fc61ffa9a8c26726a1597e947888d0c1e09f435c565da61602f404c9216acb753040968147067d59662bb8493acaa539c2b185650926595e21f802eacab124421e8560aca707f40f549598c022564905565186224c52b27c6830c6e223435b564d887a10fca73802f021e0632b25c7050ac1592619d9447053205ec2b34665887219949cd56478d1e09a414d5635a82648da158c20f056258d21bdc74d06f559161288652a4a7083c92996438c5a1f82b20c6ad04ca0bac34782cd068a0a6ab1fc2650d1e19fa268c59f02c61d743ad865d0cb61b74268563d8aee0e32b1dc7130c6e58caaebc6a50b4e02d4aeb875ea95752ac35c56398c6e118ab1bc6830c56221cb1a4463875258cca01923688c3118423156358c561f82a4ac307072252525a8c63716a158ce1af87230e811e1e3538786aaf704ecabd4365828a0d929dfc753277d05be3a9816ea2cf1d248b3537d89064df2a12c13f28490cc60a88330aa8f19a4aa3546f827a51ba993c72b264d226e2ce889aa76b1cbc9da53ab8e924eaa8bec68522f945d621a9174a3ef1ca48fb5461826a5182a2ec25128b9507e32c941ea7e71cbc9f948dd8d3623721bac30906e958a63579628a9a31a5ca68563182960db2b04c13d2c1158062109600a4eb013493a5455849a5152aa6c22b2a9958be09d8106a2b715fc8ad562d8b264f6a98bc71f262d4e362c8938c83bb17fc0ee5617829a585ab15c24b2c2556460ab9590a81f044ca07558184925602acac1472b2955f62eb957caadb092cab655598bde5612a00c22b28014afe33492bea17b1a0c85e54ff8cd25562a2fc15128bd235634f88d4a84f106ca1353ff848e4ffa9dbc5a7276d231639288c491831c9446042bb84820aea456c74d1159524e11f9492a96b108ca7f545b8e62516a966c41b259947a60ef91e8a3c710648f151c9807a47228fbc39f296a47da1bac259073e0dd2b14c7312911)))) (q (q (ReplayFast.packedGroup 6 0xc24bc186970b521d24391870d0aee074ca59923d02ba059c46388ad0cae1984131826104b21adc93c8643165a48dc470887d11c622343aa87230e1a169c23b83b7143244cc1af96f088ef11dc23c86710cfa19ac24b83bd07824b248b6829b053e5ce40ef9740a2db277448088fd06be5a643be901f01961fac17144978e461c34899973d092e45b44ee53238b52122c3ba87230e1a26cc4d78a9506be0cac1c88a090aee5d54b2c94b3247a2cc40ae866b0ce21a8c9db85a7118e2384330825d10fa4c8c52a874305d25bdc24b83bd21fd1f46b42839f246e237c8bb88e10ffa238c44683092f061a5c18e87490e461c342bb94b302ba231c1bb88ad0cae1984131826104b20e5c35b9279103a2064318864308f211dc3e8821306b201144cd8778ad0b1dd42bb81d3296648f4598815d0d46231c12e825914aa59a450455c78d4a571ab34c66b0cfa550c33882e9288e4b240fe964c8cb30eac32c53e585b24f92b32c7350a15230631888c0ac9359241d58b0aac93529c58587752c922c12b2fc0b50b4e39f2b24d23711c64a3cb688afea94f0dcc56354a3816a4e229f3c35f27cd2376318820f11b9526e2af816e8937180424d548f8d62529a9f9c7352d751156184837c86e70dcc22a83b1175a11541b983af07621c8c1cc8a492e6a599459353ab8e1a5c8a5d1c3090e96058cbbb96cb29452bde07c812e95eb09248fe49778e1a0f84bc2445588aa1dc44bb4ae58ce20b3a22acae508aa0bec347872306e60e6438683b704ca0a6c0f6975911c64a3c9f88ba088ab11543b8837307662e9c4ff8a4905b21a6cb428ba095cb2b945d38ba3174e0c241b98399246e12645d04ae595ee2b9457a44558e460dcc1cc8af913fe11545d64659a7e6169442f973e88ab115432c87e72e9a238a9cfd6fb2c91495631b948ea45b18dcb2f51fbace6189a1b9c373158d349e3599254971710842364b698bf61a848fd4787874e17ec3c3437386e625de5d08ba72d9a2c9a1b9c77106e5197e03b83008aa3485423a85510cbe59a21b9cbad12ee0dcc5b487230e1a29fc5248ba1060a28c42fc971e86e70dcc9a78303071605744bb84750a861c3424a927f25724eac2a64b6992ee0dcc188838902ba150c39183ab25721d6c53ac8df242a5a6c5934a438ea64d3c381922c92ef25dc24a853706e61c3469392c317222e2c5b4976f0bf2145c5218a7506be526c464967694872da49dc938b148648741d4939e9a4f0dcc0b6838907160c0c5d684950a6e1c8c3a48a49075228c44708d2716dd28c61d4972492ef0dcc4bb8bad06e61c143918b8f0e9205b429d838b04aa19f451885690afe1d5cbad88deac8f0becb234b8d82da5cbc29d4977a6ea1c8c9819171071219cc13a816d02ca2e444bb8b8b14860eac35287e711c62264b218b8d0e6a4f02bb0c71d0e1a5df2a0fc2652e794ef6bb092368937122c9de432b86be0e7c184871d0e9a126ca0f832aaeff0e7c18485610ace15fc0ae977f0eb55e0e24c9236aef31ff41a8576f88ea11cc5b4575f8c621c8c900887d0c320d243a057078b4e599605a843110994fce2d293f2a69310c435b934908b10dce5638373073a2be2430d66510c10dce1b98af8a99b526ca6648d784ae235ab64c42908cd115659386a30fce5c1c471437386e611543bb96c9158d5d36b8385f917415c1e3a682592d5e2c9ab64cbad0e9a2c9c35193b711be5b244ff926d14920974bad56c9964e4edc46f86a30e9a0964bad4d278e1a349aa82c25d2ebd1e1e107878688ab2b1ca82874d092a1dc45d3868508aa2e94a2d857f0b5e2dbc29b87f088ab1c8c3a685fb0c625c1c5b7848b2e5653142d78a490ce22c9c12e820f08aa5dbc456550586122b1aa51d50506f90dce5638373171e2be4391870d2efa2eb21b9cac7258e5e0c5c78af90ee21c8c386974d174e5de423a87230e1a125493c88750afa10d4b6486851156440c1b9857f2946516c34a8ba4aef317ec5d2945b0afe5de2bc2c637295e42f2bc1c30915f15e063a682592d5f10c4b574d2788e6145c6939278a60f1c34983577fa2f20df2bbec59f2ef15dee1078618aef30e74184874d08ea058cbbb8553231f198c32f918f11991fc6184851708e61c8c386839d276a349c3f85777873a0c240b19686aeeb1a8c3ab57738e3a48ca952c46b25495c1e38684732e0d5dc61d687e6aedf05742b4576d874a525299bc5a5266d50761d186a504ba5072bb5c2d90d712b96b668ae4aed31a942cf830c893318dc2fc871d0e921c3447188e1251e21f424c9278aecf5d7c4444ba396525b345d15765901a2222ae8d4c50ce25742bb1c1a51cd95d8646f917729295d7e35384310f115bbe21c96eeaebb1a8c593575b974217e4593868908624592baccbad2e6a1d6ababc673053d595eb2a96570ac15d560b5843f0ad15d4e35185a70ead5d4631688c4ae9f1a3c14f573d85d20a7ca1093c8a4db0bec347926d04ca5cf230dc69d0c355d3624a927e973f18dc5cf44e18e42145c239885f10fa13849a4918cae970e8405a8e78ae9306340c9809102e55d1e0b98188ae8b1bb48e4833cae87078c3835741a8420b3ab9fc8e111095cf6a10829ea93b52741f684210da95cee3449728ae7319f421e843f2a8600bab9bc7330e0d5cd65d685a7164d5cce01f803b21d95cc624585af0ad1) (q (ReplayFast.packedGroup 6 0x1c5c26784232b064714b1f877686f30ba4132839f150e51dc54a868f06f1135e1ba84d70db21c2c5c9858524c2237c90a92f289af4ef41ba8723274a2e4c2fc868909ae28c452288e32dee22fa106c20d247d135e1ba92b3277a0dd42de97290afa4e945c985f9073e1c8c184874d11c62384472928f0ffa21f493c878509ae4ae453d811b2f060d4c1a88741262e5d6c10586292d762e52bc1c35b067607b4ba6873d0b8d5d8652a929314a15ca69de83750e464e945c99729277a0dd495986890bf20dd41cf872306121d3447087fd10fa49e426b8a7b25524f545a344d78e460d7cb19835306a21d0c98b862909ae082c5ca96bb16d54e969d28374acd32a1cbae8a18a5674acc93053bd86ea1c8cb348b93277a5ca65188a4511c65d74b7bc43116454ef61cf8375172651dc5cb868f05f625fc4be85bd24fe15ac1b78265277a0de2b34c56f06e928c69308a3127b3161452252a98e2e046c2fc88e311c24a3c43e927908e24dfc267851307ba4aa22e7c1950b9d4f5643e9728a55318443a181ed25514ef6132829f053602ac05481ff03fa486cb7b499b8af2564a330c68f05f609941bcc29f27aa0a6a1bac75506f21ad43bb837502c61982429c43916251f562bd917e8cc30dd41cf8379246e237c8bb921506120df433186610db21c2c2a9859b16591986184839f06f248dc46f917706fa096413082630cc2195c1bb95c710a60dd439188e10ffa11dc43e874d24f211fc23e847b13360d7cb1996dd06a60d443a186430c8204e4109852510de1f524cdd23711c64a3c1cb881d0efa00dc4cd4853aec20dd223bc047008a0d621bac47706f215ec0e9839f246e238443e87fd0e460c241ba815d031a046c463835f2c760d4c5c994b3024a2de21bac3750af60e7c91b88e3251e238439183090e9a571c9de88c70e2e214c5c9966914994ef6184839f246e237c8bb837d0cc2571c470887d0ffa1c8c3a6835f0e1e58ecb1993d92dba0d4c1a88743149a18a45d984d704165aec5bc48c7a8ee2a1a1bac57b03a60e7c91b88e3251e238434b979704b24ef41ba88c72f062a1abcbc87d0e460c243a68a012c76214c38b89dcaf23238c34b964e88ef0dbc23b839f06f251dc5ab57858996133c29983e6a7af4f5c2a956f782361c5c9bf84cf0846020c1f381cb00565d229eac2650d5a50841a282ce86f35e4424a839f0e460c249ea89ad13622e9cb7b8b9703a615ecbcb88e111be1ff443e921522ee5e1421a83790b3e058c466855304c6098436c847f08fa11ec3be877b103a21a41cb835f2c660d4c3a1841702421492bcbc39f2f2d5d762fc8689117d5bde1cf8723061215d4b7b88e111be1ff443e917703a65e14504975d2cd22a54bca8bb4acd3074c2ba848528fe59a42ec8560af2b1c2c391835f2c664c5c1a883530c522ef410581252d762e0abaecb310aea0e7c3aa836f14aa571c0ae94b3031a063c5c181170222549c1db812b016a049470053d58e460c243a6975d0eea4f5417d868f2f362924bca826511c6238414f829b251e07b45d086ad0bf21c2cba692790c5218b423d86d5174a2dbca4783fd29e15e6ebcd975ca7ab1dd4bae839f061227fc12c93d52f295e6e0b195c6af2b150c95c9260aedf0e7c99187e6a45348a43a1575daede1dd45c785790e460e7c4ff868f2eba238c94782fb090a2e84bca8a490d5a099414f829b015607b4ba686290c5a1b545d28467084e106ca3f83450c455e562fc86892f295d76bae87e686371c1c07f831aaf0f0f9c267576f873e1c8c18482790eea2e3c2bc8b270d461f9c46f91772f0e073cbb757998eea2d329ead3d511bd5e5e39196f6af235e5cbc88b4caf2f5d841b78477169a0dbc23b9790af2b097445f9793885e5dfabc8c77516c1214e43e8852af1f4854bc6c4350ade492a1bac70b073e48dc46f917711c61a5c3438374a74b161493088df242a45dc9d2578991be45dc90a856f274922fe3a686a504ba2282429c5f90e1622fcbc444ab82364dfc2678423031a06440e7961c86570f84344870b0e460d7c195874311a2232c9478853275a0c9425557298a3a5ca43a1578b8e1e58ca916c74d04b21a1c4504375a45a0dd2bc4d0bd29760f7428984c6a9771c2ca5d571fae3e2392bb7c579090a27fc12c949506fa29fc0ae87170236159c0c891e1099d5c8621184ceade31a8cb7897212ede238abc3c259292a0df4bc18a7eaf0b0964a4a837d152a5e0e0ae917eae435bc42cd9720aefb27b4a4a8a68aedf1b84bc0575b824a2daabacc3dd099d5d3638586890c1d5cfe132829aae7b14642e344d18b2649821bcc37922f21342b97c57b2e5d5cd613286ad05d60b32b97c4830a524dfa40ad25911ce205443c847b0b2e1d7c32d8552ae4b142c39a91e2ae47478c2664109a6ce0422a1dc58525e529de0eb943b03e929be537929314ed266e01a861113355c7e3c296fb8b1e171ab7bd2370fce1a8c59856f18d46166c3af53238d4a4c8ab65c265059d5aee39a86b10c415a1603c807706d959263399488a6471a8c51a4335866a064a8b6c0f12ce91f463548622892f04541b5815a88f3191c39a86a907fa187a23bc755294e592423b839f061211e4bc18b9288f31dd45cb4477a94e1d54b248477073e1dd432c8b8306125e0c5bc4477873e1f44991923711be45dc47088e3111a) (ReplayFast.packedGroup 6 0x164487b45cf8e460c245478a5106be0e6c3a188cb1192234c8bb87f90f0a22b42e78352a5531c8c52a8a9506be1d0c468884b11bb4e34598483f89a21dc426888190b5e1ccc9b4939f0ee60dcc268851d0e661c8ca3b839b04ba20fc5da8a0111ba2cb4a0e8bb2907f147438689770d120f84954883f2bce2cc29cfc81909a216bc39993690e1a1c8c3a687730ee20dcc28e9477073609749cf815d115a204c408884b10fa1d0c9c6973b16594e7e39185af0e664da43b8877306e6147424594772e6219c4a6283bd07824e7c0f69487176a2cb495c93251765521e38685f912ee1a249f89767166151de52a897714995076357932489a34f542688775281715cc1b953fd87c2579a9eac4d10eea0dcc28e870d27aa03b43918a9b06be1d0c4698785166e4f5e2c885c6a7ab0dcc076872317761a2438683e1255220fcaf38b36a6cb01ec9b253bd8d06475631b94bb29525b4a268c4d123a90ff639a85f50a0e142c1fe812924c301dc23444d181da134459b51d581da2f1a45fc6950c6222fa50dc6950d6d208e1cd8a1a9033208c3b88818914b10c4452445d8d5e1884b84820b07de0ad422e87e5a4ba1f9240cd1d506e6208c40c9261172d4c9634d8591016a4c942e3820b1106189c42593fca64b164405a85c7056a1f7443f52b98e4618c4bbd92b3a64a4992930c82310322e4c28e872312ed47563b9882297471d3c39987070a2247545aec14d0a09206640c856d14631dcca53495f84160d6245fd4c324c9208e0768b9d0ae2206623a870d0e461f9e1ce8ba28db308eca5845498bf2502ca5d44d78d0a5a62268d6cd17751206284841b2e3111dea43974c86f30bacb05437784ce087a1bad177242a4f5a195c519168103b61ba832b25661d3418488e108ee17e4391870b24f203b4345839f11be45dc12c837d11c60de42a488a10d460dda1bcc0ed04b21d3423b85f911c60cac1bc8b2288ef0e7c076832b06ea1c8c5c9856f2de22cb21bbc32b01da0c241cf88df22ee09644668b2281db03b41ba832b2f1227f2195c72306565dbc24083770d1609641cf80ed0656237c8bb874d11c21c2c39185f911c62d7423b44818656238c1ba884b274a2932219c6850d750dde076832b1396238c4258375271a27b2195c37509a2238c1848723073e23843fe84810e9a17e4385927906ee21f407683750656195c12c843313ba1f9c95489f488671c2c391835f2c660d443a193170c52082c28c8a07252627ea195c8e311be45dc240874d061223842fc87230e1649e4195868b08661204345839f11be45dc3a688e10bf21c8c47180ed08ef0dd41bc847689570fbcb0f44778e165df49548b1286571d3418485f90e461c2c93c80ed06ea1a2421989f5103214749ea832b13b910ce38580ed073e1c8c2bc87e708ee1a8cbbe437781da1d341bb8a0904b210ca240c0ed09ae1204391837511c221f493280ed16ae0c241cf88df22ee0df40ae8579090a2804a4a8a870e2e12aa330c6970d6d120631480ed06ea1c8c24086610ad61b642b98b56903f10841f448198ae627d236cc2f30d5a237c8bb839f0612121426b837d2efe0574335867d0daa55c40c783c3259e0b42330c48105e61ab4330837501da23943c2862906120e7c46f917706fa057436c88e50f0a0dd45ab851d117d1b662bc84852b26159c2bf866b0daa55c42e581c3031d198607684d784b22802240c3750b7a1d543bb44778e9a11c43708a31114110de14094b088671b845048b3106f31a8cb574377873e51da106c58f0b9503b613c8375073e1c8c18484d70ea203b4384870b0e1a1c3c4cf8a87133a2d5ca3f811b0af2121428984cf0846164ca4892612efe159c47188df0cae197412e815d02d6059c4469177149a0ddc905963f072e2ed440f86bb2baa1fb435b823b038e0b8a076c72306ea135c1bc976f11c6212c470887d06120e7c3fe84770db22d74330854304f21d3495c941d2b8e0e5c40c8823274a17e493c80ed0a3a1d0c2b9973a81db03b41cf830912be5d742198437090208343bc53a5a71a2cb295cca4d147a15cc34493d496bb1c8c2bc848514621b64bb788e32cd251fc08d87170fce133c526842304ba560cbbf4a318cc65e4a36cc72306ea5dbc470887d0ffa0e7c184835f2c660d443a186290416147428c86d9041e28c45ae8b5716824a4cb1d8b6094631c8c1ba976f11c221f4b1986290ffa0e7c184835f06a2082c3a185190db209742bc84852efe10fc470887d2c6618a43fe839f06121c8c1af835104160dd43a185190db2571c1a9875506de0edc05e81a9032a38cc1e48e648db30d7c5268a412c764c5cbb0466186f20dd450c938d14d10de61ba84d106f2238443e8375063a0d7c1cf83090e461ff41a8820b2c6618a43a185190db258ec33097948db32de4b5d866117665b745da437989ae0dd41bc86d90fce134426b8375073e1c8c47188e1251e2104344947714624aa62b993d494631a2417496c104ca1d444b18b610d1e0a6c14f935103da028cba6862d16ba1804b1f842f087a5ce4936844f29ce043c1e1856b03191f9e39183090e9a15e4242947f02361c5c267842307ce560cb2a977f0afe195c95492608db30de41ba839f0e461b645ab851d0ae628c43f386a3165928c64728785117f164c2e346d989ae1d441ba85bd0eaa15e4242947f0236))) (q (ReplayFast.packedGroup 6 0x4ee485d8717147a4f44471939f162542ee2b990bb153a4ee4045871d0a3a4eb48c4875aa75b0eb451253a18e3a5dcca0194baa68b44cc0d18e94a17715cc045851d23124f6a54ec08b153a4f6c07688e50f0a42ec28e8ae70ae65bea85dc08b153a03b438b8aec953b2a7438b8ab6953b2a744728785011614742b985c6953b022c38e875b2ea60e9454e48e78b264f42450d0bb1ce20aac849486184ba5bba1fed6870aa5022e04583fd0ee22f2241ec8e327a1195e92c88e724450ff61fe899f16661a243a485f90d4610c445088e32e990ff638b8b6304aa197433183fd173211d432b8a0b04b2095c5838a5727424ebc1cc815d15b6167c2a987292c45195e045883d14ae0bac347871716c60ff45cc865704aa267c14d829f03da028c1f096d527e120f612e8b072ca2057438b8b6307fa2e6423a86630b3e154c43c88e527a10ff61fe8b070de209549a243fd8cba195c38b8b630116267c37686eb04ba096452b8a0b2c7e0bac56d8729073e511c0f693ad290a22221f8c86109cd022e38b808b16c50c2e16e86ba8117022c41e85a71665022e0458ba9107a2f144cf85732efa2cca13dc5151709022eb8e8b99107a2f145998697133e1d242fc870907fa2e14393920908e6238c47092791096210494789b9136a26dc4dd86830bf20c741f0843123fe4fc42268459114218ec13d808b07e258f41858b0687fb267c41e8bc52f062efcbbf856b0e2e1bbc2d494b3247a5a041f0913b0be617b40b383fcaf0718ac92188e3251e47fabbfc83d178a2ccc4cf977d8d2e1a0c1f095e71076236cbb8c7570e522b6ab8ec71716c620f44cf85f90de22f1459986832e3a2c1c9dc8a570d321d241d697712d360574b2892171416095416c8664aee321e4472974da76e2b6ab8ec59b2e39458e34b875c913704948b148638e56226a41ecbc9133e1c5c5b18bc50d0620f452b8b330d3210c42fc877307662ea4ba6886317325cac5c2483d978a2f2438b8b63133e0f843418b332ee2211c41e95e70ae65dbabb8d38d2edf1dcc5d45767aefa5a5aba6c74b08725bf42c188771096228422d8255015e4764583825d04b2295c6938a0a895311d425456778d4a5dc2b31c41f2827092c32953a5a92607fcb314a4d8afe293295cc17507992ed615283b696af0ec48ec86730ed92cb6b8b8769149b1bc4377816d242e19f42b4499f8e2e2d5c5db899f2e9a29324cfcbb517664e945dd86e90e2e2d5c5db9413054a5dbc4cf94a72ece1474596853716f25dfc95c918d2cee18a41ad86212f065654a49833aaf073df41d38accaeff04945664b2da98a2cb45c996fd2efb4ba49c252b991a22324425882d27662de4a628b2d270a2e4a5dacbb70e2e2d5c4cf94a7274a2eec3b88bb525722b32bb7d3a517761c5c5ab8bb728261dc45da97670ce61d9435786b323b22ecc3248a4d15fe18c41d09134aecf2edc38b8b57133e529c2c88b2ca8270ec4a0953a5976e1c5c5ab899f294e1c742c99767149a4f4c471884b27495d9e5db871716ae5d36566837327722bfab78c0cf016d5476351859b0ead4e2621c96f0933f5d345db871716ae1bc44cf934f2825267e4cf8b930b3e2edc38e871716ae1bc43748a4d27a6238c46f884b242a547457f8acd165a5a6c05a815d27124c5490b947107de2804339948911ae2ecaa8ecbb70e3a267c5c9859f149a4f4c46f92150e2e2d5cb6d8b2c933f2edc38b8b57133a267cb1e941395fe0dcc56653ab86e62b7a5afc8e311c24a3c43e93aa95430e941d58aa096b31c74a09977296a72d4c5af862d16b12d465a8951caec32d845b1863716ad5d760e983ccae9b1dcc5dd57458c6218ac5db53ab8e3a4eaab9fc2fb2e9d5cee263818309995adeafc96b6a7df4fbca1b5739a8424c2c0c7572981ee5c6604b8172ae131dc42db56f789a616eaad1c4292b455bc6351932aa30316248c052338e4e48cab57c4850aea1582b34c71d0ead58ce425845eabab0c641c74109827e039408453218e9622d423d9320ab8f05749d7558182361c5c9b852a188f6165495054c3890e0f9aa54c0e30f21521e21a88a094ef08ac53b54778e065d129d6c7112759126e3a8849aa7e31c449f8461b8e4a186a8ffc71123fd4f7634593dca62710ac989541d83c6560245fc369117d502e314862d0c3e2f0a9eac2e92e7d4c5e21a856f089d11de3168477262d4a6e34593dd03de4a6a9dac13b0f214e7e425938ca64b1a249fe5261817a3a326a9c42708cd234e3989708917f092c19d44d1872228321b9c37309a2502a3f8c3bd067913463b984d08b9f01fc930454983ca089a1b9d3b506e614742e784950a6e152423993d50e461dc45c18685117e2dfc3f8876908ca0e7489247f18e621abca2d93690732290412e9325163915269ea8771273e4ed41b985cf092a14dc2a488d327aa1d346a9857f0ed21fc26a9c58d1aa5234e9da83730e1a1c8c184874d11a515269cf85cf0e1a1c8c184874d170615245bc4a838c6218b454153b58ee64f529cfd3d50a3a28c2954c775294d234e45e885d0b1a4ed241fc39d06f9206634c8b368b9f13442e787732815173e2688771103213442d7848b2eaa1ccc9b4883f0e1a1c8c3b983730a3a4aa434288bf0b9e1abca2d8465017a0e641de83c311a609749928a6906be43dc73381a52035234e50c8a3506be) (q (ReplayFast.packedGroup 6 0x19a430286ed067a520c7ad920b01520a7a548c60115215bf638186ed067d5b5630286032da92a46544862b15214f4606593d0ade730ac2518cd6addb07bc65c55ad8c02180cad656d5a9ce4902b68c4232bb14aae123820286530c1c389825903de4b149558328ad9b32d43058d32ad0f1c0430186ed0846132c1f55681a90602a4905566d995e35043058d2caac703dcab1507586420c8c83a5669860a0d42b30c42708d92d3e5a78ba895332a64544862d15214b56045972d25a92d3ea538b4ea41b109c23085408c37490c906861aacbb529c5d4562590aa1d0aaebc5870a9d2356325889711a956fe399848b295d5486034806d0a7e15043998483295d54163519668a99f1abc39896eca977067482451a9807a46a26dacdb51b8a090c10f54af809a014428854858df259b221dc43b0aa550361d695d6a7af0d3410a53b181de4ec29e6c0512b7d4ef6067968507994e9e1d583ad14454c962b99324a72316f42c4846522954d6e91f966105694d2eb9886712989226e184889aa60f052c9f548c5873a4e4240ac0b7263e4e9a3afc1971cf919762cb847b102a0dd41be88df0cba1d7a3acc759241a2312959c41b08094a0e3999368a4af022c3a88675087e548238ac7512de615a232ac4750e29114e2ce854e8897114c32a844aa47318043275195a47207223c9c5f90d1210c43c94a3184ca28c27adc24b0405395e18b8273071d38e67369023033a3dca5d5cf5b033a395a3f8c08b0fe12cb621c962494631acc92b499f812200ba4bbd35b0a9d220642a8bab0a2a2e1a38bc08b007a00ec1a044e181160c44b9694ce868f4a14941430f8c4e598c310408b89c20c3c0458717068e145c390899f0e122cbc31694af260d0c3e0458717068e145c390830f133e1ba4357897716621dbca5385730b1a4d2a429ce39036a3cd2270c30f0ee2022c38b830f14621c244cf808b0e2e0d1c28b8721061e1ba42c493bd10a61abc27088812301015e3d2877d00ae0412499c5810b122c8a497c6290c6e234cb454853977a2cb4598434781161c5c42994a7061e267c18e8709232a0dcc5558373125e24cc1a38a4ca32b022c38b8853294e0c3c4cf831d0e124654499892f0ee24f3456b519581161c5c187940d232a4f5a8fac7230c5a4accb215195a90a022c38b8853294e47d48ca82a5061e1bc4374877116ae0ec48ad85af2cba0e9c05a8b970ada39eaa42c30f0ee22cc2a06c08b0e461c5c4298855232a0c3c4cf86830c6e1a6c8ea94bb11a2223435c82d915ce0ec49aa89eca3eb465438b830f0116267ca06924b23ea2e0c3b986830c6e1a6c1d894a724ca4d5446889fb111a5daa8cad195061e52143b88a54a497492c55e5485861e1c5c045971527af1dc49d6cad706e62c128cac717061e022c4cf831d0e1246549dc93ad126624bc3b994a7279b0d1c55553ad8d061c8c1b9877310aa475457351958ee621543418a25232a28d2925c37315dd465639191d4914b00140f848138e9a204a306c3df0c7a18321a3c5910a3a18dc1a3486188f6058c2a948138b3a204a3a3c5f90e8e22bc954481382c610e4430881310ee492c9e647178e2e214e3b9830e8e2f1c5c58991950e2e214c576830f133e1ba44529369147922965a685910e9a22928cac717169a0c3c045899f232a2d1c2d78b1316821c8428c93bd0ee22d82452c25d016a1a9c2fc8689114a4aea925c6e50aa5465638b885315da0c3c4cf877116c25d843418b132da622c490a84390a862d3493f924a8f63058c21c91950f6248548bb85530dca47c2596c72107ea1a7ca42485390a62cb41874853861e5c544cf85f90e2e47d49d6874b16c25d8451e86830d360ec48ec935504aa27d416c86b91162214c8b253ad8e2e2d1a977c0d9235d47d63b8830e89331c848fa430f8e2e12641878b66a5531a649d648b98d5252223a3c74d2a090d1e34196d3116622e4412887d0f0a183430787470b9a0f7c11a81c5038e55aa187c99f255212645e3808b2d9a2cda008c011068e0c3a954c08b0e12267c9eb92a923fe4a3c468851d0ae6499436e92eeac470cec9fec1e104ed2ab61b98aaca7af022c24c871716ce588ca53857301161c5c24c8b672c462154a538b370e2e12645b3899f0d124ff4420888327ad48f62bb923cac47022c4cf863709321dd45e353aba7562c2aa05c62d0c6e2f1c5e186a928152c962c88b24949b1dc456b4499949a022c24c85a726092936b118a4d093142ee85d8b02ac4712642cf84990b4e2c8aa56caf3294b03b456154858c5a52b2575caeb01da2ac29d6c6370d6d0a1e14480c9050d4d362f685f120954c1657380ed155542ee0768ad296bf489c9a64a9d95ae03b4582446badfa11aca8e48558a3a529a24cc85521764c1424c4855a75a2a7424cc709133e022c85d948516be4eb424c871d2ee61d6c1d693b914a9126658297730c6e12645ac88e311c21b94947885529492a76471948501162a7485d94a7133e4a3cb68962296bf022c54e90bb294e52144cf8b5f0ae24eb4b11cb05135e26ccb1e8b96aab709d4b59818e96bf2d7cbb95485811603b454e90bb294e267ca4286370eea2b5aa42c08b21760e9438e899f23fe556c44453d18282072491c8362a75b022c54e92a921754e7e0768ab6a1771c5c4cf808b21762d8454e9798a1775e44bb94a9d953a) (ReplayFast.packedGroup 6 0x314a1ddd4db077530a61e28c909773100c69643bb998a30c462981331772011c01983bb00f602fc3c58c6d01a6036c6144c6d8c0231b21ddcc3118a619bc33b83c7198230441dd8d21059a06ac98f8c74998306d41dd8d2098db0ce4a9b4c319a5e33141e38cd7045a011c0198601233e34dc5848c6d0f16032c6184c6d827630c61e48c90977308b41188cd7159e34da1ddcbb9077630a6608819d19212ee61dd8c91032a4bec63a4b9b808e08c43c54b0988165ed420884051a592b5638186ed067e506a567c6012a952a46205824f2a6d294e117834d0421293eba68cfc93bf030c0658c06927300ecbbe49278c0219245e28bbf14165d14b7649158c5a18ac5e24717922a06540cb8bf686bb0d7456f89df0e2e0e6433b8669073a0e9c5178939124e0ba414d492786ba1c5c4ef8adf073a2994493835f1611277e1ae83990cee1c0c8b849398cde19dc300919d28360b3238bcad50c021814113835d15be24e41a4834b189201344ef871714a5277e56f83a706b924e65cd867706ba0e648ec86010c0a2b541138acf15be32f4be3893913be5e8a49ccad50c0219dc1ae839923b22b7c3028227159e32f4be38a4f14a624e4be48a909273180456a8605044e2b3c65e89392e392e6e56787030dda0cf256ac35d07322b3c33786770e0618043768ad5059a467419e4b0184fe52c256ac35d07322b3c1748ad4924f27ac5808acf0c0a081c4938a6495ab19bc33b87030dda51dc19e97a305992a4667e8349199d2a2630087750c910d761ae8ade935718043028241044526a64d58c8892470434024841126cd245662281a917f9244e01d86050c06025c078802e92070224a58462f8c021814122822286bb240c56a89131a022b3c38186ed0c5e31441ae93b1067d0d761ae8a9a8c5f0d745678ced0e06180430286ed008a0d3409b8cc10446089c162919b233a08a41228c0d19aa0cf468f80c512462a24548862f26110d765678ced122a1804302835d135233041118227058a466c8ce807d181a33546549561263a31440d48c7129d62f8c13f8087296126a65678ced063a18141a68c51135204a403e8147040a30c24d4c31d159e33b430086050c0603bc6189503040a347c04086150806342248ac04d009e57b2489c915120619bc33b86690c02244ca7f8a5b05d226a414d49138cee1c0c268934f1226485a268cb0b09a22a6a48acad512062b3c38186ed067a245438bc6050dda2b3c381833d18da080c0408f5b2f462e6c30086ed159e1c0c19e919d067e1c5c33786770c065dfca418a2f24160b3c16680972762100c6148bb9032a0f0cbe14bb99892318c30a8c5497371bb45678703067a31b4bd18601233a0cfc38b866f0cee0dbc5cd80f12416025c16783b725712e6e56787030dda0cfc9d88acf0dda1c0c19e860518da080c0408f5b159e18043768703067a467419f871702362d9c1b98bb9159e30a40b183731736180c1f396d52f62060cbe1819507c2314a636cacf0cee19a44ef8bc1053d30a66358c43069a31b25e0c7030e2e1bb4b4049df85d2296a48ac601233a19bc33b860500d6012c48a820305d20b3a4d5d4f9190926a68ce9740924f07bc65249039782180430282a5044e26a41078cc307822c2c6608cbb0cee1c0c90b892713562f6c1408902935733045678cbd0e06181437689ab02f60cfc10389df04fa3282493c7030cee485c5678cbd0cd209e4aa1829f13561c0c33b9217159e1bb4493817b26e126ae0bd8c2893532f0430089ab13525dfc58155ed98a20d346604bc195aa0dbc3008605054a089c10783b719852b563008bc2959f536c1de8acf178257b41cd8ad5198557b6af6866f078e19dca6d83bd059a18045298a4f2f9318b452c4bc1abda1c0c33b83bd22e218045808b030c5a2c2256ac60117822b3c1078bc2959f57b43008acf15aa18b456e57c787365f1a5e0d5ed0cde0f1c33b94db077a0b343008a53149e18b45e057c79606083c51755ed8e0619dc1de91710cde0f1ca6d82cd2bda333c68f8ce91a560aa45178a2706e20d3c64097c5a636318a9d5d3ab16cd2f065e08add041e2962bddd7bb1a715f0ebdb8c92af83353c20b8d42af7f10442078d56af7b180ca7d57bb9a9e185466457b98c0615e41f557b7990a185464f57b5882a105c69857b3995a4ce466254db8c021814a6d57b18c02180c20157af9a5a182c65757ad85020a1465157ab97ce2fb42518bd0927324e44d5820f12295406a808c24af53182c65957a7aa26327ab79d6f319c15dfe33b87032efd208e4118a64abdb18043028251044619bc33b86490c9e57b403f842b06da0f1c3ba83bd059a1c049ac8b4f0c022eec5e18adf1792296c8fa8b66aecb4f74bb29494af4b10ac127c24f24715e8e30292aaac27321c13e8c8ca3f319dc33491f8abdb18041289612924f19bc33a87030cd2299449395ed13bd57ae30183ea9227244c48a95eaaf43318c0ca8c80920b2f5c643827f1905240e48289032bd55e7e14f8202af3b0aac642579b98862fe40ce8c64af3310ac91c57978482228abcac07b00f248e2bc9cce3196a09fc5f75791846a08e4651578987ba1332229c43908a51016300860309ea1012b68c4bf2da15e0e28984ccaeff57ac90b5513aa26320abbec18102ea0282bb5c56f17395d3665c831f1a3d5c7638187170cee))))) (q (q (q (ReplayFast.packedGroup 6 0x31d450a80e9198224e4a5a97bd18322fd4610866f0e0619a437683cb0792303419f86d518120c84a8d4d2f98aa03a263acc7501d134b633b87030cd21bb40f6832306820a744ee4cd78c0654ba662cc8f1906040c64281d701c2023c0668c25188a0d3ca318c8d0f4231b2580c3eb092a1e42549c25123952a363008a932a712a2e05c80bb010a0a943b8835d0b6e33145f88cb71602339250ac0e918ea03a466b95d90842180cabc8d4f010202bc0748cc10cde19a41e495cb0cde19dc300860507960f0cb7e82d1040a5584a9c891515162a3450a869b1a431a0c92a4cd781d202bc66b8cc10e02180c3768cf1099605e40c283e701020f2c3028601044631dc6648cdd1a1a2fac0468d05845a0a0415594b099e3180c21183e699af5ef40744cc58b1e4ac2661d1e31a7133060c18938995b180c24a83ea992304cca5443bf835e0efc5f246d18c021b4263ac60329f63252368c6d123dd3156301949898a7354426e8c5c986b1c0430186ed07d60f9c21184ca9273180c1f583e700da5a1c0888938986318048f14b21a5022c82608cd3f1822136426d8c54982334ec26f8c5a880b05249f541f1809a03dc0f843bb883a1012074cc53192203a46188c7481d334bc6298c91077603a461a88eb182206942ed8d349863330c0ae8c531862063a629c1d3077530c60748c35030632440be8c750776066c2e98d34877703a461a93b118620eec4e887010dda314c6568cc11a66131c93f49d18dea1c0402680510a190eee4e8804f198a01ac03683bb29fa34b430089a70c2a48e469b49d1986203a461a8cd7022214ac4e88c91127257bc69749d198620eec27889d099af30c41dd84f118a63304656927f1a6530c60748c352b2a314c6568cd7248205d46184cd78b660eea4e8c9d118a532b60748cad186933060748c3500765b54656c183186327446484be780964eea5e6c6d328ad2ee6213944a9613054c213853e93a303a461a8195033a31d44758c10933f03bc90549138d9a19221ddc6750776267c5f38d351a66244c63a85450e0215840748c350c0a49fc08d89d1040e32b4682828513f927460748c35023653fc4cfcd35077634cc4898c750a8a19d4380856101d230d40c08c910b822e3a489c0e9186a23ac6088d3502ea069464848eb8096244a306c6010c064aca1ddc0e9186a0eec0c18c90877734d41dd819b18e90eee074817d186903a60748d2e83e318143018039133d040e12082bd114503a61dd860d01d231d407283bb19e207c409e80330c0623ac08287a70fda2744648810319ae032c0cd8195032e34d46298c11284e4bac06980b91a5a0a94011804905ca04a48f9923b0d6a53a4bdf41038776040c56a80e918ea0394678813d11d604143d4880b0f4e1f240f8860106ce2b3c4d58d372f661b4c4eac6372a2d27461e58cd713a232b40748c7501ca0eec678813d11d604143d4880b0f4e1f240f88bb913aa09f468249d58c0227544eb9401161233143178d36977327445e64b09877633c409e95c293a303a463a80e5077633c409e88eb020a1ea4405810315aa0d1466b8cc5236a0d241e18d2091df022406480a691d70eec5dc8cf081d30eec6788bb901d232441dd81030e021c0c30286030dda30c45f38b09195a0d0468294ff050a23bc475817929ce34cc26789d30ae22742584cc310776040c33b86690c0a2b54584829f040d30c60748177192103a607480c3186103a61dd8cf103e203a45dcc3211a0907c63008229047a08e469b8cd70da210a432640e9877633c409e80e9233634840e481f1103a1fac5dc83c1195a335c682827d072d2f3633b866905352ee61dd81030c0a2b5466b8b09040e0d1413c92bf198a0b8c15282ab263e3042584c3bb0c1b040cb7e41f1877633c409e88070f4a0d9c082810d0a3a038c698956718a503a61dd8cf1179a17dc3de81f1195a183418e80e88c1b0eec678810315aa335c11c813d0066180430286032a06081469b808128922ee2074c3bb19e2040c2fb8bcd03e232b456a8cd704721ef440387bb0f2e04f40198105021a0d9c1b1800301c603a407387230e1a1e3c62988bd0a3e2c24465873e83e31ef440387bb0f8a1e5c09e8033046a0c8cb04810506ce0d8c001800d01d2039c391870d0f1e07c40fa87950d16222430643bb9a5e33041dd8c91077a34848cdc1a3186130a604380a6877730a466b8cc11a5e0eec93b81771a0a2f9c14080c9014e021c618d60d182130a666083bb0f2e18146148be7007202449ff8cad1a0a0c940bb8c910276041407080e3241601346294c29877649dc6148c311822021c05382792f46467c6564c319852466c1dd8c31195a0f14648813b2866467e1428d049853031c614519b863a53bc8cd4ced857e4c7a660d19f19220eec93b8c7519da2f9c66083c519ad33060648cc12a7d467e63a813b263933b663a8ced233e335c95c931d9a0a03941dd8797020a0c7419294ef19594ae60aa8d2f01b200e41dd87c5027e04cc6988c53084e46dc93a8cc5049232b4682827d2a99467e697803901ca0eec3cb824d233e041409f81331a62314c2139274a33f18149ff919b995a0c946824ced992231d4661d421032e3042660c60504f209fca0b8cac98db0c940824c31809609341dd92770c0a00f4a77820327fe0c7413c8be7286654fc0998c752ac6) (ReplayFast.packedGroup 6 0x75e06380c303ae54d45e781f117a6583449c421596f62fa426f84dd17e222a45f641f1818e075c4ef95350da22fcc0618bcf02062f6c5bd8be90c2a0854025956303e108560048601007a264c3058bd883e3031c0eb8bd503ae031c4ef80c3179e54d40f8819917c907c615f92ea83af277c05f81f12abe012c04781031a1a33240eb821518ee2c040cc8d22842b18149ff8cb129d630e4aa682790159075e0f8860513be4ffc658955f020633240eb804b0072023c90580e100b6017405f87c30f921e9c15d8c5728c608541a68d23077233d215dcd0d0072267c6368c38842b017405f834f28c507c630289df01861804a1082150576303c2d081f103322fe22d0cc0f033e2fda10ac0c3284208545bd8c130012277c3688c210c0a4ffc600860b180618541e38c1918421804604873d17610856061942116f6304c00489df0da2308430293ff1802182c01c80bf0c02109c10a8bf71356300c30a899724e230241a68aca842b109c00480c328422dec60983cf13be1b44610860527fe3004305803900be02fc300804d029a49c40418c090482300c30a8b2b042a20bc1f1849529e211a4abe876f106e30741ae85a107ed08560eb805f00ba1f4c3e5884f042a4ce41af864496f7180430195e496030afc05b46d188521b424efcb7b2842277a542c229047608dc43749138c02244a074c0cb039100260748cf1001124be0d08c62924f104491d4527821a1e5cacb400981d23154004400f8c0a54949ff92948013003c293823101d25ef466494db001121be33b86690c0a5e7c651452781d25ef46a743eb81a233b2007c0e92f7a350c00480e92f7a249c00780cb078e3372007c927001203a449797bd2f82149c53c81430c062a14019878b00ca1e5c41c83eb092a21bc5808c77001e05fc5f5400f9a7258bca30810d001e315c18e83f728ce5eea618c50d0b652a16074892f2f7a180ca978c3894f3536c629486f89a6249c0a180e92f7a34e402484dd18ae052c9f58c77160231d461c4527986203a2004c0e92f7a353c07497bd19ea24bc074886f098a12542938009124e5ef4be086032f7215ec1f384191a8615ac38186ed0e7a2ea42e18c3917d634e40bf8c771a1a0cfc0728321150a29e4a12868909aa45d2580c0e50f2121beaf580e88a4f19dc33486010c0a08a4293823d046e08c46528cbd2a8a080a293c2290c02181467e822f0446333a004c527124e031c62180e9125e5ef4be0800910de1254262957b188121be49380c7006203a4ad395bd1a81002607497bd0012149c49380c70062310cbe08c312b7a33ca004c52701d224bc301800910de54bc61d486f8e7a21bc07440098a4e249c62180e9125e5ef4be08c3100121cf4437d5eb0af62ea2004c0091a75149e4938c4301d25ef4be08601186e353c66b8c390a4e33dc11e80091a764684ad38501092a518462d4009847a249c063803101d2181402494490f161e643cb95eb092a58bc086960900120c746599439014d149e49380e9125e5ef46a78cd7187230dc2de80c70062310cbe08cf50e7a08f45808559198634e4024806510de32b429384d30b65330e49380e90c024684ad38501092a518462b4b01924e03a4bde80c70c0231dc66180e50c0601245804cd781d2335c4974d2d847608cc11c8cb92a5633f2663c25122bd31d626984dd2b2a315a4cfc04d133d24be0748603293224ba634c22b197530d60e495fd05c524be07497bd125d2dee06580c717b92d260a1813518b524e60ca8bd4925f249c07495072f8234bc696892f2abe331c49c8c19180231d461a4939924e24e4527c1431a8524e6663892701d234bc696892f2abe24e4be08b49149e08dc11d83c71945293e0748d2f1a5a293c02189272a0e4a1a527c035149e2dec0bd8c68998f249c497893918422d24640819d2f8930d60a180351869314e0248047198d299e6298d3c925f03a430183eb0096249c0e180e9007e1c0437684cb022223ac497920a927303a46978d2d1272299a697c081238934b638086050c0634b41024a67924e557c62197c12a0e03a45338c211812300411e8035250e31d60248c311825299e4938a671887050c545c14119ed299e0218a67124e557cbe0950716922a2c0bd8b7b1962353c61ac237250d2dee01a803117b12d260cb8926914708a44519294951706749d88c4294cf30d40744a4f806600d4613493981d2471449c9686942b2d2c3168b48927303a430183eb11d6249c0e1804b0c061814074803f022200bc497c08f031d249e074860118ea34bc49c8a150792478c5bd8c35030234c4334866f0c02181454582070796074c1e18a67149e471421086d50eee249cb45892f2d8d249e4938bb69a631c0430194ff1a5b4dfc1f54a8b8e021c0c30286ed26fe0cf4aec80810405299e61a818116f61c0433b86690c0a0f2c14f8a670406081c040937f2bb1299e1e581d30dea2dec3768c350302053c01f804b2daa033c33787010e060cf46968421010608a4698876d0a0e1ddcaca8a8b1822299a698d70908d934b633786690daa33064ea8d4e96f7033cb688b7781722dd6047809703212a365bb8b7b0c6218b45ba4a1598ea03a4bde8d2f0cde19a430281850306471404083cb07925bf436a82052ac227546748bf319fa347c65c82811a5a31024eac6012a72275454649399a5e)) (q (ReplayFast.packedGroup 6 0x41a477485a1864a43722a8c937137a25949dc892506be01cc038836d007600e401f80750aa243b40c981d30a8115464b2838b02da26040ae89bd0e1a4ee449b892506be175418287230ad616842a888cb0ba658922eac071002a04a22d0c07100ea4d3c37c87050a16178c2a04545926e25944de83731285137e2fc87890fae4b121e2c3e122e50efe17496c08773167c2d3894480ab3e440238f55077e01541e291c91e8a0ee46c88f8b08361b2c36295f51ec63e6c7c3827f0c1623da1e2c0431c1a3e2c7c880d323ad0efe7c583bf00aa1a3c0218e0d1f22034c23443b98772010ca938e0c877f106c7c843b99eee011c7aa80431c1a0af47b183b90086383413c8281282a36421dcc0431c1a011c7aa82bd1ec60a940008059296250846c84365883257d202ac0431c1a01540698f908137026c05e4055808638340238f551f1631841b283b880a7014c00380050006000402a832500ae50b21dcc0b7004e009404c809b0c3a5bac2014365808638340238f5518c2317c16380b885770aac171405ba276115c89b400d83ae00241ee87010e061814376800d00b631140c2818102ee317461184cf0202314425281f117ee031415d8c4b18c64ffc62391a30c1654f215dc05b018a315c3688c4a814b1cf41b2405f99c6031460d405d9702337202dc00d03ae016c0c08c9503ae003402d818100ba05ec1df860527fe00241ee81810da25e9c300810316f65f0c5d9405d801a016c0bd81d703021c0433a81870ace32640048601190e03145fe8c9503e22dec088810f1926017424f8c9700be54ac1a2950313525edc569405f8cd2326433b829b1906584c2f6947480bb19dc334805d0536320cb0989f480bb1804a9583452a0626a4be18ab280b700340eb800907ba1c04376805b02ee05fc6128c99099e129402e8c87018a50845fe405d83ae3234612800d00120f7438186050dda4ffc641834300b9016e00681d70e021c0c08081f1077e1c04381810100b6003433a81850ace017c1dc85ef014a06a463d40a580120f743768701099e49fa02fc7010cea06142b3800907ba1bb426781f10c0a2fd460d805f27fe301c5c085ef24fd017e00481f1030a306c2528c0d0e061bb48d184df1801016e006800907ba1c0438186050dda133402f93ff00b60aec1e291a3014a30645fa8c0d1802128c26fc32514d90296381800d00be016c15d83c50e020614376860527fe468c00483dd099a0ee436880a51aae30ec6598d111aa2182c192950a877306a463b40a58c0a00349ff870100120f7437684cd0772183436880a5187a309c5be8c41093e2cf2052c00907ba128c0528d411a1232bcbd7953c878b075c1dfc71718c90aee30293ff0e0200241ee86ed099a075c3818177192e30946418c8d0686128c02ec32514d6325436897a680b7181400693ff03ae016c02e80bf0e021c0c0f8810102ee4c7c15f8cc480bf1c0400483dd0dda13340eb805f192e309464a8b7b0772324c052c4dd0149017e00687010e0605dc08081f100be0aec60c84dd077d0aee26980c519ba338430684dd19b1017e15d83bf018a33741dc805e877f301c60983bf17010aee380800907ba1bb426686f507de143402f80c517ea029460c41f1807218143018be6814b00242518b4080bf1c0400483dd0dda1334b798b40801b075c00483dd0e0219dc33486ed03e2032415d84df077218340068cd9190e312c67084dd2e76017c0c196f3053e02944f7405f8012111c671400d89be0aec1dc860d03e203040eb80bf00120f7430086d10a8a00344d583c5188a2ff464b8c9f190a5f0c649834f09ba323c5b982bf2a264c7ca958188801b15140f880c103ae003408183c517f900362a284df0da20aec1dc860d03ae016c02f805d001216841e28c97190a5f0c64983cf09ba0fdc3d78837001a55a22d0c54503ae0f14622454589be1b4415d83b90c1a075c4d58545079632243008c97193e5f0c39e8ad08a8b26ac1e589a887731bd438083b90a19137e26f81f0857707c415d84df83ae325406483cb19b90aeeaac8427057607c406481d7017e321c369846c857707c40eb80090576137c2f785e1088e326226fc1d70be2325215dc1d70dea1c0415d850d0a162dec2ef8c94857707c40eb80090576137c2d08545188a17a42238c5c8b43002464b85e9088e35422a2c5bd019203040eb805b00be002430085f317fa321c64986d102060f3c26e97c307ee2dcc41983e110ce149226fc1f10182075c64a8c57182e15142ea84df1a95151600484471a89137e05f81ad25f631da1dfc60d0773106ca8642bb8c02180c20441f183e22fa45bd8bea842b107420141f197a607c405f81ad036e2f5497d8bce83e32fac5f881d717ae08545e781f100be17745e98bd101c60fbc00483dd0dea1c0437695ef2ab210a4bd58bed099a14345f984dd167e509210ac1f117a200241e78bd303ae2f5c02f80c517d62f743688bf3042a2fbc15d860b17b20f1456a42bb801212941f188310f5650da10ac1d717ae03145ee8179057507c65e981f1017e08545f541f197d6075c5eb81f1179e03145ee817505770efc5ea41f183ae2f5c1f780bf0dea1c0438186ed11d62f540f88bf10a221c540c1800907ba1c043768bef2ab215145f684c7093e2ce20f8c04b00761bd438085dd0306119cb6a84271861) (q (ReplayFast.packedGroup 6 0x23ce0a58129025a140c07d48ef850223ba475c0132b4500fe208803e9153182c2518a6a912f0f3c20683e2911712fc0a9971a90cf01ec03c86508c2f185c44b84588fbf3bf46f581b71d411d1e2138bcc8e7f00cc0188d748bab1a0c390851923a9154634c888d10964d22221c4310d32116219ec2ad0556426a158ce5f1ca20aa473d4075916a1604913887f2e7901ce17493c9059647a48fe4071860a0d7c2ba406f81160cf201fc03527e900f60458315068500ee13782cc80730ef49af40178026013494540158cce19cc15040138026022c01d803d2306005448680730886270401c803d053223fc00b82d90ee226ba00bc03f0076004c045972d0e0a24fc01e89b70baa2584267807300720a6447f857912fa10d42bd898d00e201d4266853f0d1a1be400a890d12620e6c12e874d0886270403780170fbe2694357948909da119c2c390cc80e70ac400a8443138201bc039877106010ac615882fb135d0ac600a890d0aa2267435a807300ea194c00a890d0d36110c4e08013002e01cc39f893f043e24c412e839b2d860ac44d240139292222c479806f0e8e00540398867060201d42348013016e247401c88f7115209fc4758d6c91ef1a3412b806f0e8e0054039886706021a9c218807508d2337c66d916511621aec4d748f390ce23fa475c015007600e400b803d1afe36bc6de8323055636d2454c74700de01d42348013002a02dc01e88a890cf01bc03a874708d2004c00a80b7007a219c454c0b51c89219e48e803b007200f443382991de60f1c18f8ee690cf2474192832321b600e401e83c7053120960d181b51e511f6604392888e8f1dc422189c08d8b1a0c3a345758e264f1202dc05b1d01154616b85748887110c4d7888b007600f42a883c7067624744db899d0e1e58e44984551888626bc44585510aeb0b642ba4551911626dc38e855110ce22ba2a8c4430aa226ba2bad6c111fd154626b894889bf0c941918dc08887110c475891d1152137c0f7899c89bf110c4758071007a01cc1b6855120c1110e22188a9007600f413e8281136e137c48e808b23061b1226fc31d0ae9110e01d803d088624740459183126224fc07689b68887222c4548257075a110c0e9898d09be239a221c88b1152110c1c8893f075a095c352803b007206240b6897d0b3e1d7426fc8e30fc64e6c4a44443933a23ac48e888b1152095c35287490d1607bc96284df0fb220948b98039007a110c6d448eb911622a412b86a50e7e24c48fb893e915300e401e88bb11fd222e00a890c90cf236cb3b47d78116460a39fc08b25391ae618287d68b4315dc0c9449d8d2e1ae200cc0451921005600c8961136e1c3400a871d0e9201c401d8039007e01cc49885d5277224741b685510e7e16846e18d7917be127425194cc8e7f006403880750a825ccc923857c8b4300644b089b70baa4ee42a8807300e20db401d803f00ea1684876853d0e7e43bc2b896e112f91cfe01d803f21da111c2f690f48b4300644b089b70baa4ee42a8807300e20db448e873f0bc6219c01d888b09461682445c5e71dcd219e01d803f1dca0c9486c473f936e00644b08071007600f401f807300ea17549dc836d0aa23b0c83284a3094a41a483595b320cd006600a89b700321b122bac071007200f4039836d0aa2369a00cc0190de24d3a24cc2d123da0b2a00cc9b70e7e247438789b70e7e12642ba897d10ce25bc00a8597003215445ac8775135d1cfe00a93b90d8b24fc0768930803318a424c8867136e006403a899d0e7e18b435689a508021b1430f4867807600fc241852909991cfe4ce8637135d15d601d803f090a15d42674517808a4bfa24cc99d136e126431b806f00ea119c28b873f253226ba28bc9b7131a219c00a808b0a2e15ac01d803f12fa2524242858f2f06213a39fc071007a01cc48e88ff03de0db42a89066893326344338015136e1c744ce873f093220dc4a4473f802a1d5494c877689331c2c470887d0932222c479896709061cfa445c4850e7e23fa433c98d086a26dc00a85850ade2524351950511c6237c472884b242a1e1422d854f032e0832427d6fb22f6541239fc8e311c24a3c43e870b007600fc9ee873f0a261334045891c906f163ca82451780e200ec01f80750992522c26740158a2e00544e047d78bf249ea3e1c28120b91b162bd86c4802b00543e185bd0d8a00ec01f84c900e201bc039807526d21dc44db853f135e16bc236897d133a194c2b7863722a11f0e3b9898c877f06640cb8e76802b15e44be84350af626342c383b3077e15ac01d8039002a004c0c4815d02e6153c98192270de21c1443f9290877f15ec2bc856b02f20efc1c5893f11fe25f44c6816304b2161c21a854f10f649643e18391123a022cb968931060620fa3e1c88b12611ebe0d881a91e711e2671e81ad1be91dbe7f68325202d1b2e38284ce8d8b00ec01f861d8dd21bdc267460d8e0a13322eecfa327ee3cba2a2c41528c1145e28b85dd0a8917a60a08ee88bbb145c4b085dd127624b43b9898b0ee201c403780750b7a150423683b3073a00ec01f911d224a128c77d45dd8a2e25842eac93106e624fa28bc517071605b43b9857d071601bc01d803903264becaee4551926224741af89b68a2f26f44b28071007600f40398075126e4ee41b6892506be15444b9853d0a2e) (ReplayFast.packedGroup 6 0x3fc41918eb6926f103449b4b919e4606747124b2196420d1c5c842c385864b3c33f4e51886a15bc2a74dd984e650626ebd07121ae0c8c7784dc38626080a32ac65510e9370605e80bb004a01e410f4db584724a1a625c43d1895369e38384c71b170f740044d799b1606746b44d3f8e1a589269bc85525e134d68c392e69a673bdc191907694370d7c3918742934b10d41f093f11122210c22448b787c24bb49f8474589da14da32dced307863ac22c5c07f26e50c9e45b865b0b1612d437b87050af615e45ce8bad116a21d442f887d064e2a6c5e4833f282214641ad83ef1a661d12193c58b0cb622dc2bd8bad0af22e7445a8d35161621ec92c8483096a15ac19347e78d0a286a193cadf175a2e742c084710b6a26943f3839d02c604949c183271d4934d645b858b090612d4382857b0af234d44e28b9d15be2f3c2c085b5134a45c40928ea51eee34bc1de8a9b06423dba69ac58b0af62eb2699d40b1775251e2c392f2916f120c2c58b888cb7162c2418b890e5e2b7c2c5c5790af611c42c58ba90cb621e4a1d8b988cb7120c4728b8524122cca2c5c5790af611c42418d330b1615ac32d88e111be239442f92150f0a34d428c96fb116d162e2c58597171d22de69a85190b922c8c4a388b69a6b4b8c5c7465ba4122c9c904856b16461c742c587570cb61d6c28c8b5f0a9621fc43a85c910be067c2714d338e3a2dac5b7943b10f22394a8e8b1c9a635c842654d2fab02208e1de91d886ef208c1cf83a91421015e1328376800b001c00280030002015ca164d278062032491d484f8b1e213a688c5fb07ea45f2621c16d1885342602781df092533de2c288850eb61d7443c93e899e700cc09d80cb0efd33c60a984bf2b4933b620d95ee910b23942c2875d11ca1614351888499c3488c442c8851555337e11f96e299b702540564cd98af61bdc9bf4cd785b259fa664c74b290d331682085c52289330e01880371bb2370c39e8dd69967108423445cf8b9e17d2226c4310d0a1132657c5a5024a48646484cad81ae0c02649c0f32ce932462d29192990b527c8b94c7593264bea636c57907191d26aa683250f921e9c3a44c5f845a0d34190946e98b71cac1fa869f0b2a10e423d91c708b1004e009977e98ab004cb6a4c5180264832625c01324ad311e00993cc9887004cb334c3780264f02611c01323f5306600994d29813004ca4d4c078026595a27ec01309f9300e00996589803004cb6b4bf7802659ca5fac0132cf9124e009849292b3004c4ac4be9802658f25f3c0132c991186009846097bf004c93a4bd5802657ca5e9c01324e10e36009838c912b004c44a4555802615525e8c01329012f3e0099352979b004c9084b8180264efa5bec01325a52dce00992f682df004c0b74b3f80264b4259ec01325ad028600980a09673004c9464b2b80264572580c01323152bae009926e9597004c90d4ab38026482a46cc01311b129ae00991b69463004c8dd402f802600ba041c013010527be6de90cb088e43124efc97f12e2253443189a6938303140648d6c937b0a049264441850209f46d7409f813e11024dbc7012eb200224d7c0132efe25924d4c74f2e6d269638086f70dfa1bbca6e499f8d461c9c2c4875722f646024cec013084e496a44dc39d1135264e06893bc80af00cc02b46558e9619524c8c3a727850aee06282ba931b0c4496a465d8e4e19724c5c70529091ec61d087b08d071a0c95443478b7a0d1a4c4d4a715d500fe024803e80eb15bc03a432987220ca2431c69f10c5260e2cc923493031a24a50497d811646923a4c1330e9125ce072955288fb0c440374053850a014a21dc47d087525be1d98a308fa30ecc3e8496781164dc24b2c08b26b9258604594828687022c1a1433f81160cfa38cc08b0e3101560228054929f16bcadf445d8e621172332c74b0cc925260459682928f1c9c99b44638e1e118a4a2c72d24a5250e045965a927f022c8d1493b8e264a6a49cc3ad2cbd24c63a596ee92531c74b1a490daa3e0022473c6852bcd1f461328d268e93038c0824445802605b42aa96668773065c7054219aee64ab485e40b1816227120ecc1a3036a3cca058c7d1129a163c3518749077201440278021009601b421883e7126202c495d8e8d1d0a393c60a8e81108e212c2dc8445079e10348b288e309a607649db88e724860fdca328218816324c40338051009e010400d804d016224347a88f891f0a00dc223840d1b1a02b413c89291e6607140d18f7b126e0f047af4937845a44c415d4929809a0f0c92289291ef5243649885730b1e1a8c0ce81b52446238c472884b0f0a52f42e6851309ba258c48689709263012c0268f8f1d1624c4a5d492987560e944944931809a3e3c0da83c3224d24b64a0893501da26ea483c57312c51f461dc8947120e16e4b2e8955130a169c010806d07ce24342898ba90e164e844c487d1124b1c74a5b97528fa3014402786290c5a1f444c3490d8916014402693410dd21432483c5a7121a241c825490d8b4e24921dcc5b707722432484c1a3033e3832483c04f00960f2c1e1912905960eb448443b98772013c025892520960f2c1e182cb22520eac1d68906924b012c026891d9d1a06747c8490d8b6e26444c1894f0b0615bc8a7464b916a4ba432548ff81ee52fc98f434181160d0247bc4f12701)))) (q (q (ReplayFast.packedGroup 6 0xc7424a86b526ee0cec3828359008a252c6b08bb50312495c0ca8ea89ac3043400c87a90c8256d25dac9612b02046c9e38deb0af205fc11d8173010a025c0d0819d1bde37a46b0876905022ed4a584deb8d6a4ddc38281c31db2070c08d8193033a50846f64d83833e37aa4a5c6f90282070c18e85bd0af636b46e486310c824a1c4d1861f23d218921acd3770e0a070c16b811b01161ad41ac81890faa495c4a58f1d033606647c88f7b0ed21dda4a5c6b5038620064b093770df2046c3ea833b0eee0f347ab87690ece524c310923486b34ddc18181410196070c005823b05ae0c7424a815d1b0600cc0868f790f4e1ea43cb880b0f760d9c0e487230c822e6c91d8043079a0e641ac88010f6a07042c8894a9b074ddc382811b12c21ad46c18eef08ca3a8a77cd2770002029a777d3770e0a2584ac091f328fe05cc01392229db3046c04581931186133a6c1c11b0af65cbc9bf8535025617b475142bb858a06a471f400b8016046c18e84950d6a258415d90211dde032c09d810d0f2e1eec0e48d831ee206540ce8fc71cd6583487c4d838b7a04a42c590f8857725849bb800b2b02046c18e84950472438c7928d830b7a0aec76c8f79069a400c0ca8fb89db348347604d83826e08e49088f79286e0d343cb90030f7603a215dc23902360c7424a86b524b615e40bf82bb1ef250dc1a687a72006425c6dc879b01960a04053808502e50aee09b804504721ad476c8ec11df2360c1a680cb050200c48da956b1012102c3f68f09057611bc0698df0a4b708e4382811b01160c7424a8193099e230c7848f79069a42aa908c2391db23b041a693d09e4b438c00586b524223c9292bd4531186495621384cc9e4b046c3ea818926ee258416b83cd1eae1ddcb6187692a4e48d47078f25032e3cea91ac70523e604bc9ac91e31315484600582d70d6a484491a5253813a0b3a91ac11b032615e42bd93770e0a2584ac083cd0eee1da40b98027012e488c79d8f9b034a383a911d56702524d6490dc07f07cd484618e800b0d6a484409e8495021a1e5c3dd93770e0a046c045817f26fe133cab38f3b019607247c985bd118548663b484932e9137260288dc8a423258408d8ea7025204bc03f80772e5e11bc784520d832a3ab277fc19f1dfd438e0059377009e046c19d91e90df2467430f8dc921c6524a6e4c11b032637240c650e385ae1ad42bd8f56a12314040974f57879a0ecc3bb4dc98e0a046c045817f0122133c1e98bd4801720140054a538236022c0c28d312b624dfa402c04f0236073c0e593770676467437c870523d208fc30f8083188e10649ac443781123c02108c57b0be24dfa005cf5705ae421408d8495086e3bbc84890e300160f0c874400ba86e1e843e6834f055208440d5800b1f8e05dc6e4828101923c0221bcf5705ae421418e8495086e3de41a5834d0786427a21bc11b1eae0b5c842831d1db23be421b83c31dfd10de09b834d236a20143e682a914a6002c0d58ead02ee10dc6c14f5782363d5c753920b82922584094410b8f321e940854f79827a51b40864f57892a072c4b081291eae3dc47bc83c32b120d247c151fb9d82006479d51f7883a13d48f6c14d0a7d47561db83cc9a9b35342c98d4d0ea21d3c592c5871649422e26183ec9ff701240238ffaa10b422c842823b045a4242842d08b210a08c485a508b845e08f411c908a9ff308c411e8ff8a38f400c11790209b37365c1178d9aa0c70c841929062a38b090410f82e9239146eea278896a36f090410f4dc7adbe0dc43d48821072536066c083211b8d4696094814b02920f32657c727195d260e28c8982a3470c644c551a1a06239e40ce8f7ca33f1cd4286519b86be083c77b436186c20d4c09c8742a32b3c5c7d1819d1c31462e8c581af033206ac6fa518b8bba065c0ca8e008f5f1e243d78195033638323c4d18b0f5e1e228c5ce111e1e06dc7d64f03836e4002780d3ef014d24de7818f01126e3b528c3cf891ed63a8c7c28049081a460e09e8790a2fb160c28c88712541198e10785a307ea198a8bac20f1c9505560aa80db11d545ce0b482750a760f0c0c74663816a1a9c91f935b0ffe198cb19515d8842515a8a2c1e1040144de3788705098d44c609f8143028a3aca877c097013a0b42876c0332a654376af89498a1b3036421084668f3f20e43cf455d81f6157286bcad706be2f123d7c1970f5d197e03e865ea17b38547ce819d1e2127de0f3822293c3278409289f69c47047c7d58195033a388a84dd03b088e367a834d12b20f2182c88e50658e521c943938ab8a0c335fc0648edca0bb21fc2e44f8b809e09140414c8583c6081a514d32507c2321222ac25908a911062208a2886fb09641be4dcf8d361a6434a8a329b63373c3e1c7c304fa0a146df47c38f8636c2426c0b5109936b611e8141111f46541b345758aea223c8b94afb850a2a963058a00953f01ec0408300945341cc13f8dcc868f164c1a348a9864a22a2507c3ab075a283a1d1ca2f1f150e7e01b8035006236b21cdc39f15f62b241cd8a4a873f0e7c51483a9153d0e7e1d1839f144128be1d383a1075a2a9250eca2f075628727c5c9c9073a0eac51749c9941e27241c88a1c9def1ca41a84ef18cde2e8a774c0e501c63c5a58fc5910b1a2c7a58cc59316313b962f08d5296434a145904ec3a032) (q (ReplayFast.packedGroup 6 0x1f543bb89270576042c08d849506c6473c662ccc504763ccc6cf8ebb01920062662c08b063a12547a68ec11dde47ec792804b012e46e4197919d03be2b2c8d343638d6a1ddc18e8495198a08ec1b18005082e3e340cf83bd2249001609d810d0f4e00cc065801924763dd46c6828100090d8e751819f03420d8c77d4cc59e1245347c980e90b86067c8a987692255249e00382bb0a0b046c98d81888577249c3ea947f0216001c08d831d092a1ad415d823b0eee14147548cc509061ccc9ac83650a193aa679991cf1d7640947d381331d4f00641708dc71b130ef48174cc584760c7424a80cb157204ec074810d0f4e33147ee81951f19331609d80330b663a4a55ccea9032a3a8a282c7770e9e022c28242bb924e1f5408580070236022c24a86b50eee1d3c15d850582965304241873326b20f74004850485773d3418e8ab9198a40b48e78faf1e7636248fd823323720b7c7fb8dc729260aec81b4cc582760ef41cb941504f23f848898dc722552ae67608ead032a3a9a493c11b02fe02449bf848709123ae4493937f0906046c0858007260e27e426491910c4a0c7424a83bd1f363dc466289231e663ff4823902f0c2a13741a78ab8924700cc11d80cb0276248a662ccc52285249e0858f4d26fe120c08d84c92322001c18e8495260e3bfc4934f97a2a217148a64eff877a3bfc7cb85c522a11f560858007023612542de857b2e5e13243ea831d260e46447cdc3bd1ee203a47999041239e411c07184dd0f453dc675d8f539df6067c7514eff877a03a477f4eb9809e3ae27a6c0cb20993bfe7608eff1d4d3d260218e049e4f09fc5524f259b4a03247924d65818a03246b24f259fee3cec6d2823304fe1e7400c421188220062085c6b50422042a780c3c9000d3bbe79d902d1c7e369406282811db3021c7804e93882e170c02a923a9bd33b546f48e929dab06940ce8f9a9d732f5401781df0685389e0d2819d1d4937ae0ce8d909bd3170c74b4d89827e04cc79a4d61833a068c75049af82e64dd456589ae924f46e48289045081e47ea404c19f1c1d1fb60ce81a31f051f66b2980a915950e5e8c591950346389a085c6b50216036c1cb966108df046c06d8b8b09910e5e0e9810a842f109c2f7846e82171ad4003800b8016056421385ed29163b62005c11b26fe132424394fa800f046c045831d092a1ad4003800b0af6085c0bc818526ee1c146ba8ee71f86371486d80e5021623ba10bc00b000e1ad410b849502363b9c18e901b027604343d3879b25ba15e4ac082d712c2436c1cb817f02e6371404287ec872f406c7e18801032a3daa10bc6b5001608462bd84648017001c10883970fb2055c08d808b26ee0cec3828d31001602fc06280c91cce37140258b752ae607fc056400b8fb2046c005800704223b9c11d84950786482c40290e51ed64234a1b8019069e0aa43d086330f9a085a3ecc11b0016001c1088ee7006608ec18e849520364b7409d810d0f4e0d648788dc926ed0d66024892684230d6406d86b5042259841cbc80926fd0d6635a821106b103a609d810d23ba03a2108c3970fb20844404c70526ed1f6608d80071dce16f418e849520364b7429343978be60e5a293c13b0a4d0e5e08d839703251cfe20a8018872f046c045937706760634382809126fe133cafd853503fe58021b1c7691e0d0d669bb87051db1001e1ac800b04760b5c08d808b063a125435a937706761c141b1813d021a3de43d4880b06ce18c41cb857b000e02fc16e873f24162014404894a8e7f3d5c3bb94932d862942003c57b063a04f424a810d0f52202c1b386410e7a18dc3d388270f2e00cc08d833b12c21ad46b0923b1736001c1f1873f241620147a984b71e991cfe7ab94931e4e47cc7ff439780160c7411d8363027a125408687a910423de49bb870506b2046c04586b526fe34c439f87d9017e0b84236831d072e482c402894b92960d2c1a683c32131252e7a8834907863dea1cbc39720491f66005835906c64ddc382937f0e7e046c04584cf063a08ec09e8495021a1ea440583670c821e9c3cd879700661ad46b0923b1736012400087d91db2230c90588051b123d243f6c281014d1f669bb87d9241620147a847d99b92410239fc495063a08ec7bc813d02360cec16b81d32e5e1f54bae85ed243a3ccc6b0834d018a3ff471b82c529250d8e9bb870506b2002c16b811b0d6a252c1b187d90e7e02fc3f690609aeb073c404c46f1716495239fd3770e0a252c3ec811b0e7e06240e7920b078620245da87eda87e1fb25dacea903563bea404c1cf02363a8c6f487ed88de10849ac47d98236022c0c292571d751cfe11d811b063a05e40bf8ebb1d6a35d439f8eef05023a6402281370cb63af425b943f1d72034c20a87d91bcd196e20b954086c70b5c1ac894b26ee1c1408d808b0d6a4dfc2678f25176a064c0e78deb0d6a046c005823b26ee1c149bf83591296022c2678f25176a064c0e7920b100a37a409b831d0786196c1b188090fda3dc46bf8ed51df60aa417182811de53dc608d8193039e022c9bb87051a621ad42364f2582364ddc382808b099e06340c8920b11863a8c75481ab07863bea6f5d43f20c1196e1a5834d0cb537a6a1f8ea2976b05dc4618eba92974ddc382811b03a615ec75d85ed26fd0d660a080cb0386002c11d811b0116) (ReplayFast.packedGroup 6 0x1f543b48ea888df3b7486790c5216211bc7af4ab98c8618ec31a8bb08a8b050408687a70f362ae405380871d1e3a04703823d0a892ae66ef8dd508de3632529c1971f7911be11e873e86b3462c8ca81a3033e37ca005c11b00160d649bf87d90e0a2ae40c943598d6a0d6421392f908dd289e1ce8a2688df0d6408d800b0d6a064c055943e86b3046c0058f7108de046c04583c906b24ddc0c88705099e34c4aff8a5288df046c0058f71000a022c18e8495032606340558b7708de16f4b9785350a664fac75680831b160084bc2870526ee349476e446f8016046c0c980ab1ee211bc0fe8b7701161ad46b48b751a623ab40ac95811f5d35a6002800b02363dc40c980ab16ee11bc14781fd0d6a34bc7d783bd1ad237227d7c11b01164ddc4b083cd0e0a133c69883e7004248643bb4f7183fe0da419d4b7580962dd45654b7782360a4423747d98152046c9bf84c9090e122475c83e700da1f62237c08b06860cec3828159065f133c69895ff0105002e005832f019e046c5bb432f80161ad40e9832f08de085e0e78216865f002c7b883cb065e4dfc3828ab987924dda197c11b0322559c1978359839e074c0e5811b01160f241e1958126ee25843828d310106562c05881732ba25132197c32f000a046c045831d092a08a41b48ab91b7a1c142678edd018200c47ac87a706ca42c409e83588183030472d4f9b83523d7a7c4c247049a0cea7acd437021a04f47ac4f71801603540e58f710792046c04593770e0a34c4ac580ac9ee3046c045808115721c14b0e84ce9e9b40340638dbc904f209c71680c11b313c067808f4c9df73bec71b4f4d9b3e030471b4f01818e030c6b6400b9e02002a792d0b1069642fa780c07902362cfa005c11b0016064a1acd0cf06b2431a77fc1b720953bee0ec902e9ddf06740d08e609dc3381c0d08e8c9db3050409a8e9e9d830b4c59f4ead809603340414ea98f5e42f2005d41500153a9e9b4952680171f346b48d11000a1ad41de83c7001637266c1900c9b17502472d4d89a02a149c7704b9f8c622e7a6c1c9231cb535a608d8d61aace0632692c527112738b479481b51125344608d8cc58676370c9bb4c59a19217148654bb59ac2360c6f24ab986d24dda01fcdf71c1e00fc70249279c5a3ca40db9012924720940ce8f5c904f031c0618d688fab462c85e47cda6fe046c26494c300f62cfa326c2591a2113ce215853e865f1ad4197842b023622fc32942bb97ee0f6a085cee71b8a399c76c8f6a800b001408586b528861ad416b80050576042c326811b01160cbc2bd877709e6133438286f70686524c32496632441193608d864d09061f340c9832f0be210aca2647cd890a1224243811b064e5c5435983bd07920624b8c90ef1d720b2a326d4430c991eb609e946b06cd0e5e13892d9059d042e002811b0d6a0cec12593df0d6a001408d833b26ee1c14085857904962584ac082bb26b252640108027072e073cba34397884a0e5c0414651976a3a8a1cbc1cb2e8d0aee00282bb0d6a510c15d86b5000a0e5c03d9644872f1ad415d8005072e15ec08d877706d619441a1956d0116133412882df00da1eb405481fd15951eb6056802528311e860628e368ca31c14326d35909e71094b224397a8860cbe08d937f09921c14ab6834285bf1944a67808283ab046c19d824b27be046c19d93770e0a042c0c2824b0e061bfcac081d48577001408d86b50676092c9ef86b5000a046c19d93770e0a042c0c286ff04961c0cac082d703ab4d6421290dd2b06193414782970cfe1abc35891d48217046c045956d099d03a63488cda800f022c9ac8d8b0e0d0016780811b000a062400282bb000e042c08d831d092a075407482df04763aec7d38f330266063481284b7207e3a9a16fc0e903aa001415d80070216046c18e84951e9a3b047d78f3b0266063481684b7207e0ef400c903705be371a074c1d5000a001c15d81590216046c18e84950d6a03a42bd877706d20ef41978ab90276248c1cb80cd282a311c13c910b223e371c7ed4397a316387c1b1c19d1e390cbe1cb804b019a505404193352a4e25bc109c9f7233a0d0a0eac2bb01d215ec25680070d6a0b5c1de87770116469418a938111ee13dc4d4866f0ed903a68bf80058576042c003811b092a1ad40749567000a064c2bd84b70eee40fc6624005800e042c15d80e92ace046c18e849503aa08ec0c984b7077a3d4c00284151f0a067c88e41d58576001c08583bd2ace049e7c9819f225503a615d800702b2042c08d849502fe0244074904d1d760d8c2798f330266038ca1b87a10f5a075429f84d3024e362479981d9069e38dc1978ffc83ab125475d94370f4e209c3d087cd0476022c036840b083a108c6988019208240ec243848915960b7444b8eb903aa18ac1098ffc89e7559c15d4363800e042c15d80e92e5e17649a683631e6606e46c44363800e0aec0ac93ea865f033453540e98116046c0bf89b70576001c0ac810b063a1254065836304761f54493892301d213cc00c840b0a7e067c0d0819d18b20cbc1de911f1a4a13e48944c5982360d0c6e494211d0913ce045811b136e31647c48dc9083a14fc27993e0924f046c751811b033e0ef477d47d5a636001a1b1c00702164c6c1b140e98b7a03a21b1cf93033e0ef489542bb8576046c0c486b5000e))) (q (ReplayFast.packedGroup 6 0x84610887a18f42362a047c0cd011d04363b9810c9af33c440cd8f62986b06540cf81a11fa9230e7b7819b1e2508860658c34821b088425e8423095e12dc25f86b511860434a108dc31af2381a6e1c19f033a39da086c18d07ba00243b395831b85002e005810c89671ccca2d84b29b3704ec76c44b3a3c61442128c4b31dde06947b142218ee6088416b83dd001212f425784b7097e1ad46e2956d1b3602aca23818d23fa370c1e6815904a23f1a6e1c74f0ed20ec43b18dc30ac25ada6e4cf331dfe38da6e2c22105ae108c0028dc5047608cc8dc91d11fee0564a6c80ab14d5371635a88c304420b5c1ee8009097a108c25784b7097e001424a8d9b015602a40c6946906360f340ac8a6b12de5b0c05b91e30f4208468208f331d760844826431b8e9e0ec43b1831a9b371ad446184b7097e505459f84af06ca366a6e1c74f0cce19ac3b685610762063407f97489b7b08cc11c8fec9b370b4c39985110ed23bea6ccd58d0e0d08863b986b51186403435a88c3084612dc25f80d7167e51a413c82e905ee0a441b29333044236267998ebb204a3fcc3a48ffc9aff08ec1198239129641ba662cd992016111c80848a79296229a642d5f9005d2b166428207135f1814383494b868a4212453c235047a417a402c27d14011cfe7a1907f0e7e41ea3d6c3210f591e6e8758dc5088e43d20fbc235064658243d387c903ee500430590a08edf40fc00c8f328a0b01240238f4e8603011c0218df88527084c81082371fd9084e11a823d1fed0756a0d82472e860812005c00b1e7a0c947b340cd8ede0c841918fee811f229c759831f1d5d00f611a823d1e8e0674724400b86420c8c79f40079cca067c6fe4005800a075400585791afe5084282808e800b002c2bd86b5198a119414983010016001408d831d0d6a001c0bc83c926ee0cec38293592ada20148428fbd1dba42c4072894b28dd001e08d81d505260c0400585790af6001418e84950d6a001c0bf8f4d011e0da41de803d0df21bdc3b0873106864d64109956d201a0c545d485271b1218c474e8edb1d9e0d3c562403d811e0da404b811b0e9e012c01e408f823656044b08fda800f046c3a7804b0312033404794151ee2248c1b58083135e549c4b78213043a2b2c9ac879b000d26be08d86f90dee0d0c9ac810103fa26ba491cf572a4d224e4498fbb036a3c420eac1d5124635fe1e4920a998b15ec3bb4923801607540bc82930af6001408d808b0d6a0f0c1e493770e0a35d47de8e5b112706bc0d48f5c818303046de41d5801615ec35a846503a9200649184b39bf63bbc0cf87691cb1075608d830103aa503c04584cd09061c149bb836b0256001414983bd1b06224a0eac00b0af61ad43bb81d50526001425983cd0a0a3722259c74f03aa046c0c483dd0012002c25980050526362c2bc808b063a125435a83bd0ec61d9c1d889612d6e05cc01380850d22488c6de8279014e1e643d28f591db90c5618a90c88fab494c0b943158b8643320eac00b09660014149857b0d6a05fc3bb83dd001207541b583bd0faa022c18a91a483ab075440087d485270f1c14949af87ca00ba3cdc3e517a9189600c8a530086381a149c3cb0d6a002c2bd830102364ddc19d83130e0a4d649ff915d0af256044b081892e323c0418e82931d7617a43129499004e05ca312cd7f1e0a37b47738f090062010c32d42938066046c35a800b0af60c04b7e937706760c4c382935927fe06248ae86f90dfe2584ac0857901160c7424a8f01135e09e4174829306ca524c662852702760434b5b81730f4e009c042879b07ce5264053807f0c4a04a43bb87651bd22ae47498dda998b3c048e68ffb198a043452987a71b361e6c05380871c5608bc7174cc5a26204f480e4a53806654c24d7c11b1f123312437cdc30675196e11e865a862b04b418a89a88bd344c42f445459e3e067c7e84301801615ec35a84650602002c002854514a626bc1e4800500160c042a28a53135e046c80681892ace3d7c0cf886e935f046c2bc958112c23f6c0bc920b1f7a3d7c0d583c3217d21be1de90be807b26bc045803d01fe07b44374fdbae320622529d4210a8b0c0408d800b000a3fe41b48a530792396c06f900d031215147ed4a5394a6396a7fcce5b12c23fe40bc920b1f363ef27fcd00d23e63f6e0ce8f5e94a706140bf8a5320193bc6778876c9f8f10ac16f87769f7310aca094301801615ec35a9551078e0c027d7cb9f17513aa60128d25805205ca5bbc22f2ad50c069bb831302360cec4b09581001615e41e593ff03125c6408d8f8906764ddc189830105f2080a180c3cb0d6a046c7c4833b26ee0c4c9ff81890a8a4f7c1804545809a05349f5852b01050c061e586b5063a046c0058f8906764ddc37c831307824ffc0c489612b0212dc2bc857b092a3ebc5bb852b0eee3ee41e58f0107821ad40998d251c6e3aa418082790a8a399a099c13d027604cc7954faf87961ad418e811b00163e2419d93770df20c4c1e093ff03122584ac084b70af215ec24a852d0eee3ebc7dccbb51d753ebe09883cb1e020f0435a810d0f4e1e6c6928173010a3aa432f8279014e35b2754c173013a1acc8e282d49a4b34946efc19d1af3068c7bd4d25808604343cb8033207e1e2c692821f1ad33fe48e34d258b664da25bbd58b02e52dd66bc8d988fab) (q (ReplayFast.packedGroup 6 0x3354383824313ed1dbe00c85d9021a071c6d7425182b2001457a853e838f12fc0c9403f84a2071a01ec0190ed2176435a8bb100321da4086803d097e12ec0c7803f079a1da497e82128c6718cc8a3840d2279084e6e181f79f1e02fe6c684471f0900fe086803d097e12ec6c4403d80321da42ec810d0d6a0a340028189032612dc05f8213092a00f4276959d032500f66cd83cd0e9e1ad4469803d01a250ac96582e9057a1a4428282b91522558494a89d514a6310201ec03f1bbe00f4003403f9b36377c5da81f7001600fc3d342138d6a0a3424a8ebb2036084c3b740bf817e4bec7804d7780923d220fbcbb5008a067c0ce80e303ee39fa099c1331d3204dc75946538ca63c740cc8f7a938f271c0cc81951eb9271e7dd819f1e21194e0cf81951f9d0a3621586532c0a01f41084019821a001424a86b500320a346bb945b26261dcc1e38299138e12ec74e83872d0a4924a1f881519aa360c2208a01139641a415482ad1c9d33567f48cd4938f1ad4a2d9313000a064c76c83872d0a598440a8daf0c723ebc4e381a3034a44a231cced50c723a5a502c637140936be35a84651b13426c8244d77877a006266ac1c70ede3aea00cc7730031229e35a8649114d18e60d38638998b0f74004958326752f7611482252109229e6bf8ab9216a1b166bf88a684a3032c7a641c79e9a03246cf401984a20c6c36284bb096e0f343a38bdd00321ad4a2d8649024d0066a2d83cd092a3ebc0e386330d6a19247a992fd00312f76817904b03723cca362c6b504a21b145d8d551079928c60198035006235da362c2510d8a0f324e7c0272d711b16128831b021a1b124e6cedb1c9218ac31b8ad08d8b1b1435a945b0c92377c0938faf25fa271e74585c11d19202e74b81a11c1d1cfe0cf8f988d8b1ad4a2d8649209a1b1417c82e9263e3722362c193097e409481d8d9f15f63fca18dc10d063612ec0c4431b821a063a128c7630ece04343a780050d6a0f041d883b305321cfc25d818f063610ac32980792d924c7c6e496a304a228c42208a010d8a0c7c722819d1e851b164e789c70d8a276a18dc4b10982202c30096c3234e079c18d480b897e1d3c1d887630962130471581530976202c2138e1b16112416bd38905140124be004829917ba33546748afb1945202e1cf83c105320ecc1d887630e9201ec040841d263e08942829085125e102c7808dc92d4611047498a010f1a1fbc40582e3139a28c418f907b20fa111c6d74a31ad4e3dd24e6c9cf06ce1b1636289cc925f094466247499c3614fa39fc193031215e425c86912d6e1804ab0864913aa357c4978c9e8c7306847c14625821a0a3625f84b703250436002828d02b204342eec24906d90a5671f86391e75084620e92e483ef3ebc3198bb5038a1e42086c6b50ee607dc14681591bfa0f1c08685dd015608445188a6b081614ac99a9421288e1da43b98495052a05ec3128748803304ec00c46259b162ed409d8eff00332ae431280190e7e0c947ba4295ab4216ca108c28d078e177405486b50ee607dc3b481591bfa1d943b0810d000a12544b782952a4e5b0c1808bb10a7e5314276835902f605fc365935f06da05cc11480e10422370c6c58ea302761e4470386330fd92ec60ac8af581020db231cc1b5206d177614681f7000a17740bd817f2d0a2cfa2eed4150bb90a560ac931309e613b4313428da8423c4c296807d00fe07dc3b48761021a2bd40bd817f0d960f344db87650ee61d3c35a8f1904f20a44146829505d24d7c3a3867f0abe470431c9333044918e60bd817f0d6a189c8f78d891bb63bfc319c6390c8218cc5d84f1982f605fc5fa83cc9e27508435a877303ee1da46fe8af5079a035c086817b02fe1b2c4db87650e9e3c4c78c827905220a3414a82f726be19fc6238fc70abe234c8cc8f3d081636246edcddb1b360c0424a974901c22ed43c88ab91dfd36260bd8d889e7b563cba44f1982f605fc5fa4f1383ee1da457a83cd02f605fc1748bf49dff1fb47474ee1aa4e0d624dbc6ed136d2bd6a108af49db72b34724ce4921ca3dec1a690989c9339247b583491ea139261a5834f21192bd60fb85dd8ed20d661ac85dc83ef04340028e4902f605fc30e81f702b20f1c1de876d2d0a0db457a8b3e8e931e8475d900d209a08ec3b741f7821a39240bd817f0d9618749b480910ee61ad476d945b079a1db406b86730ce202dc8b88e750ac205cc01493ff2cc21b2c8cc917117ea09e40fb46cb8de21b2a0fbc4950d6a39d426786f103d619246c496a3176a376c3a4823d03ee1cfa76dc6b51db63b82692cd2504ed3b8635a87730782248c6e48ee1033a06947c847498c92089c3a44e7589121214ba44e499cea0ef47244e9d895a12e474e4ed98962130474ed45b02b21d3c1b680810a7e1ccc74e4e758ee61ad476c89231cea3b6e06c943e9db30f04724d4211c913b3e70f8e07035a3a3274ed5751c56100a749c13502823daa73acde90f1139560808ab29c930d643c44e2b8c064a8a70dc4032ae937f62139452811f05ec0474de99bd206540cd8f90801750dc0054301808a0c026fcce1b033a3c626f8c1a51be5076670381d91ef51d2676a8e551be2383c72487491ce937a67ef81a11e39141602285049b17032c6c54ddb8186071c7d78e8e9b8b1acc98745dd8bba462c70881b51e1d) (ReplayFast.packedGroup 6 0x11b4002810d04a602b40128093044e1acc168405d8d6a11b40ab8005092a05dc97d880129b2421472482cb00ba084c25988d393920b644f24801821a094c02780830452017422089dc80bb24dc02e46518a7619b43398cda89674dd410342979382234a147c6b5003217c4060852b0fde073c1e1846d07961ccc328828f26be45bc0b48165062e1b2c0bb92fb256e0f74af18667292630dc7248dcf15b63484566428f803217c43f780c10a560f2c1e1865103da1ad40e7846d2ba226dc2418005092a245c0c8942101520a5c14787d110021d3c25983d50eca19fa48bc65103da1ad429581cf08da26dc2418005092a05dc97d95e31422200626783450e124214b618e491002084a328c6b50a56073c236873302ae001424a91fd053204343b68177284213b4469865104a6013c0418229122e2a5c49189db2255245e7bc8f6b1cce06a47e1425384a6392448b808294231ccc3a784bd288203fcac649cdad22087a3c6c6b3059d084e7ba8e6f036a44020e3cd4f19622bec5f540c1818200642f882d307860f2ca269335010202ec05c86b3004a0264a7a40c18032055c2f883c30796513499a8423083a02040369591018213cc3f781c3000a071c0c184b1022206040ba82130a2637141128e491b9e1a1456389e313922d742d9878d1421084e8b993750a7619f43b741c7a89a4cd404095911b8a00141048495044a4214724810d0425030600c81570be213cc0608175030212c426087ef0e9e0014169944d2b220f2c1e18081266a0a641a28205024e25bc0128761016e2734767912b035e3f82060c0190be20304a268081266a033c0e349dba1f20d2c7c941c7817602e44b780250445030600c81570be213cc0e384b70d6a12e42568d7502f206143f7874f000a1254a2683cb07861f4404093350532524c0938761139a03047248a8113b6562478441c78032055c2f884f30fde144ca26959107960f0c3e88423266a020411286cb26be373c0e18ba302ee1a147248ac7038e12145aecb5d0ac520064d78800974702041128dcf0c3a001414c820503c20a7c34286671c921db45638b5d8afe1734441888d06361ada57ec56f14f52a0e7de8f9b1cb52706276945a926f3c947af446f852e5702060c0c108dd042e4e0850504a2042c8c381370f5a24dc6f64a819eea44440db8e6e942f064414c94ff096204446cc4a13a0e6444c3059106895f12bc71583e694233d7c7de81ad2199278e6e69107088e443a3f7c8f70fdd248e35a8a830c6e2a023f7c0190be20f0c9fd81cf09ee4da405d93b128b601340ab852b01061ad423683cb0c924fec27b876d0ce6516c8fb8157000a125449186f10e1245c43f781290052089a109c05d04263c2487c958922251fbe11482532ace07b43f78801135e276c1af89e3074e0e7450849e39f9e44a40d88e7693b743dc73381b11f8526be02e8acd0c6e3c24ac490f890032b6c52b8801160658dc57e49238eda19bc2418ba290030e8418d912a8fdf3f2c88881b11cdd1e3616c89e9074227f44ff85872251075650582d914ad017676e90b921620c847bc401980321dcc0ea877300ba00648fb814d276204b4ab383bd031a120c27b84b91de11dbe0178acb07b5017600c805d0bb20756278957f2b2a16cc2bc818c838f0c6c0e3912b1fc20dc4889405d80324ec400c80050ede1dcc3f784f726d214ac8fb874f092a1ad40ea878d078235847dc9567292642140c491f3097254ec49180e101f654dc01e8c9500ba4ed461c478d803200143b787730fde14ac0a6804d0f1a081c014812883ab0064002876f0ee61fbc27b852b09060534026874f097a07543c68ac48fdf053429f8081040a00a4095476f8ede10ac00c86b50ee647dcb02476f80324ec400c877323ee001435a8d61097212b49c08ba32ac2119466040cd819a3abc759831f1d6904363b7810d1de60c8c839478d96720f3222bce3708ae41023b7c10d06420c7c7644749834e069473b46259d864a7c0dd92971c510c6eba296891765084e10982d9140218dc4ed4213942618dc50b41d587ba002425e874f0ec62d720e3cb0315de2b9c62d8af2821b419c773832521b500f602480470086393200cc005003200f40ac85dc807b00643a78005021a1da43b0803d098212c40e3403d800a1d3c00c810d0ed21d8401e84b9095a071e0ea83cc821b1dcc0e383cd0636071c25d84b10982001431280190d6a04343a7824703aa554410282090e66009416982e90e9202dc1094749816e372218dc1c70032043418d83cd000a091c1028193004a00a49ba857902e5071e00c810d000a071c26084b102221d8c3a78ac5076253fc6cc41c78ee6071a128c033006e00c46be41c78ec600643a780050d6a00f425c84ad07620ecc71594931f721d3cb618127010201f43a44127840a50d44d7403d821a064a00cc6b500324944002803d021a071c25d8189038a071c25b80190bb200f40ac82110d6a0014a21810d0ede2ec409341c78ede0434002803d02b200642ec82110d6a071ca21818f04a214ac09381c5ad0a4bea093c8d30c660f1c3b480df14d614141e3836d0452049c14c839f007e3ebc0e288010f1a11043f78a0105c641a431583a713c52ec60ac800515e91dbe01e8159078e00642ec82110ec204343a784950d6a1dbc25d84b9095a12dca218c9511a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158e2b18e8e8eb70b3c1db456382ce51fc2b184850b722c7c2b088a71c56124c33e8671259e1344ab8956f02563b0c93582cf0732082ca6c821d1b6241943ad88e31402226463e9751151d3b0e24285611c56229c26892cf193a3ad48ea83bd206a17148974eb5874a0eb45164e3b8cda0b3a547cb03140e2a3c71d8bbe9d671c74a3d87409d5f1c2c3a0456385f616e424285610ac638ac085817b1d4743642644e99a93253ec36a4e638d2e4a942a94e2b9c56398a737ce99221d213e2b9851d109d229e4538e6e9d3b40d489785c522652d96aca8c85031922064408b430a3214545b24e6fa22a40a42e191189cc741248a785c3229138ae7378e62914f38ac4534e5b8d7e396a74cd0250b8a443274bc267005d3a3e2428e778b72158a731ce63209539be2df85c1208d398e2e2914a9cb71b1c06c8cda9cab22d443c88849c5716fc2e09026914f40ac2e29116890f4dfc08d917f0e0a12242438193068602444534d6b9ad62be26fdce3d036a3ce26d9c6bf1c5531f65838a9714162ccc1d286578cae525260ecc7d1936065c60e4d6b9bf62eb245cc7351171359e6b582a9055a359a6b5cdb31ad5384e72a82a9055a384a72ace1905563ed2726cac706be29fa722c009088e2faa71fc5730ade2d1271dc593074a52548bc93ec9c571b1c33f4c859d52273c07b8c849c53058c5c74e238eb6237c8bb8af914fe52544ff4e1f8856109c36a4e1d9c3a067c0ce8e7a9c3b3dfc0d18e0a9c373e440cf91289b7f032c0638dbe9c1f2e64a568b9c9c0f109caf74e05801210542068d409bfb1c74387962d06be4e726fdc0ed158d37c6b2e8b4c92ab25541f0898485eb4964af042ef85de0bd40414817902e29226e7d7a1193d0ae696582b89b9b14ac296958a993b5aa46e68f99033a3a5263fc1b11c65224e4498dce98cf2fdcaba4c1f879e10341fb4bff90660fda5c8cb911c3a067478d4b91832e065470247898f5e1e245c881a11be12fee5fd8c9d18ce06c45ff4bfb983e31fc0d28bfa983f065c0cd8c1e9bf312dcb8d4817975a2be453f8817174937b67ef81992251377e62a927e9bbb57dcb554d83a492360a2f4c13b0bd11ebe0ae87ae963f164c58f4ddb8b3a528a66bc68719ad08ae11594228f6316743d847478456583a34fc5ed0e8d12a634484a888bb1a9c22e44fd805213f2084c0330211199635386648c2f1a7c30b4c378e6a30da600c08b1801308e39a8c229bab3dfc7e981ad2265373e72c8dfb03563852412d727104a37ec0cf8e2c9b9b06840d28e0a946f28dc9584b25a68a414a404d2b10b262c9214ac2950fda20226dccdb9147926265d48989169d36f60699660948f0854288494b929608da51bd3d9148e160c51b4db9949215b45224db3855636ca6d7c051005e2b2c1e984ce9b27364c8a74d9b9b7a3fac11a9004893b203c902849c9b33050409a8f6e9b273774223913a9b17412c06590cc8187030c7464d878196030c7304d83a926089c189806e9aff0e041db4d7d9dea3bac18f8eca9af351e435d4d779b26361c0d68da29aeb034c98f4d659ae60aac6dc4927885647ba405c80b20a9209e6b289268f431e844134d6d8bc211926b2ceef2d2a3d8a19ec33d2d612eae5d590069ac340547b2819d1cc534866c6819d1ad93356004928718bf103469c4c5b8ade2912331c3a70cc51c5e38b979a97675e745fe47a181963592220cd8b0f410d8e2208bb3032e0d8a5d9ce1f032a381a158c2b11e3a387c0da8fce85632ecc1588e06976706bc0d48f7a9763263c2b7897e974715bc4fe4b5d80da01a429f49af9f4a37e40cb81951c0511067998e3703523e9a1dcc4411c460ee47d542b1835639da147c28f056226bc8604ac5833e068c6ff4a8381c6317a4e6d47113992a0679b81b51c75285e8178f3303563e9a508d00903563e72469c01911a5202e76a880a93c7024405649db8ab215f24e4cf83213e0d3487449c1a59615a2437c86f067d26be1579086926f1c0c3808e54922f2f5419f48d38ee614da453c1fd005d20060228d768fdf108cb3d46c580da01a429e469180f601dc29e4651a10a14143c744b3806e00c46ea44419c463c821bdd655139d0cf66bc81a1032a3efa11bc6c51afe416411b90b485430204a2c4297a07232248c18c24851f0cf4158428da3b20812129c14123cd084e12089f683ab19a433b82a0838f1214b2a9786826719a433b829e821719ac9c340c18cce5d5a049cd9b0265017612c837a803300641e480190be2055c35a87ef0182120c02e84bb097212dc0c281791aea0f2c1e181cf0126042c399852b09061d3c0028ac5092a2002085c2970e6614ac241874f000a125413c94ff22de0a6445389a9068a25bcac68e2b017603842018a831c92084c4d7810a80bb00641e180190be21ad404980c1003201740ba8181022212fc26087330fde17c400286b504a60f2c0e796610e66120c3a78ac50e661d3c35a869113c60754359936909da0a3405c92cb013219fc0e38008851b0b2c168804f0cfa09b4138876e83ab02ec54184411396280483482ad03aa18dc74742538e9e45bc1e58a1680bb00642f886b507860174049c28d2d7d017635a80190be2030429581570fde073c1e1846d079626dc3a78005051e0a5c02e819128422a0c04994d91c920b2c1098651000a234a049c6b5039e) (ReplayFast.packedGroup 6 0x38747be81a91cf138760d581af1c1136e66dc8c91035638326f5c26529e526f611c89bc86ff032411c84fe83c307849554101a8e20dfc13a8101005d37867108fd1036a3c7a6dcc1af192113fe14084ff11dd365e33586710da9362ea6c8e769ae301240218e8696cb121c5b24c919cfa3f540d48f80969f1324210937a95633f947cc81ab1ba9297e8978f9503563f8a50eca1d21a90ade09c813f028a3a7a13bc40f082e448a0f2c1e5056e09da429ca5f10a529d6adb80272b55278674881971fc51f3602380431ca51d7e3e681990ebd1f367ea81a31c49121e24387cc914f0bcca1547cd986a3c8c0d38f168f4b0304b05473f8cda19cc36a454580621e944d144cb835a06cc7974487833206547c0446fa72e1512063ce271bdd000e06380030e061bb438086fb0dea369c59085b524fe3562063cc550007132c001838d1641000e26585b900060e2c0c6818f2b2a549c3c44003899616e4001846f22aa414c0a1848702f656546f18f99018e07243dd92770e7e0ebc0cf91328e7f414c6f180c72b2a3e6488c873f13c2229c140942b21a91cfe6f18279014e021c9858e94890f414c24383af22664e4c39f44878326549c90e8c9c88df132c1c6846f090e046c93f4487899611bc0bd838d0b72000c24387cc9313368c6f58d708f9b05745d689ff16de2e3c393847b086a154c43c88e527a629241d7826f158e1f345d3869719211f3617986ad059a53646d8465d9cfa3e040ce9034890f132c237817b090e18f61d782e9269e0f34a0e8298890f05740018a4900062eb41d684cb04d25cfc31e446f88de132c1c685b900064ee44b393072cba121c3e68db9169e2cec55883ad024a0ef47c04487890e49fa237c4cb071a16e4001846f16de2eb432e83af27262b1c1d5921e8cbb000c5a68bad16de1c9c5c7815d1b7229d49e9446f8006132c23781930b7248ac9a7952702ca278c03b812b17525a1472696a288df064c2658169071a16e400180ab243a49fc264922b269e4c7c1ea90d908dd18f659380b51bc111be02a82790ea62ea43bb86b52c8e0bec23788271b161aa4b15880b174200e431e862d0c7e024c4d1924c8997132c00185b90cba262457c8e291b2d2626ac9898896e33ddc7e681952055197632e84cb800637c4045811b099519760018b71175a2be453f830715f2057432e4d97975a2be453f83070cbb0e9432e4b718eee000c4c485b900063874a3f8b291b2e2ea2594cb1916e2168c5944d97975a365c57c4e1da5ea19c4335965505f6042c0bd8e9909912a0670e8a812e25391e36483cc9c473a4c9434de196de2eb45d38ac70d2e04948c995cf0381365e1d28d968cbb2e3c32e8b6e9b4b29fc4ff839115f1365e38e8e229ab73f8c82781951f2931662328e2a97cf04e40a28f2a95fb050409a8f6c80072bf4001959503192bf6001818f28422bf25b2cfad03563ce257ec0031ab61e2250ed0d30b8a404a1a3c27d01eb391c7a2819d1fe9000e0018d5b1c5628fc0c9834701ea05a4adb88a681eb356c0018e2b147e064c07880f52e322872578d0d521a2170c8084a1d9ab6000c7158a3f068e064c453d59519390d1e0018d5b1c5628fc0c988a701ea49fc5d1811b15e205a41a3959515fa0a045b295b714392d961e083af1aea209a57ecda30b8a3782578ca2707222bf2513c56f15e5000e07a80031d3928765138af11bf51e966cb8be71b49000e23280f51d3a0bec62c80f516ca356c3d2927f21b2000a3d2c19301e22872001c6cd05f61ad413c817b1642456486a905322aa4504785823b0286032c20b803709460b9c92687eb00061e940834d5b81ea16c25b2cc5901ea49fc34785b50d7e2d948de921d259e32725b2c0f50b6a1afc3668c5924fe0bec34786b504f25c441a390ff1ab6456486a905322aa45040a0823916ca032c20b803700aa493262cc0f518b23a72751c6f7098d316623280f518b23a762d88e2a98b303d417d868f18b209a414f817b1d39132e73a84ca98b30bec35f8c589d3b3a8c0c94c598d1e273c74c84c902f603c414f826b02e5289e5138e9c951f316480649eba2ee11524f3c9e7073a27aa07ac0f5151d3b561d58ad69d9f18c45814ecba24a449c2e2902e9cef45141674b878822450a5a1cf9720992bc670e85c514bf067c0d18e0881eb03d42324a27944e170c2df9032944f44b42e09030943b064ca2f8298941f289c50e4377941e0ddc52f4abf95e22d0c55f8373170d36762b98b6697cf18546ce465b828a196a51fc0d913c528ee09b8f34947328e428e8515147d28e651d851914712c0654f94568bbb05ec26440f5871a03d22b1c26f075e57320f4d3fd04ee07a4037441b8842106c1ed41fb83f601ba07aca8f0ac617740c787511cb655bc34782fb0d7e2c0407a935117cd03d60c6811d01ea39da2eec5dd151d3b2610e82ce8eb70e941d58aa28bbb17740b385630ea21d6c2dc8b1f114e1b4c36386bf0d9a396c0c9945f1b6227cca4e8de1227e420457d91568eb717740b581670ac61d44a6b85b92ade595424986d30d7e396c0c9811d17aa01bc68481e11b664b3c3ad45dd8bba2a3a63ec0ab01bd177663e82fb0d1e16e4ab7849326a2099c2ee829a9d874eac5e44c7d951e0bec35f83cd0d1e05ac0b385b90926099c8e1829b259e34243ad45638ac61b4c547c5b91c55)) (q (ReplayFast.packedGroup 6 0x24643c84905877a244c7a687030c0a2f6c18e83431eb609e46868c39120a348a5edc189077a244c33b86692a062d4614d94150682348a482cdc71e8e31921a0ce290332068c5fc400f8bce178c0e98341001e0f1c64a8acf03ae24124a8cc7103363462482ca8b1a8616f49d889ab045e3124652400f868205f4007857b0b7a2a244828c95151619dc334829f12d6350c0e487bb24ee34344a89477210a32940238bdb197623bc63549518cd219bc36a860123d63b646e749058cd22a2433b829f00120f74a9589050ba64ec46f4491b994231a46514341801e15dc3818341159e0f1c19f8ad52ac253fc79385d30eea0f0468689d517e2069c69543419e9a350c2de8009006e0f7433b87030cd218144b5829f15120d0419f82071296174c3b98d0d2ac224149438bf106ba167c48d43418cd22a2433b829f1a763c9c68685d3077a2fc40d38d2282131c0c1a08d5502110b463008b5112a1003e2de80090e0618043028187001e552c9ff83430eea0f1cab089d51aae327c62081d70946149a007c18702fe004c2de87030c0a2a243b9877506ba003ca0a82d1067e081cab08cc085a319bc33b83bd05a23ad4607400f92d6061c7a68d43001200dc13c9547001e325ca9382a5192a4a1c1108047197532a66e38c8e992f25ac7a68d43001200dc64a9529250d303669d833e96a7002401b81d7250d25566468c0d034a34624a8c60116a5241e4e88051009a00244a88955120e299a608cc1112a1317e5f88d18927f002453683e1150d22a600487030c0a4ffc0c0893f196a22a461e4bf18012357c5f88afb196d0a7633b8669053a5e4c5004c1b99c633341558c1a987730ec0044c2d801232a43058d1e845f08bc11e8231197908be67e822f199d303e6478c0f032e31ca615c59306b9201633b8669053600241ee8d1519c6357465a96cd1009304e004803703ae1e649da924d185523d6095871691e309f41408bd8914b317c00447c9801200dc64d8ce52a1e1e6609d81411859029e0eb8cb1192e029a081cc130206314a053cd43001200dc63b8cb1032a02241428c57014e47ac3cc85790f1e23d40b188f0820b350c004803703ae30e463b8cb101ca04143d387970f92229464bc23519e92296452878a82132f3c64b8c2518ca3d2448c81089e8f066463b4c8399065e9cb098a009e4f07547a3800897c700245f18ca91e4e347a643c06d00ce119a5ebc1d7190e03245eb4c3b893e129461d4f45aa7e31da69dc605282d25ae0eb8c9492a300244a883e112d5334669d8008994b002401b9287192931166689791046632925a4cb4918892a2e7a28a8b192d304e02480431825350e00484131a853d36aa495569e9300241ee95009e8f320c6468bd715f6327a7a2c14502863222668d79119a1311664b813918893126023804518913286119822d194128565d494a714293d0e29b80029e7b18544b64987a3660d624c2cba9130a18b44c34f258cde19a47924c4d80da01ac91c45038a06322409b8c448a0704d40a08c4c89f7140c27d89649e7710d44bb4e4f808e010c7274a2b94562b5a79bc23d045e08d482b4f358062196a799ce9915d92e4625d8536935f26bc209840d1722410a508c14114213c962788f249e531d448d84a23840a0a6204dc09b0cfd287e5118a1f0a322882508c137028a3cd24e3c9c714223ca2792ce1f23d91fb673f87ed206d2bd603f8af49e431da41e64d3b881a104c69d4afd9cda3dcc0d48fc895d314b40ad4a3b95d22bf451d901c9e3f0a84ad74f0f8d5616da771cc470a152ece5d98c86914344644508a369d27296c7498a2c9703142c78c870517013b4638e87291e1d233e24585090a161cd44674e9f9d3e3b441a78ee2954b120c28646eba23641dc8848db1154902565e784cd0dd60252777d10d1dde444278ec41b08cd3c6e284850b0e6a100a78cc6e90dde142a789c02708053c3e3928ad09dff3bfc8a684152271330e66189b497cf411c39e904c8bd317a48988f0e95d3050c5f34aad955a2ba2633c73518cd3c4621382a29e1f407475ec13d02823af2784d49323d21e0277fc413082e44f2762d0631d8a0c7c7714ef5947a28941b98a2c9de74eb45b04ef189065c8cb804e71a126440c1578e709ddf170c8124eebaa322f12144c1ef0d160a225afcb5f20b9195632a92a694371c3c50d4e6388f6398a773c71d0619216e318885a9dbb2e141af8abc95771c9c55d44ab8956139a55dc72915753b6e5c2924b16813b261368ec89db30c6cb464abb8e3a2aea74eca5d01da2a5a74cd39f16c53a4e51280ed14ad2c569828b32955b2cd45568b14954f03b45534e878d620874313409f87ae027a42dd77b10b6335a2a8c6850aa1369e37a8da680771acc01d4e798e5e0c2493c4d339a6643822aac7050aa90ab615682af21110e6e1cd91049cef1cfc9354b659f4206b4796448796ca121c81a4af189963e8c0dc8f0e943b2bc42df8a1c9a0b021c6824e4d80664d9c4b94da9847203148c14bcf8dda1c04bc480088aab2f3c1c7432b8aaa159a13dc32b0a3a09ea195c32b16c5369e37687030e02369a6bdc3d329313496124820089bf35ec26f8da8942f1b4c5c5409d813a3492329c653142d38a66328bfd835e2ff2710d68f10292dde190834916ed11be2378fa9206206ac79a4e1d92ce273c48b4de19bc2) (q (ReplayFast.packedGroup 6 0x19247ad834312263434009810482070614029c103001e0284029811d0dea19bc0c4812715aa3c9c3cc936f1e4e075400483dd0eee229c17986d32f2e228c548952916a625546158bf0824f0f1c029411d8dea1c0430097a50da2093c5e79523083e2ea4a538b4b0a0e34e459d83f5161d040e050805302fe047409380d702062f3ca0a96b300460bf46e6922f0e2d049e30293ff159e1c0c1a183c72ac227546af8c9f0336320208ec05305f6003c05080530dea19bc053d36f0eed014e00480370cee19a4053811d053e2f5c0998109125e2f8c4788a0100a6105454283410c161ad45ec8c2705ce04ec3f48ef92a1d014e4788009197231045f9930d0466014c09d90ed07be1e7208ec0a70142003c37a87010e061bec30086ed023a0cfc4a5822f0266049c1a28279010205fc05487150afa2acc49b8495179e03841dd82a11c0a314c26982350d6a1f246098c8d184a3224be1832114fa161c53742359c0a2f3c24a800907ba1ddca29801912d6304c14b422f814e1bb408e87030142003c37a866f0e0219a40bf8715045e1b5406c857d1dca2f3a117d5610cee19a414d8703067e00241ee955d13aa33a468f8cb9046a09f4476411d8142003c37a866f0e021c0c33486ed02fe1c541178133049202a4055857d126e2f3c00b8e1f023908be38186ed0e02028437a817f0e2a029c007866f0cee19a414d822f0daa03640569415004615f45e791f30e2d08be05086f5001e19bc08ec777077a1db2053c0a1001e244c00980a70e06181433b8669053e3d6c1a186010c923434082cda50ee230ac6a540a78142003c37a87010e061804376817f0e2a029c125864f0afa10ac5e740a78e060d0c33b866905361bb438080a10dea05fc38a89130c021924007866f014e5584622877106ba247c0818bcf0856505491c82452b5a0b3c452810519362ecc51b41058f322d4c2c98c1c82071c0c376870101421bd40bf8715001e15f2053c6770cd20a6c4b58009006e1804a2e83391e9a2f3ca9182cd083e59744a98cd519290286082800f2aaa04141e58013020a003c2e48103030e05f4053941b2f46258417c82e901760282053c00f020a004c2e4810302fa061c567870300de029c5c8944b02a612ec278807b023a008c05c8716814f0754793870300de343454580a717d5040e567800907ba2a4456a96fd2ac20f041b881891e4e276c0eb8799092a2f3ca7e957f020626ac1178d4f14a627544538bb486e35bf41e0817f06e118be01196b2846b347c64f8cfd1972310464081d70f3208d4726437195aa558400483dd18ee343469183711e8e5e9c53045c9878e0412151c0dd084e2f4a082c10503060a8a1a0c601140224545028a0285470414007866f0cea19a40be82a31722512c25d8e1f0afa5cc43bb42a3820a061c5eb86770cd20a7c0be8013001e18142e482a316f633443178a8b06821ad43ac82070406043c04095ef01411d6633b8669053e002401b83dd125e31145f188f114024934024966c8c5f003c0828187002605f42e482a316f633445eb86770cd20a7c00480372a5629e4084892f1a5a2f8c478862f0d6a0b9c92687e9028649dc63c88ef17d918be0078464854719bc33486d5068219a433b829f2a5604244978d0d1a5a23c44808a4f0545172630086490d9a19dc3348187053e18147ad86010c9218a40be87030b922a2c0378c450546011c1e6877107320d743ac891f160623e4bb289948b9318043348677030e0a7c3028f5b02fa0ce420f8a79059a0a8c9d88b48859b18147ad862f12350a8e6a18bd7001200dc3c592771a1a2facbd68f44821319dc334829b00120f746414105820a53f400786f50cde1c0433b87030df619a430086050dda04240ab801302f2061414f85031c3e3c94151800d2a222cf4a0c80cf1c0e081c04186d5114a5174114824507861dc4ab08d0d059a0ddc6198c7319de04f472645038cee19a40c2829f0386144c2bf856b0e0618043248133068624bc5f18da511e217241e488832ac222344ea89d90fce275a099c7030c0a30341034109820a003c09986690cde042436a8e1f29e224140c44133820a003c1a085031a7604cc054817f11ee24da281c00f020a35b408486770cd20a6c2818189125e3434478877713b60064504450382fe19dc334829b020a003c1a081590a0613c41699415015a008c47a450382fe505438b4109820a53f400786010856192491c83391e4a08a49c7824b001a140ca8884952ac2244c4528a531871041608281850792181433b8669053e1c0c19f82072ac22f3c49f4105801e04241a08105120b1564b8441058cd219bc082800f02120d0436a818901b22414a0a80ad00461c5cab78128920b003c0848341031219a433781050daa1c0c19f860523f2081404094f086833c843bb4109979e003c4ed81051e9a003c0c483bd02122dec6688a7908ca241469d94ef04f20c74aa394212a4a0d046468c2519523192482c6770cd20a6ca0a926b11460d046328bfd191d0d067a68009006e0f740eb878b06821e5c6198c731a5250a2084c00f020a06241de8bcf0cde1c0c33486d50eee04241a18d3b015215f449b94c5298104263348189077a19dca778b50820b3d345e7800f00120f7438189131a8625ac4ed8905067e540cab08c45021204146868cb1187231dc13e80e52de6) (ReplayFast.packedGroup 6 0x240ba81128013003c029806d00d2028402f8541136e2d742698c4d00a23814026800d009e0104004803707ba180462e8ccd1a7a357411883cf0c2a265c1fb96cd106654ac3bf813719f1017e02986fb001e369c050890680a7004c02f80a12b0a003c62a80530142004c93f89b70302391202fc053001e315437d8da7014249fa029c0a10026003c02980d51aba040c35a80e702ea060402f8c7a81cf028407380528207003c00982171a89039e007801302ae26dc11a854081ab004c0ab800f0c021924bd2842b2c421ad46718339136e33e40ba81811a2a31ec1bf8bee80a7003c00981091aba014c0ba818118f6040c35a805f8796003c5f78d1519c62a1408e40538142180437d800f1b4e31540848d5d142a00246a88413006e17dc61e8053094604fc02f8bef1a8a1b4c6718a8501920354a8a895b16b62d545a2886b0f22182439580e7264103561e4801280bf003c6a88c3d027e002425180531aba104c37d8da7002600dc0bb80d5020a31ec40280e50266041c05487972a8e33345cd805f079202dc5e083c32c81047606484fe8213003c4898d44820b004c00788a91a2902860e980138c02004c0278051189a0284be189a68143041400980a100ce01b408484671c8904260078013023a041430080a1130a15cc08489b702f6044e9208bb0820b004c05081050226134c5ae411d80263134026804b18c606746104113989a0144702804d001a013c020800f001200dc62e8ccd1a7a357409a8231079e1854053cbff0efd004e009800f18aa029c0ea81128027047405080a70226049c00789b7023618a400994ff03ad047608e80a12b3607c20eac6010ade2e640ea8b9483e3029c722800f0142029c09389b7022253ac0f88c9518ee065c60b41d78c0a081c6d28c2d1741044e053811d01420024089842703ae53c42238bf283af028408997952d91044e08e8113014e02846a7800f136e054c30097a50c925e5421597991f16092c088811b1c8a1814301802f001e3154337867703e202a400982cf0ee2075c5d18cdd196209f468641d78c02369440b4113823a02849b2938f2f32354c6a740a7801e047411789b702a609143028603014e1a7c0898111023600bc40280a9040d044e0078bef014e002408e822f136e054c1228d5d082a32640eb80a1006e338c127952b19f205040898079047e598466686b5008e26f468a4113801e26dc33486050c060814101811317a1093e007800907ba5b3414e4245801e32640eb8009006e1804bd286492f2a10acbcc8ce30d6a0ce47c58229049633e46668141008e091492693092f260a94a938c1a848b003c004840d1a7a2dec6a2422f801e32640eb811d014214dc9b2938f09a608bc0418235884e3512117c009001e5e646ae8415006e1804302813102a605640a68c3d19f23174071823d0a2e0d341118ccc83ab18b45c9411d81421bec0078da7023a049e0078dde823b003c0508d510012047442a83e1176d0476004800f0142180437d8da7023a2854a848c991aa22dec69e83cf0092050c0eb8415006e0b443698ce30476019441c883107c6049c269886b0c5a0fda093c11d001e028430086fb1b4e285413d8d50823b047437d800f1b4e02846ef8d5c823b244c007950901422ea4a5386fb001e369c5a64109803a006c4ac895d0c5a255a082c9d1189a0144027804d001e18046ae8ccd1a7a299c79e40a1814217b45448d4f0eea040a053c00f1a8902863ba810516f604142ed80a10c02192400481031aae127c05341058c0219246a781038c023b62050c0a10bb62dec0078d590c0219246ae8d510dea1c042838d3d09b22a32050c00f0c0219246ae86fb1b4e1dcc1ae8c991aa2050c0048413014216f42fa890d0afe4ec462e8103008a0fbc5a98ab90462186c5d74103801e18043248d5d0dea1c042868a672a59028630086490df6003c6d3805318760b4405085db16f6029e6af8701001e355c37d8da70dea141c6a084d91681028630086490df6003c6d3805318760b446a740538c02192437d800f1b4e00246a88d5d187a128c168400f801e028438086f500a61794036944d295e05e40c18c4d00d619bc33b87030cd2181490b818507960f241e192c9053e140cb7e877104060414ab0837680a7003c4e880a1189a0144027806b00120f7438086770e0619a430086050dda014c0c1818502f25cec90b83cb053e080c1a1892f17c623c46d288fb13e6332a050c00f00a6019c0368467001e01340258c9518ae067460b4053801e014402686f50e0215ec2e994af0d8a3042007c0a10dea040c007866f014e1c0c376870101421bd4029817d0e2a060c0c3800f023a15f408d94fe820b00246958be519562bec68040a78da6029a081c0530306040c02980a1001e1bd438086770e0619a430286ed02fa0a7c0098715023a2ee40938105040e50642be41058cee19a414f87030c0a04244978c5f17c623c450081051752529c6d2941913e1049e08186770cd20a7c489811d8e061bb438080a10dea014c0be87150026003c2be84bb0236548c6d289511919041600495650b865ea2081c18700a7040c1e580528207014c050800f0dea1c0433b87030cd21bb4081829f020a04cc497834317c623c45f8801302f2369438a83c92ac2161c4e941058cee19a4081829f0142003c38186010c0a)))) (q (q (ReplayFast.packedGroup 6 0x25a4399801f0e0d007600d801d2a42452a00fd5750a81007600d801d00a20134289850912e100764c794cf2a42452c28c864b1341006e010894d009a27142cd8f910036258c23a801d0a7201342cd8f9108721c1c2f889bb209654140ca8872803b258c4e2898f08d61ca449a401b809601344a689c50b363e4400e801b003e1a7c05889710e0e319c28989a713761ddc921893511c203b443e89411436158c49089112b020ef447840b1938a4e242b580b08d3f246429cc9710b3610e4028804b009a482423d88df242a154c3d781a90be2576a010c9c512fe00842bc959302da24b202dc0ed126900864e2894d12c6016c4c780210161016e4b1804d0b4e3e4402d8971024a24d202dd6e1137625041b98934804316f424a8069004201b41f4891b00b6163c2c4897480b701b403484950b7a14e4028804b009a016c0c1869e9237150438349198a521c1a402c9f9100a132248ac18f22da064a489ce35034a0684701490d8b4e16745ce48c3ad42230c0d081951f89241e45a874b086a095c5b4422f845e434486985c1201d24164b3962291f71c3c3858005150d23e60458bd5095123d65828a9507222822479c69925751c062d386a3016a1c02478c0bd127123be34782eb2d96077c14d43f1a762064215ac0b50d4e4e6c1f882b491db40f4741819d1f0d23662848f1909065c9499748b7828222a60658db4914f06cc0d68f7283b33bec6e181d8914b058cbc6926308a9091675a824491473f5c7c181a91cfd22063b4902e90d7498cbc64863a01239640cb8fba872f026c1cb80b890ab3ba48c1484d9f823da40d48e6481f703ec27b9380907f259c0ba938a866303bc0959617066120f63748ea2820f46ec0834839858a077c9964817896212a2402c3650a0d1fa60a492688fcf0a640608dea866313ac19847e588523e2a250c4a10a4d094e529851d04a51f269398b928f3b170c87947998632059498a46598ba2196202dc05b1e0e128c8a54791885622fc041478b8bee063a3bfc11715d11d7e0ce8f028eb31cc43134749974e14645e2473b86ea2172271c3530e76138a3a0c1250cfd03ee07d91f28e571f9422d471795e627f41c88a7a8e2b109ca1747118cb217d2383c04d25811c0e07d812e8e03116c425883c8df71a14b6946f5816a0e9c8ba403b84160b5c01d46ed853a17d22c2c58516bd026e9ab809a8773063c0c6952727620ee2368c71d27da500c93246c58c62218a25ac705096a0cfa135c26b1d2d1a7e0be87888d3b5acc0c44243848659c2243d49300dd09165178a0e827f121c122813e85932db4164859f16d919d6134931502fe5d3a337cac317320dcc57944bb8d1e12ea32cc7750539195605a8e8c853b1dcc2bb857b0caa174c5ce8b47173219647078b990e3a2e5c56183ab053a1c149a78b232e0e291232ccb9d16d6196456146558af615ac32a866f0cea11d42cf86df11562c1443c88e52ee62c1a33acaed074a167c36f8163086a1b744bb466f8ad615ec2e986550cde167c455887911ca4f6c56d977315ad19be5b08697086a4cac5a084350b3e2d84342869716c61c74bb988e311c2237c3fe921525c6153c370815d19920e2c12a8a3d0cea2adc90b83ad14da1be433f811f170119562bd8ec30bce174c2bd8b67179215ac56f87230cde2a6c1828b370b3a352432a466f96ce4ee4337467f8e464f9a33bc59f115621e447291628ceb10d451e83ad22d625dcb7289f48cdf296cbb38b368cd31a243468a008c37167c773461589065c021a0c3ad10990b262d3834085874bac16482c28013002479444fb801213ea04dc0090135182600496fe8c0b00246d946038012396a300c009190903a600480e8872f00241cb42c380120b0a2aec0090ab917de0048cda8bcb002464945e1801223ca2ebc0091351172600496b689fb002427e4597801257e22b2c0092c7d0b1e00482c68a2f0024af445038012259207fc00901fd0cde00483368663002419844ff80124f8207dc00901f513e6004916081e7002407944d9801213e2265c00923a512ee00491bc895f002433f44a980121c1a1f8c22d2a1d0f3e1e783f687bf04bc096802300ee02e21ddcbbf07ea2e121bcc6ad06f10ea6013802d087a23621bbcef31789014e372805286e3068c7b443619cca392c1a68e0086bb167c79d43418b4a2c5a19cc6a30d3a28ca195d0bb17850a761d5923711c62384425889910fa0cac5ca87350a0e2c8c1f7829c865718c43f0978b148a4ee453d42e7815e4f2215cceb92ca5031e063969e81a346cc00480d105710b4616896ad034a068470442d1a6da413a166cefb0e92386a14ec5a708850a5e5b2819b03423c5209fc487027e2bc461a8f1685172aac534835f1665093e38e8740848b069c5784235846a09140d981a703763842122c2350ebe3eb40d78e3c846b08d41228c7f1f4509160cd81a51c3108d63af90348463165c731422f8a2628720f8c15d1b710786195856483af16f4440408f860a023a0eac56d1349051657b8942827f066c265413381ba285a093c309107d04762f08bb88227051475e41098d623b22082c5d71b79040e14581e081cf108c25740d58e2212a2050c72306c1023e1d4919a80bf16f469b40538e560fc2009cc5b1491003e0bb808e801b1c4445b4009801e004c029806d00d2028402f8541136e) (q (ReplayFast.packedGroup 6 0x49a406c8188827700cc0188c2f17c2051c06c8066811b08a403e80790292322c21082c119a617fc2fe9269025204b49d88c6f0046038407c8c2f027600cc675879d14d6347465f8417008e02e46798c0b011a1de20a4c4210582334c03085ff0bfa05245ef87e901b608a463793fb26d64ec401180e101f230bc019813b19d61e745358d1d197e105c02380b9181603140469196827730bc01185fb0bf204ec68e824b0fca329c65f832314ee0a9415580b7181504ee617802309a631bc2108bcb0bfa17ec20b813b113a227c419879707ee501c6838d13211613f2322d3b1185d0cc690e8c6e8583342c06e86d3196507d62098130828717fc2fc832303e904ee2fd85f90e7a08f420b8644826317f42fc84a307c503be2fe85f907c6225c2058d0b1a0e17bc27a944c80c31b6c6458135189e04ec61780ef028233ac0a18d0f00c204c45e585fd0bf617e4aca83312862134c24a84bf1a0e0b0468146db879233ac09e8137185e4ec4627466383022f82315cefd1d5606ac752460ba20a3dcc0db8e6c8c0f439c0db8e64894f3244228c451036206b470044519c3206dc78b444988920eac1d38a4a889328841d68ac887fb120c28585110a56100a1f0c6a30b1e116a1e2c6971031014e33181250b460fd402941d5874210e42ce816310261b8436b86db0dc60ff206acb6701aa10d42b881d504d20f14b7483e110ee210496f88e708a10f1654d87130ae211d41f0892b01aa07541e284a704d210d43a58b350c6e1ce422492df08a31a3c5e344498e2617e43e0830515bd0f16134857107c21a2421a84750c521c4c2fc874b10ae2144947884125be489c9f884510cce1a3c87d81ed0146057414c931522de51c418186f90f2a477c3108bc30c561cb456c41d59616075441d892b078a182c303843516ce15c422443c583aa22249f88b6683ab489cb878b6681ab2a6c06a8a0d16ce07bc34481d51759035650681d315362d9c0f78571078a2604448815d1086216406a48618b322182495cb6723fe222459b92272d2d016e02d8e888913122418c84a8923f09d40b4853a92370e2cb24853a85eb5db41d282f48bab24ac2ea891b15de1dc448f8519160d247e58288d315de4e44573491ba506175648d8b07123e24ac2bf85d51a6a2bca48fc5af0ec215fc49586b315de2b9c2ea891f11064602495c77315f124862459755002117562ea8aec91f756549c0812f025a1324015921a8bab1dcc2ea8af315f215bc21a8b070d662b9c2c188fb15de1ccc3b88b05000a298c48f87ff10ee220c2a785cb032a066433f8aa2923f1a1444685511d9e5b4a47dcae70ade45f22eac77311f616bc57c8ae7160e2bbc3b88b050baa2bfa48dc771160923ee2bc877307661dc4ae8945b15f22b9c5838b0515de2c0c28c88fb264d1b662998066816702cc36c49198b1638aa1a7c027004602a41a744dd89ba448248bd3b1031124464918a968acf0a64a2381770acd23e6b5e818e8cab164432a404f809e406a36fc6df0dca0e949d148f18eea174a41fc3c9078620fa3d9c7fd0f6517ae07b802e8bcf36fc80980c91b45178e20b914689f319cc33680d309f1174e2e985e70bd6178c37648eb8a6e38aa008c01111f11e4600887908cb3004432c471180221c42474c01118d91bb600886ec84d70044135429d80220a721d4c01107510a8e00882a282ab00440aa48c180223d0a080c01102011556008855483c300440f0489580223872001c01100051806008860085df004417748738022245a3b7c0110edd1ebe0088c428f3b0044663444580221112386c01113391c1e00888ea8d570044549469f80223142325c0111895138600884e08be3004460c45ad802230222cac011180d150e0088c028a73004460044938022124a235c01117d11186008846088d300445ea438d80220e321f9c01111290d3e0088bd085bf00445e641db8022457a0b7c01116f905860088b7282bf00440b740b180222ce2041c011165501b60088aea80d7004456540698022472a017c011005d019e008808280b7171471b405180222632027c79d21ed013689485c32249012e0da8f228083068471940218d5612ba00fc6971af1007624d85b6803746243ab40118022019c03684690eea321c008c011003626ec00f801d0042271438e804b0ac627142bf89110d4a1d5c471884b131e4e344a640218ee2007e0348067009e0134035806d13661ddca67876905be269c31890ab1f2644ac1a78934803b25043b8805b1389004600887751365004600d801d004215fc4dd80110c62490c470887d12425e2c49a40118c6215fc92188e31132186446088df242a010418e800511d2258c4a6801f2b920fcc5ac89710b5225fcb6d969b2d8a05840af81db0021008600d801d0eea271430985ab0b5a26ec4d9863113bd007600e894c803f1c344b1401d8036007401085d9003e02c42a185bb00a20134241919f134d02c6028804d12e216a4241919f12f5008600e89710036007400f89c5003616a42bf89631376541446f9215115625fa00fd4cf0b5a25b200ec9bb00361dccb7b89c50036177c00e816d00b6250200ec04b009a0d8a00dc01b0ee6253400d801d003e012c2c88e8d009a3e440ce81b520960f0c894401f809a25e44a789690b463e44092892a803b006c0348051009a01b400e85830b2a) (ReplayFast.packedGroup 6 0x864b528077263e5a8c33d880b193a1f24bb089810461086637b867b0ac2092c9d8817502ba0c3c016820500f24c7cb5183811016327410c8a9b15be0d7c5e44219843208c653d8ac306be2e6210cc59f086a262476c8231088e1cd45c2821916f10e0686b8a94861f045c33d877702ea03c401781f9061e4c2c322430f8bda53ec41e424b849655b4b6793df2d4a05f441e41df84d25d3c30681df0a760f0c33d818e83bf1aac9d8879904d25d3c14c80c10a060d14187864903be19e4306875302ea0f3431e83810eee1b641ec450383be1aac33c860d04d25d3c06082992ca20c440fe850327724ec49d2864926ee05d40b4816f0eee0f64348931f10150f663768d751015077e134974f01820a643a986290db60c3c30f834503be022cb28850301fe0f641f146eba772524a36fc65b05a11b6e134974f1db11b66b3a84c1102d1aae134974f0d5618340e987768d5709a4ba7860d032619ee47887768cf309a414c941d077a45c2337d56d06ca188a306c0c107621832331c9111dd5191663e86d90e2118863f493b10325031eb4f8e271bca0684063460da41e4d7a303d6f9204d1656bb58bac8ae304742b884b19e663b0a0a1c1430bfe56543ba82f307960f043b885b909622ca4274c4490cb912c617e81530e1a0bfc179806d0eea050c2ff87710d9216e436083c10962181c17d83cb1a9a13a416485f70846364a274c5c12b2603c42ca93750489050e303877502a601b417e82ff05e60bec1e583c707821b043b886c90a6e37c40a9870d188e050c33c867d0c1a13bc27485b70c9617dc48a460d8b8209148d191708b83449c89485c1205d050e0a9870d0c1a35349d884af0bee24544b08103028601ba306c15309de13a42db92af0ea2577c0b580112d49181e0be83cb27620f041ac40218e9e00822ffc52d0a5601b2026c04d205d17f69ca83928be7181c7b4405b80b63a2a2f1ccf711be45dc44288790dbd175e92e87928a5356549f5818889fb189cad4862089f3427486182ab1cf9124624883da89ef481c79b90e889eb1d3473c44bd8ea22482252c6ad11dd128e1ce88a4888b11145c6449f881e178a244c67b09f110863a98488881b0a6437543f7808e2dda1f9c0c91379039e25e80e682030e0c08043eb808636a21f1c169005d0f3e0c489db03250d2e0b685b681ab2eec06a8b9c86932e5c58287b116610cc64f28aa307222972191caa3074228920aac7e902a90b061958bbe84670eac1ce8a64845b0e741d38a2c84573a7c1158ed3069a3a82115c34b06923a6a0fac3ad074e2b720f9c6f10c1905561c4831926d505267628dd682871c1437c8ee3131504ee09d8f771f9a06ac882413b914e3f240dc8f14826306e40dd8dfe81f304a4096848f01f2175a08ec66f168d041e29488d881df1bcc37e850a81cb10ac7c540a7a3b62022046c4f709fd021635a858a80cb120c40240379a1600dc681842100ca0214a6f8c8a80cb342c0468c4f0be6176c64581a11a2d018643e8848806f342c01b8d0f0bf217f4032841307c6127c68981f5185e060c0428c8a806f01942fe85f9006e30bc68580611916036c05383e3094a3b9468940a79a16109c0308c8b02ae036c0338229006e30bc20a840d01de347468387cf02aa46a43e28ceb0286329a030c0851a1500de03285fd0bf2054c01b8d1d082a0f8c24a87151a1500de0a98065006e17f42fc842b014e0f8c24a8d0b07e6334c0728ceb00c2580c6454061811a313c0228061019636d42b981951a2605f463740e59a16054c383811d01b2344c2238be0814f054c2ff85f900c610346858d0707e6334c0428c8b01de036c3e791a90f8a329c0f9827f0cc502160468c4f032a0674637960d1815019601b808d189e20bc41487d3014e322c032840b00c6104c20a8d0f1a1634740428c2f01ca034c0ce8c0a810b023462780450bfe17f40718779033a0214adb8c0a81cb023462785ff0bf6054c3558f8b19d64f5c65f4065814e322c4188037011a313c0228061032a06740cf8c6f181633fc1f58cd301960194116823b046632fc68e8839194d029e414803701ca041c68784a3014e30ba083cd0b02ae039424a84272c0503be0468c4f0bf6104c20a840d1a1e342c68e8d0702ae036c3f28155235232fc675822b194d039641887ab011a313c0729437185d03964148037014f023462780450bfe17f40c0817517c231bc04480eb0ef1023632280a70fd231bc072808d1a0601842fd93fb09a603bc41a8c1f1a0e13d468784a328a207d2077c0a70fd231bc072808d1a0600dc2ff85fd105607d468784f501de341c25280491a261dec044818517c1029e64580a71a1e559c47b8c6f0336345a053c0a7276230bc0468d0300c2104c2518131105620c443487ab0a4a50a42698330814f4ec4617808d1a0617ec0538d0f0826170c25181311a2e20a441888330f5650a4b178c6f01c2487484884d3079e341a053d3b1185e342c2de808d1a0601842fc814d084e47cc9c084f501c2341c08384950a810236685808d1a1e2f2c8f980fb005612f440f408d88420b0466980610292322c065808d02764ec46178323029633ac11c80a71a0e0f4ca1395a71a2e12542e1957b082e35ec68e40a78472032c024840f014e48ec6da84d30f4e145409780e12c5d029e2fe85fb081e029a191d3b100ce))) (q (ReplayFast.packedGroup 6 0x27ec38a8a730e1e3b7401d8771170500ee398873316fe2af45c2871b0c621a5434396932cd652ac01d8a408e2b1ccc37c83b126be27ec3988b7f157a2e149dc8a410ee2216c5c1470d81565cfa383c5b70cf11a86aac819280a7083c35080528e0300642c2c58511b11bf608d81cb039e1e4408d81cb064e073c45f81da84eb395cb47853b071219cc13a8319186d1bce40481808ddb1ccc9b493f88a7f567c04c923127f1053e0e9814e898f131c29d4527888e441a0c0d0c31faa439c1bf8dd2829f06040ba818319e2053c29f95910a6e046c29385b92b262c846c94527ab22234c99a83c90ee2149c53890d70f35149e3b88b31178a5a2c5d388d5177906de2bd819280c7018c19087ad0a42149a020c1b700811bae1379356858f0b1cacf46df83a6063236dc3052ef11b561ff919e8d872c141848ad68acf244c4764297852e2dc215cc02500520ae2244c3cb0acd06566bb8195033612220cacd91032a36520f0c0c92511020e0418e5703c20e3c21e843f0d7f0c6401746bd9dde01342e8c5d109a11aae20b8b868d3f39bc2ac8eee881b16c4590840c8cf308d4a108917027d19be49393130799191e0bd878880434bac96795b708ca008413887510c09008697592cf2b6e11942db82710d8e00820e3c485011634c40e340e582ae0392322ca63152e29b41b98a5c8c473a74531429f853e35f2310c6df2d4518364da89a30c5a18c44cc46078d821b242cb45ed88621c0213fc27f0bda36ec13e8daa8bdb0a14140905a84ff41c485b827f1b9517461d58330862b0c5480640f381e6563425445cf848e50d22abc5b90a5e412a298d14f0ed2449a297cb1f16510d0eae888ea85bf0e349a3816d0aae0b7a164c3430591001e0038f2b1c5e06d480c430b8e960c2a212c4252c0912f658d8b0d15c60dcc55444578c0e405a10ed6bb291e08745fb4429a7d656540c543f1921a2c8c2cf8b36853b174414e4291852232b210fc12d025e01f40158029043e13f215dc62107e107e6017816f0575041e54e8bc6801f15dc00787750851003e2bb85a92dc2003c083877506ed074606795d31381003e2d485bd0b9e59e42bb96e1247a150c08381d103a617d429785310ee61ad43f786710cfa19acb2a816b097a5a9448a94210bda11040fc89e300f25a141e683b70212362c43384031d8e08dc31988011c46003c825845714d107e614d8c7d03f2019a2f6c0b12d6512f63f7965502d612f439a85ed02f6362435a86490636364c0d08f928bdf019c13981fa8bdb11a40c9833f28420ef416641d18b9e1ad42d485ed03a217bc8eb85088bdb16a42e785772caa17b42d4848b2cca1424af287108b9f1ad42bb84288a6714cc58844298b5252cc3f495670b9e49a2193c11b26b20c9c26440db8852036c03344f98baa28b2185c309073a11ec8c7886108f65dda0f8c69b0615054e0a984f8809707c4253804b1c4916b6359878086e3068c0cc8e14800f001c0ce8370836306c470b8fc5034a3e7a0d8c1b11c5e066c73441b1832e06c480f4585a762019447d4583a33a191c13983448b031ab436a960b23920e02061c0c320950dee0bc837a8ac33a342e18e888a672a9c570450381da2b32244c1a11b0911861ce8740862722d42c08870801b11cc00641fb862607ea1c1ca450b0628d21a1ce131f660abc70a42ada3920b2a151c47b0b09080e6f6904a82bf1af436184ae82031a348b440d9a59e034c52180ba811b20fc3ba877102020234001820312ce036410194d70ee202343ba810100061b1c35f82a30be2156c0af42a38eea1dc408085b884071dc404687750202000c1888039077a0da49ba971706220364101834284e70dac1b48066821705d4085410f82ea05e426441018ee20c44087921723b204040468753277249a435f86cd0d8e1dd41de860500de524c94992cd0a1216b42db410f8da60a8c1e1831104d209cc04582a3055a0e0c13a816f0cfa02343a987752bf6063c0c480d92762046c08788cf005e1364b8883da855b020410187f0854704049c5926904de1224139827502de19f404682a308c205b40b2802f0836019c06d85b70a120f4c9ac927f055315f454042a3a7160c44a22817512fa092419f4153855a394c1548e6082030dac08a896681b3046c2be408d884e0c440a9833f02b20d0c124806701b21184151808b0ea61a7cac3853f0996023406f850304ea09ccaf88101005e05949c545038622208c19f44c78cfa09d4139876e82a7054c08d871488a359c4b4743f394b602d459b41b388a206e40dd81b31be50f660dd81b91c150e063338e3a869b44cc0db8e7a861f4dd451142c99c263eea121c07904850a7e83a906b064a437a125cf99215a0d3487f421981be09a40bb83c30a75077e785832121fd046601883f2821705f400140df85320864375867912ce183413481df0df2485c12593b926165d3c14f81750dee042c06f87770ba6158206fc7a10eee174c9d8829903fe0c7437b86e901820c3c337873505920e0408c84c70bda14cc06f806687030c041c086ed2b72202c1688f3513110e060a993df29c2188a187d3b10c923b6440542c98e6a0b22125c6790432259c13481df0df2485c0ba93b912ce4ec498596a2843309a40ef86f9242e057437b86790c1a0a640f6974f02164d3c355817504964ec433d856102d2) (q (ReplayFast.packedGroup 6 0x108c2248f07009e3bbc1908f3714a5108e2f4912f220a439c81a84f700663bf2206d32f02fa4ad21cdc62315350a4e1f5829305e60bfc05d938107960bf4ad783c129ae0762149c771052601b408b839b07820f2c03683c72726056a1cdc40d0af215ec1f58b210b6a1b4c17983c107960bec1cd44219b4a08d468d8600883b01346d2910487371af46d2839a88373bbc1d1804c85270bec1e5807f052604ac317852885271b3c36983c705f60fac96d840b081a15e42bd849505e60f041e5841b164201646ee84e900b2030c02a8a3b009e0a4c783817d027d0a4e1908a53052608f431c441b881a15e42bd85b0881b0f2c3b88775000510160d1856087d70bec17e83c71a210abe75b8eb1055e379a15fc967076d0af61d78106848f091c505429180c63772129cfef1c82067479f4063ad460c840634033864200cc031851f0a36223a019c03304a64a1a123c68d152d0906123829083cf090407b86f903ce46dc4fb9091267d0a8e7a582ab1c01080e20d9456813316342c98abe80b34c2c33c40499eee44140cf902a800300046e0805500020b1404c805926d6012202cc05500020b1401180f700b10266000805526364c646e08023058a016605c959f01a6080a024c2bd079900060008055017a02ec01194be808f1ad433d40018092011c85182a30002567c0138099079651ccaf290a88003011c80082a3213a0afc02394211b6e0a94000805925fa4224a58828121290afe0cc8fb68547011c15f9089284236dc02a82a31f6e4bec03b926885470a9402c89030502011c84a41ef977628340f78a9a846729ec2b78a7e84572eec5068bad15362cdc5148b668323458c9f68bc482a7193c3d240e9837e2ea2062c0c501d1053e0c09104818b074c29b80c503a61ddc20e8423084e10ac04080c50786053c0e983cb0792144c0e18d970e7e08acad0853b0b6a2c840c881852842187493595c5044a054c1228013224d06460c8973f0ad621bc1048db1081a134438b8da513f61c9c151422b879610ac213873f0846020406283c3029e0f240e1815d02ee05e4b9f86cb10de08248b8822b04fe1744887823314262b32119c2330a4e137a115c9e5045644041d589e6845713440de89fa818b03a43b880c481d3074ca2640c591a60f0c1e583c90102109c99a80c5080a2b5cae98dc5044a3922062c8d30ef24cd420e84230856102c04084950e9e0f0c0a781d307960f2407486ef0dee12b424285550aba064411586b3018903a607483c30ef2108c20e84b908424fec1f544218076108426343eb91a64cd43bc83c30af2109c215808115ae0fac2ea839d172e058c7e743eb95ae0f0c1e4822514563b644e440e987920f0c0a787790846234c99a841d0856102c040849507960644365838901d21acc9fd80c481d3074c3bc83c3029e108c074822b8c3a16cc3b640c595ae2f74a938225145620041b0889304562134062885481d30f0c0a7877908461b2c1c484cf011606441e4840b092a234c3a781cf0796266c3b2942101d21f4424493fb068a2b5c515822b06c2224c4268ee907d51de60e9853687232bbc4fd839114e51d8e3b18f548c772e8c4ff403f807e58343d0427b84f637c22a9c67d15c9151e0e581cf00cd0d361a68f7e877315e4747435da69605e4ae8430faca211f479887d685bb18fc31d8bc4839b15ec08d81cd0a6a1f640db42db89a203b419842a78d1a282a12fcd6b1751096e1e5898683eb21ac4664121861e15ac1c68121037f15bc5cc4121861e15ac1c68b99061e15ac1c68ba90ee64b0c0fa868505b62a5c4da89b914ae2b6c5e4869b05ba5344394859f11c6238446f88e50ffa48543da81210a8e1ae45db4121886a154c21d86e108fe3324153825f04b606fc3bc87b902410c3e3b082d714ae2b6c1d3830f17521dcc23583b917922e640ae872906b90c3e35a85bd061e2e6492283b10eed0c3e34285870ef60ec48b7815d0a9221dc913884110fe4c5c2e580a303860c3c1e6477b8b7a493a2a4c4352bad0ee60e988f107710b6e56d82d70ec21dec2a48a5726aa0e649b1857f1792534446f82db17524854b28815d000a5b9c71f87808ef7594406f817b0ef6259a3c0d25f17310b6e9b18bc90afe16f416e82db26aa0e64b28815d06220c741b794d10e52238447287fd0f6a1e644a481d30f0204843dd87bd1036201c1c983bd0bb6176451d836721b51e06394940d166504860e481210282070415583568ef70c4401c4763855638323b0c54914151aae7f88f41033a390a0fad3a703ea2962346c391160d15265998a5705b21a1cb4c88af0fba1522332c03b16ae5c5c2d94549a7ca0e9c56d449fa636575498c430fa6aa515418743718d56127c8a641af90c60dc47ce886306e206bc716450f84ae3014332405397062b5c52a8b3100a62ef201dc7730a9200ec39887330df20ec45638ba5269e45c49c9850f149115262a4878113ca1dec01d87310e661be43b085190a2a2b4455a88e9269e2b043468a1e8ec300ec2c686f92e161ccc3b08763225e0e249c98f95033e06d482794d51d211e0637c871a8ef71ccc469854914991ce60b6857c8a931d843b8803b0e661be43b1934f272616340928f81074e295452b88d30a323e52287c5490a1d1a3634689068e370ec49af47158dd64c2c1c7403b8e661be45c283b126be) (ReplayFast.packedGroup 6 0x1d0454a81250e5e082c1ab835b247e0c0c9dc8486818702d4ae381c08163041c5e2404f8b7a2b5c184839d06de2e0c0928ef30a32013c0838b9701620574232857911f63e347bd80c505a60ecc05d836281630c24092872f016213940618a5504ba226c05a8b3081870fbc1ce86b30186282422a88110ffa2314598820b07ea1d645de40c3873a04943e8896f015e082c0e087b3118902c62c6839d024a217443291770f6e200c8f8812708aa07044628a5504aa2824057820b05d21e32027c39d0b1a11ec4c181630e75008e01180c31ce6068c8824023a04638c40dd902a802b1ccc3b686730cce19e4a2d80150046013c30a91e302fe1772027c0b10a5a14ac1e6829b049202ac03340238cf2005404887331d4e1db4338867328b61dcc3a7804f0cde4e3c011937523b245c4ad786f1079a1794089814d00d1008e3b9804f26ca59846f880dd068619e400a873300460244a2d8173139e03dc52340dd8cf205fc00a406990160a44331404f8ee619e400a8df100465c04977817f1c55008e048848f028d0056399876d0d6619e4a2d8773018200541e382f9263e013c01280dd1be201a4382935f029203fc62c8df1004605f4094833f0b1603c207fc7731be21ccc33c945b090203fc0be8e2a82931ccc3b686b328b6005466f80c1078e01a4382935f0ee6013c01280dd1be219e417c931f2cc213ac07f817d1c920c8c2e040ff867e050a034d45b0e661db40608015009e009c01280dd0cf201a410a85110ee619e4011816902d64ec42be974880d31dcc6f8873300d205ac2be40dd85ee1ccc3a780b1040a022c27f83331de1013e399876d01820bdc00a86710ce619e40a4804f0906142c07b80dd26ea0a3206ed30102e5013e0a4945b0c921d3c3b986790e661db435980c1078e0be498f801519be0bdc6f8871901fe051c254850b2e0250d49d891af23c60c742f480dd1e023bbc026804f1c9e3bfc12883f7214a196c85541498e9e1dcc33c87330eda1acc06082f9263e0054338966101621c6407f81470952078c089814d03b1051e382848b26be05ca058c52d0a5602c20a1c2910c89044e0b782f705f202c462392af0bd61442078ceef009e191419080dd9e0e3c142e18eba813f00ec988409581e20064b3a406980120f2c715850701ba46ba00bc25713b900261e080950da6005c3ba8df100121d5417d82f305fe0f2c40a806917ea11140a185b71c5501a604a82f305fe0f0440a80170eea0bec1e5857d0e7205c4b5980690311025636980170eea37c4004875505f60bcc17f83c1079602544f1942b013e276c1e78143048a3b2a04fc2f300121d5412280950da6005c3ba8df11a9a181c36486c1078e0bec17983c1079617042be817d0ab612bc48293fd0292191204ac3c1079619e436980170eea0bec17f83cb013e15f493f8f0f031e1b2404a409f802e1dd417d82f305fe0f041e587510d821b2428b85f7079e01a69d883588013005c1e080090afe1dc403487af0eea37c42c88aac80d300242bf8068813b15f446040698eea005c17d82f305fe0f2c6f8857d17ea1b4c71580bb0285002600b82f307820f2c03487710eea37c46ce80090afa5c2402c8b24812b351c2fb40098d920bec36082ff0ea217dc1e082f30796002404a818880131b2417f82f30ea202ec360801707821dc46f88d9d0796027425780090ab62c9204ec16b02da1b2417d86c105fe1d442fb86cf0da60f1c00b8df10ee20bcc1e581e903ca4ff426892930d3e050c1e78d331532446a04ad3b104b501b6a93818e80d31dc400b87750a6e37c417983c1079623040eb857d0ea21b4c36086c90a2e16e40268e910346413a00bc3c1052617fc04e80170eea01a403694050712027a036c3c100da1b041e58e470eea02743b882fb05fe16dc3a885790f1501b600b83eb15e901a600b83eb15ea0f043ba86cf0796535c00b809d05261dc42ff82fb05e60bfc034818f2a4e08d4280842d23c256842db40698af21c1a00bc09d052617fc24182fb05fa0bfc1e083cb00da01a400b81471c8e1b040c496b3004e0f9c04a406980da0bf417f811300d202741e082f307963b840c4411385260f2c3bf409f87820f2c1f58af529ae0a4c3b885ff05f60bcc20d825e813b0bcc17f931f078e08943ba83c105261dc42ff83eb05f60bcc1e594d7013a05b42bc809f0d3e0e8c765409f87821b3c1e594d70ee20bec1798ba91b4a115c061809f0a02112471c40c3834e5d8a04fc41d034639ca04ec3c10d9e1b041e58e4729ae08943ba82930ee217fc1f582fb05e602742db88090186027c9ba816502d2586c0178bf729da0fe43e6806d022e1124211409f9b4a10846ee409d8eea1dc42db83c10d9e1b041e58e4729ae08943ba82930bfe0fac17d82fd1c563534027817d02fe181c780809f095e45145188365081a3bfc78c80f70796044c1e0804d1dde1dc417d82f310120274783937507ee2fdca7690a8844b1dc436983cb052617fc3ba83eb05f60bcc1e08489095a08940be8ecb074639ba112c775044a131e47485b6895b0f0414985ff0d9e03c43ba811700da10b41f2825f26ea0f8a244c2250b6e156417d82ff084f0f2c59f4225852617fc24183eb05f60bcc17e83c10796142428386e90e6a58c4112803d0d9e0dc49d893790af217a49bc8711092a05fc78082091012))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c3b982a500761db4a2d8679236619cc338816902fa45c4017806b0de244dc1019267084a38ac5d48b9f1015025604083cb07621dcc0278df1035e19e40be809512325a920d7c08127620ec415283cb0ee61d940d4942b02da05f493f8a8083531d4c29d83590cda145a040c04f039a075c1d89375035e0b643b982a5039e2054040945b0f5e027c113817903c902061d881cd054a073c40a8155009e06bc16c877303c606a44e6808108da0ac20d4c04f035e0b640e681e307620a940e7881502aa075c4f283c905920e9c1b081a90545078e1d882a5039e20540eb93750ee605b40bc81e3044e079631d828e83c705b405885b283af0ec43b982a50e3645bc0ba94d502ee0a647848179248a0a3c93f8019245507361d881cd03ae00ec3b68673093e0f320ebc1cd0ea60f342f086f126360e220e6c1cd06b21dcc01d816d079a075c2d9805115ea5a1423681d883af04141e68af52d0a11b416641cd854a1dcc01d8815132607060288664835f0ec40d7419b832e066c73041af8382073441281af26360f320e6c1c1054a073498589c6839b1c5405d86f100ee03e20e0c2a50382033c40a41c18ee600ec02781cd038200640aa889302d205940bc817526ea48ac264806b005e45c41e9867318621db20e6c16d06ba4e4c44941c18382055444941c18ee61fa40bc927f1cbe3d840da90c08373164422d419186de0b6a0b9c24d048505c61d285e2814b08f40524041837201020abc56f0a9100862ed802082931a140f8414784da1292093c48d0da9041e1da85ac820b00ec5ab4101887a124207ec0011ae103ee21a86a50eba237c90a854b0dc21b7408040e781ce5c12052c41701490346068839681bb046c7b8808b0af6074c0e681931cea02ac19740b1a6ea58a413a83ff0161030e9ba83d323c609d4058c16507c5025e69783111bb1017e25c80fa80a720741c9404f80a62e5c06e8b0501862e9cbc6804f0732030c5d38053172e21e44428bc710f6496406e8b0502c62b5c1d988ad14a9013e06e8b05009e0e7456b404f81fa017c04b804f042e4402027c0fd00be013c0829100809f013c04b84f11c71025e058910480bf017c07e80dd0162014c0278127028e041ca1088f9012e063a0a3c0c308c9049e598851300a62e5c06e8b0502c6030c5d380b10ad621c42294107a25213c40ec405f81fa055c06183cb0792070c0298b9701ba2c140b18bc5174e02c402781cf00be2d8410b83490a562954033812700e60b2c47a823f28f903f60298b9701ba2c140b180c30eee03f40e1834914aa041c3e88465024f574c7e740fd80a62e5c02780c30eee2cc421c8733178a03745828ba7016226b44d880fd0a4614742908b610906041c13c811314aa09741a480b50d4e1cac15a41138e9e1f441749421079a1f9c19b8298820f037458280c3174e014c5cb8a0909462b5a07ec04f01861ddc399874f00a62e5c06e8b0502c62e9c7e889cf01fa2b5c1bb848301fe01cc2518a0881ff4bec04b8011132503f659880dd160a2954985974a81bb013c06e83b115ae4dd459880fd071614ec13a8a55044e1bac37a8bbc81fb037456b804f0e660ec40288a95060a2cc40618ba70162014c5cb815d02d211942b78e5110ee21d4913884b0ffa21fc9c68a550d660e1c137966f178a435c8ad820b0e460d542e5819f0a6103760618ba70162014c5cb8bc71daa221443c80dd01fa0e2a06ec0dd178d03f60ae8e5081bb030c5d38053172e3b5452a888524ba2372061c773178e2f1454e8ad70ee62f1c05880c30322238443e87fd11be2f142e98053172e013c06e8a55057a4ee4981838b26ea2a5437883030df21c1407e81690cfe286c017811f0a26143436a9267177a5b145b040dd8ee62f1c5e2871d00a62e5c02780dd152a5cbcbb48b6081bb1dcc5e380b101860644470887d0ffa238c4258bc500a62e5c027835f060a5e2c0478ef70c522ef4105961107de376c59840c38ee63b545e340b180a62e5c2ce8b3080a7013c029800f174d014e02985911661014e0298bc7018605b402780dd166216a40298bc70162456c04195df085e2b5c3948341075e2952058c053016103760298bc7009e122c59886a315ae003c39483ab23262e9c47188e110961ff406e85690cfa19c42328fdf25764e3489480af035229541e083af059e1b0c4af40dd80a62f1c0b680c3953a2f12029c04f0ee61ccc2d7936914aa122c59880b52eaa1194930404f95ae2e0c0618bc70ee62e9c2c68053160a013c5e2405381862f1c3b98ba71706014c9dc8bc50e922a5450d88c9248e20b44c18b9680a7014c52a83a701862f1c5c181250d5e295401d8b830ee62e9c2c68b31043e02d406e8e0d01e302f46e0802709f903763b485b322b63804985808281870eac5c185a5178a030c54a87410ffa23840c840c381862f149dc8a9c81872f1454e83ab17061694092872f14aa4f4c47087fd0e822a5406186e506a60d6c07840c397062f1452a80ff177a2a741d585a50e5e4f4c47087fd0e822a54092885f27662d8406e86a5195e139c289874907de030c66c862681872e0c2d2872f27a623943da83ab024a19cc0618b3081ff169439793d311c21ff447188990d4a0eac092820f0fc226441ab86e50e7a32ba078cb830b4a2f14092872f277229549e988e110be4eccac08b6081bb) (ReplayFast.packedGroup 6 0x164c3ae825b11c6212c9c681e484b737c452b8219947a213c51a41e59666238443e81df96260a2c69f414180c201946f885930242079406a949304d20a7405d822500121e642be927f0b6e228410c8141215a435474a831703be0aac50c4065824223a404a82fd0b6e1d4c134829d01aa02ec11280a9001208640a0806504b605fc37886f900d607cc3c483d323461c0a032c06500050c5e98c82f7077a197217ec12111d2025440482fc861b0ef416e42fd91d209a4090829d01aa02ec11280090f3247cc2db821905ee1e246ee81410cba05fc6bf803900c608cc64e406182422f2406a806111d22e7456f8a5b074e09a414e80bb15360d7c59b83f107e60bf418180950b6d0c0e1de96b485fb09a414e80d5017602542638e7c81ab035c17e406196ce2a6c56f835f0e46296c06a846b166e2eb469f806127190bfe2b5838d0b290bf608183af283d048e18280a10e82479450d4121862e0c0c23582ff02462e6456d82fd0242166c59941218e5211ac5cc869700164b0c3ab88e311c222345db831b0d7211ec5c287351666154426b86b102410bf60918adb062e1ca4342830308d62e6434b859f0eae238c446866082470c5c181846b05fe1c3c19982fd06660c5c18182ff024618dc2358b928247190431b871d0e1e1a5c2de82790b3e5dcc18688e10fea1ff443e8743159a0c141d593e31dee028433f8525024621b43d187cb0e8e0cb2199c31705fe0c0c235823106be0ccc31b8acc8667167cbb988e3111a1bec55542fd85fa24a41d58ac2862f002c17f8bc900162b7c18b800b0c6e2eea18bc00b2f16234444686fb166d0bfe17f8a968607002c92742ff80162a6c52e83ab118d0bf634b859f1d650beeab886a085f304f46cc901e85ef24246fd42f38ae62bb2177c70f14c50bae71c81bb958a06ea0a0d3b10c8d04f60a08137027a3ce49d88ebe85bb39a41908dee85334f2c14c834507010b6e1a683d91d2a06d47cc41318c1604c47bb81b51ce506eea658f2c834f01040d381bb1be90b3e35581a3033e37da129c2532c1a41ca129c1752762094a166cd2103ee067474084471d150b2e44686ba859327944f480ed14150af6242947f133656841dc84ef0c950ad6a3f8579023603147604153973a283459b8a5b07e61a1c16c850e80171ad400540158d6a0052027c153009d0026004804e855f14fc02742a98d6a0b72151d26d009d0a7e73b804e853b1c34027429586f2013a149c6b50c190a3e2c1804e851b160402742758d6a0a72046c08d009d057e0af804e81b30364027425f8976013a0a3c147009d096e33a804e84a35d3c027424dab8a013a121c7a5009d090639f804e847f158c027423da4d6013a113c605009d0896b9f804e842f180c027421585de013a109c8b9009d080e35a93de83e31ad45c541e98d6a197a0f3c6b5153d0796b23804e83c71ad443341d788f2013a0e6d293009d0706b9a804e835f159402741a98d6a47ba099c8bb009d041e366804e820b1b1c02741038d5a013a07cc6a9009d035e347804e819b0bac02740b18ee2013a04fc6b50c9102563ba804e810327d44fe89cb141a167c34d8ee680df1dc400540518e1e286201dc1d30cf1004e5248e511489002e009862900de013c005803b14ae28d450c8081144900ee1d8877300760702009c06f07621dcc005803b009e004c04f85b300a2025204fc04f001601bc00983b1123e02f43b985af02da11949c982b0812b013c005806f00260ec43b985b314ae02c451a8a51143228943188081af16234444686fa80270ec43b981050f5e027c0ae8013144a2924a2d8a57146a294450c8a45070618c43878453226a5d7c43a406f87625a3c03795d32bb901be1d8891f277201bcb8583b106321bc4b47826f070e1acc08382d5010203e484881e700fe5812040d70b0d6609bc1d882d5020e084c48f806b2d1e05b41c38773009e16cc093808100320aa2040c04f003249fa037c993017101ae18b86be80d310e4b4c954f0a9d002e04083c70762002c18891d9020601ba01ec2950fd9002e01e800b012a02041d8891f0ee61ce40d4403d8016025404083b1123e4dd415291b7078e0f2c3b9836f071a064c0c6952704820594017927f17ea0a7c7388279072620743e391b7007a552cb0c83fb2c5100f6b6186631e1a420caa690ae8017025404083b1123e0f2c02780190016064c0c6922b01ae1c6c4f1400b812a0ec404081a902ca02041d88095035205fc1e382a528560f2c02780190bd212549ba91b70ee60dbc017800b04f21c6c0f9813307a610947809629007a0dc42e78a3100d201ac55c84f71e6e068c735406b86e217a43c7881d021a0e4c331911280d335a40668a53055d002e1d8808126ea00bc04a81a902fe0f1c152942b0796013c00c85e9092a46dc3b9865f153e586c580812914623c0418080690986586477f80071e6e48ec3d3800b176a0aba034c2a501022a7c1e383b1012a06a4a15937500d6013c00c83cb00761d4c25484cd070a0f4c2129629198a1d9403441a9879645bc34e409581020ec41e582a5276202540d78765039a05f40d441cd876202041e581cd22de556c29d41cd812a06bc088804f003223a404093b107624dd41528169285600bc035808107960ec43b9803b0b662a941eb820303b106be088804f003202049d883b126ea)) (q (ReplayFast.packedGroup 6 0x1e240b6804102a215dc68483c10aa65abcb5281590492050a0acc12b02a200443c485771a1201041e085532d5e5a940b68159041202ac0338af5028505663c496a50b41004609585772caa0564acc88010a86009402081510ea216f43b983c1104e042439b8011090a585429e8441012a0ef4205842b2d46202c11c82931c4637220acc5772caa150c0128469063a04ac3c480410bea0b4404a83c1077a0424b51833f081205ec400809f29f61e844058cc30cb505462a1802500ee02e402081510302056c2bb96550a8600942348159067d06062a1802500ee02e40a8878902da01040ad853502b2050a0adc3bd02b505463c4816d0082045c0bd811502a23774b5183c10c8a0a64153835f066104ae2a18029025648bc03b857700fe17d4b03809482af0eb41d58a2482235c64b7a410f966602d452b40fd8afa49fcadd8530817702ec43b40f78aa221da05dc7310b3a1abc2a8401982c600643b9809f063656ec7f04019823a03c4005814f02c6167434c843900d2273c75480f7017600640ab83ef09da478c01780fd08be044442384c9242a15ac22940f78016273c078811d029e058c2ce843900d202ec00c83b309da14048f1840300f6107c97d831b021e00f200cc00b1d52273c034811d029e10e40b1859d01e202ec3998699258e1d3c07b86b30766006455297290c021f44336868129ca0b5416b820b06364af4b6c88b3116248048b2861904b2281a07bc73302ae00bc07b80191549055e3b981570e9e1d942cb41578d020754524813b14a102ee399800b26d202ec4e7930b07fa055cab3861482af1ccc9b483ef2bca03f474640bb89061ccc00c850707de03f471280bb017a01ec78940fd816a2944318871f0c2d03c60a781630b3a01a400588d30ee616cc07e80f10812101c4e7831b1fcd03c639886af28b64da41de83c3043e03c43c496a305a2273c39e95a9101503f63b985b3001603f439886af28b6187c910936907864cb46e0821f1d521e2207ec14f02c61dcc2d9859d00d21d3c07e818102ae0e840ea80b51faa1a047128767013506062ce816307663f541ce8abd0d8a2b4a07ec14f0ee616cc469800b023a00142ce818107664da490e80fd02ea05e44fc40fd9d5203f424a804125fa508497d97192c1a179c03c81e32d0a03840888371044643dc84291831e0d0606034814f0ee616cc469859d00161d3c0ab930b074207543d880b50d02070c7488e7d0ece0c0c300873d013e202a0abca410d8a29420a7c11d000a01a43b98b2714d21c3c555828b0e460e74bc787fb119659a4bc596dd041618a4b618b2e827f16640b1847b0e420c241858125073a0dd43fd885d09c504e65898373155504763b9811d00d204e46f880692e1a49fc34c84390b0e058c229887710f6489c425925910fe4e140dc85cb147a02bc0d187d113ea48b4371837c827337c42c38163162611d42b694c90a990476005811c80d32e640348139177d01a60348b3282771a542fd81630d0a10d40ab887710822234664922d262e10cc35b825d04c618d4a5840698d2a17ec0058b071732058c34284350b3a075452b86b30ee62ea40df815700d221dc16b884b2f020ecc0dc82e7141504e60058b070e621abc599859d0aa221dcbc6976e826722dc3cd40cd819a5b2a077d69d131206840d28d6280a73bd452b40418082014a072d2cb0f11036e86c8192819f096c52b40c9832650846ee40a7a49e002204cc3c9027d00060538001027e060c0c28099092a266c1e58b21218604ec3158f811faa374c14080c9086d026609f80010afa0f2c2f88185014e0f246f880470132053a053c13f0792029c09f800103a637c402586ed249e266c0c283cb0de604ea053c0a70b7a04fc00083c90796012c0c280cf1c4204ec376924f0302164c2c880db1e22266c40440db819e0f2c1e482af01ca090c268880903a212d455640a78b7a000409f80ef0a1250140258183030a033c67681fd02760f2419f83cb03961bb492781810b2613440f291a90265000609f81ad03a60004053852e800304fc0e9804b0002297c7039128800344a47c08139027e0f2c8618fd50396074c0258ced2242103c06d8001284206ca000c04b000200c404481e1050204ea06dc2290476036c89a41ad8ee604fc02583c91baa1bb406281ff044206b47c18f691efa1cf42df8ba8835b06b47eb8fc11fa21cf426d8b848443012c52f8f81226a439c894873d14ea13745c241ff827e012c06781ff22521dccb6441ff827e012c3b980cf2d923f3c0d68f7a83fb0e3c336867304de18220f2c295017506ce6c881ab1ba5069e02180011c49036608280d88083069c020414193f2132455283d326f9037e42991a08083010470081a51e5d012e0d9804a81830ebc9854061964216d4029c2f70cb900e60308141277209a48ec83c1061e07fc0fe83110f322524037965102d25b9c18e836f249e00e41e18895022a05ec06080df0bb2176c01f930b147600bca49827918fa019c0f285bb210a102c18085bd005e30dc1fc8053006215141498b751aca0882029d0851c461944029902483cb027c09385ba82830c44b288269044a05ec01c896680c301bc03040d5949202d4593406584162e5431481cc80c3048404a8065024203540308141248a0b7c1cc825f0d2603e40f2425ba71a2cca0f2ced11be2) (q (ReplayFast.packedGroup 6 0x1c9458a86a30b1e006a03ecae7029e2c8a037c02d057101b6310880a80d70ef40204061875e00ea02fcabb2ee9012e0ca817d1bc6363c0d08da08067012c01d83af00c2549c0198ebf018e01b46f7403380760ef4030806f075e549c02583c10066209c809819b1b0e3efc0bf956721aa08bc25090d2806700ec1de806100de0ebca93804b0ea60dbc03e813d00d651c40c6878911e200cc0408fac806708e40658081034e2774019827d13c23ec402f938f040102064b987a910420e52035c03b00960ef403083af2a4e01bc03e813d06de01ac04089dd04fa03d4a498083033a2a0c72940838ec62862040cf391c7a2a0c071875f0bfa53641a3406b80d6018203ec1b1203e589c0bf9567019643fc87e85c5094101be01d83af2a4e012c031830d00de0c8403581b080df012c01d83af2a4e018c75f806d832e3aac035d26900ee278a030c03b077a012c1e083af0312018447f806b061a36040368edf1dda341418f8ed729263b32036c321064a42cc8368d052926423a035c03b00960ebc4ee8a19032615ac0c4816d004601bc54d80fb14f50186025803b07820ef40308989104e0a4414089dc80c3012c0c480c10075012e1e1803b805201bc0538029007601bc0258061079a4c6c04893b92615018601d8c75009600a401d806f079a4c6c048404b805200ec011806f0fd20f240b6817902ea20fcae985b7026217cc3ef82db00930c8411940298076008c03788f1009600a40b681d3012a01241e685db263600e40ec9527263e264c00283350ec209fc0404049807200ec014942b26ea247c0b2802f012a074c025802303ce0184024806b013e0f1c2ec800700da037c0938a9703521cf401e406b809200a40e98095007601840f3942b00961d4c045831109c2132c0d480df078e00f43b0873d000d012601d816d00fa012a014c04b00520bb417493b9269e4cf417883cb11e200ec01185db078e0124035817b0106440483c89dd050a3742041d2fb00db1aac175831f000d01ae17482f1084d012602580490051012e478803b03a6012c0209269276201dc01c8b3e809700ec042930a8077012c0358659007501ae025808300d60e2c0e9806c8107012c9d886de80d7012c01184a70bbe0d62025c06f0716247c06196f102aa012c03580830b6d01ae1c5891f01865bc40aa81cf071201ac0378121009616e41fc84670561048606181550716247cb7882b10a7619f41c5891f01865bc40aa804b07121c1403583db1cae1be448d8783100206140c183cb1126008c57e81cb039e01bc0f88df9079246b46f0850d109a0adc45182770b6a1cf408c85791752359c51c40c38a7619cc336838906320e2c8b7875301860624a938359025201dc2fb40c38a764ec43758358813f3494b0d83cc81230d2c020407d80de16ea011c02300de04ca030d31b24d207a41e64049a7620ba41e588f117e900a69ba838b277209bc2ef802880474ee4137839902b20e2c9ba8029078e0184024802307164bf41cc937502b2025403e93b92c364d3c37c816502d200bc0b7806f02b617640a180910376001c06f850d024e0c7c39e83f903520b3c7fb40918092008c32c8159012a01f49d88bf480470e649ba838b02ca05a401781590092025403e934f00c2491c03793b902b609bc4c583f107f200a4b0d92fd02c20104011814b27620b740d1862480530f340e2802880c30e64030808587164ee463a407da7720482030c15904de0e64030809f071d0186037924702b20e6490e85bb008101269238159073201bc1c5804900fa48740304049812201bc0ac8399248e0e2c01c8151101201f490e85b5018605cc9dc934f00924cf41e387c280fb491c042807c81870e640ac838b25fa0f32048c399071600e4048402980520f32048c09104de02b4b59941500f24dd424c408580de16da03ed34f02b2491c1c5806f10124ee4061863d02a201f497d92fd00f24cf46d8407da69e0e640ac838b02ca01bc9dc815b04de08fc02093b10252127c03e8085267a0432061c39926ea0564923838b02ca05a49a7898b01861bc40b7806f101205fc0bd9421099e49fc5924159a48e05620adca9b075629720acc39907964ee403781d30716073c0bb84510fce53640a888090b6e36c20a8c9e5075628320a1cbc907562b6a099c15715be0e9c52d412b9eb6090204fcaf706b100a60b98498804b00442d58275004a0e3476140258c5200442d4857f004a00a49ed9233155d00a6008827511c6223437d838d0a65009634b80110c5216a42bf80290e4e1d5c47188e1111a21f48c68024805318a458e86fb115e236cbb98b84804b1bec599401183a6003c3b980110a86009409580bd0f1201040b683b6802315dc0088543004a02e406985f52caa01ec2008079242650840958151005216f492380950d22001404f86f929c650f4743850503c60f9c259863313de04cc6c4409f8aee00442a180250172034c2fa809500f2080c04f41099b12364c0d081f6813f15dc0088543004a02e406985f50d220254002965500f61004a1080290ea2264c04a80050ee60b14b0f81b70e6e1b62008c12b02a2150c2bb8789008205b40088159078204240ad821b028602541b696a31bba511c04f8331048e202c1af892282871e240b681512d5e5a9402083bd0285056e13681eb0aa6592a0acc0110256) (ReplayFast.packedGroup 6 0xf1c03a803d026a001a05fc56b009e036c007814503a6064c02283ed0832063c03d92fb10023c04205805d0b7a0c7413c8f31147607243dd927702ca02fc7334165833a30a46c640bf83921ef440387bf017e358472e81358e7a36b205fc2391a4e0d9c6b7873d1ae5011606d856b03a6063c02e85bd1dfe426c05f8045026a059497e8f31096627bc454879a82cb15ac166407381b6044c007814503a65084039817b06c501ce06d94210156028c007805d0ad6013c0898025002215fcb738f7100ce01cc21683dd006e2aec34b875711c621042268b1480e70fbc01b8165073201cc75a4165a2c6238c42584431629044e2ed801081b7025c2b5804f2dce01be08982f30ae63a62027c04f0116046c24284cf28fe0174aac80da809f022c08d84851a62133ca4895a102d601bc0b38daf000a1d440d7947f00ba124c0b28009016a14b4109832f0156013a0b2c11b1ee105863ae93cf0671013610a829e8017002c0264081801602020adc00b05fd0006005800082b3002c404415580160af20a9c00b02a5011e005804682a3002c15f414f80160e6a04ec00b0139053600581ee8297002c11541438016064209fc00b0df904f6005852e8217002c085413b801612c209cc00b064d04ce0058570803b002c00e412f80160caa096c00b1c1d04a600588c08243002c749411f8016091208ec00b1d85000e00580028227002c6ce40fd8016134207bc00b138503d60058bba81e3002c4df40ed80160eda071c00b0b69037e0058b6681ab002c56f40cd80162f22065c00b14b5031e0058b888187002c58540c180162f0a05ec00b166d02ee0058a0c8173002c5ce40a580162a6a04fc1972575025e00580b915f201845248ac700462eb4052809f1742167c91288e311c24a3c44c87fd175200e4b21809713fe2e9453f93dd01f20c141af87410c523bdc9f98b6e814b02e457c80a5007227fa052c00b0149027e04f8b8e812f025c6f840b980162eb456380ed175102d600585b8816300ec1de89668153002c92740a780161652052cbad00462b1c3948061101e292447182d904ae1f8c06a82b2813f002c6f88ba911d235aa048c1030199021608d88bf10dd002e00580b080ff286416c89dc80fb16342c884bc80eb037c97e846e802702a405580b88017002c0094069808255dc11a405382fa05ec25f805280bb1764008405382120534214404d80a616f42dc8b89166e16245e48519009a452c76183b90af2042cb2a8b4e80a716f42dc8b89166e1624289804d018a14dc16983b91aa64becabb891d0aad01362de8b9d0b2a0c4a01bc013078a00ae0098ec315be2f240028a9b177658ecb2788d080334cc466440158e9a2e14505864d177d004e3b9801515f22b1c0098b6f024a56ec59385a3006e00643b4809080332b1c5b781252b762c9c2d1803711a600641ce93fb110204bc015812d00fe10041ef921d158e2dbc0928b270b4600dc1ce804d0ed23f3a026c5a30e9e0efc0cb876b11e6305474287031092135438484f4806f3e4490e93fb07be3f7c82581971d1900563b9801311a600545778aa3024a2c1c28c8019ab76013200ac7732b761dcc00a801311a60064026827b0af223ec7c785bf1f221da47bd8037073a2af2026cf8d243a4fec1ef8fdd208e065c744401991a6006402691250ed20f0c8a581a1208d01360cf81ab036a411c7ee95d31d11006608f88d304f600142bc8019006e2af4539839d1dba43941e48eca806f024428c8ada803309ec2bc88d30ed20f0c71540158ee6004c4698015171e2dac4998ac32eb62e3cadd85b31f2248749fd83df1fbe412c0cb8560802b004c00a80f115dd00563b9801500d201d409f8af8802b2b1c03a8ada80271dccadd8015002616bc24580852eaa37c402980bd0099004e00a8013006e006427c8a490276291200cc68500ba029403e8019041e1cb496386850f0e02d404f825d11e6298c36d8848814b2b0c0608aaa80bb184cadd80051b0649fc2be90a7041e04745514037802a017401b807d874e0c8a02ec4d30d0a13e45248a4518b628d41c18a25086a1a64bc684a310ee210442593172bce110c0dc934318521e7c60f401995ce2c9c591927d003100de03e80690d361a1405a809f11e6211445786b70d0618a401b845d04ba2bfa01bcb9503aa2c0a00cc25d03e9005600a8b270d661754009873307664da4b9580691be215fc5c78005003202ec53f85510e461c3c5d088d129710056add86b30baa004c3998685250615fc2d7807d08621a641d9811d000a120c00a803721ca0e74561403794f60c1c1d983c9022627f438b8037220240940cc805c802b5e3407b8018802700541d980130b5e122cbaa80bd2b7602140298df1009b1954573813916650056add835b002616bc042934b06ba5caca2d8df1261600541e6876103ce07a40d4854117ce10140264013814e2b0c053807d013e1a64034873309a61a1405d801315f213e49c6856f1096211444188af0b8e1adcb8680a48027027c342816303aa006400986af01ed030655181d5144902ee03e85d500322b1c05d978c814f01f4034835f014e175408e8005046229fcbc680bb0031029e034835f00fa027c342822d01fa00141188a1903aa298a04fc59d0b222e3a048c39d024a3dea042c579016216bc3804083888e159a040c2c11d86)))) (q (q (ReplayFast.packedGroup 6 0x2c5368a69109e2a5a00ec5931d6a0054471884b02424e3458a401599c2002a008c01508f9003e4558aec801b046cb7a400b800a035407a800d01ae002400580cd00720474385868900220d3c9a8811b1ee200743398265001e015c065835b12c20cec61181ed018218b44439642803b0014004800d01ae004400380f50d1203343858039023a002c14d825103da028c00e80c10c5a183c4488843230a02f200ec005053a046c7b8800901ae0d3c0eb82730a8e019c1e693770a5a054437f81f328fe0f540d74011800a03d434480cd0e160354391800b001a002406b80a506be003c14d81ed068a11dc06080f9275218a4a46400f800a0354006803901860c243a680cd004a025c00580f504aa099413380cb002225140608213017a0fbc35384310b22175c22c400b800a003c04a800a801f00e4006c0bb01aa009404b800f001a0054061811d0af20072006c005001e00340048029023a0234058847d02fa4ebca38812a8053003c05d800d004a025c06a95810af2030c00ec4a30171003e00280bb001a03d4066870b004a0354391868b001e007408d937700520214437833b0d96144c15081ed23920f740e6861101824a3c3169702803b03d405d800d001e033401280970116035406f811d00c202c4188883f08fa0e3406593b10252472405c815923ea15b4060801d0495003e0668025001e005408e400f86d20dac38580d50e46022c08d80b1018600a41e4800f2b36064a014c11b0162030c04580d528fe4de405c830b018d003e00285f90e461c2c1ad874d0612003c408868b0a260f240c9818d02ba11541cc80110e862344465928f117a11c42678d3107ba3ab499486290099003e43e927908e248a2006c00d018e03540528305029a03d405d868b0bf203341af8723005203f403080230196095c015820b06a21ffc05e89310172003c474814a8057001405280d5019a0d7c01480fd00c2032c1828023128a030407c872301764ea431493dd251e23447574029800a03540668723014a0d7c389830501761a2c2fc80f701e201c42ba893b0fee1fcc314863f0c5a1f6c3fc880d01820734105835506a2008c00880c300520a943a68259065203ac3ca8289050e077417283d1011253da006c14d01ea003406a80bb014a033403887f30ff200ac23080c2801b00dc05c80fd08d623a404b815b01be1454006403781aa1cbc0528713060a02ec2fc874b08f6531c37387f31006033403880fd0057008c3a0400b8016025a014c0a5018602ec07e9360804b001404a4019ae321f5200bc0230eb500561de803a8023008c08f4005800a0044030803680230014065869b002200e40154011800a004405c80cb0152074c05d80150052008c1e088f12e72054a00ac687000a030c0ea80bc80230014065869b015215dc1c6802a800b02a400b8047160e0e940089163000a238c4258b33021e23ca008c57f0b3e00445cc4005800a0a9413c8017008e2c1c1d289b513721a5c8b188e311be212c446921522ee00540038a97060e00645cc8163119a10ec1ba826304c22edc23f877d0fd62ccc37d934309ae0aa41714019802e011c5838005074a458c4718015000e2a5c18388e10ffa212c17480a9001e2ccc5c288f3088602bc1dd91ab041648fc56d4015800a09e40238697008a2cca002c017008e2c1c1d2869714161a1c12c80051732167c8b188e311be45dc00c4005808e282c3b08017160e0e9434b80a90022003c2bf8b8522c60bd439388e1152e1ff442f800516c611cc00a802500a100560238017160e02a4008857f001e0054599405195b62314092820b0955011e02886370a06011a028c017008e0e9491b88e3111a1bec58a4047802e1a5c05480512ee6238443e8047000a2bb4039918d15de003c02e40738c6e2bfa023c0a9002e01443ad977311c221f43fe88e310961c7453182ef15461d041af96692f162bbcb6e820b0c52003c09796bb2c22011c09640518afe167c0088af2808f2c541f78ddb1459007e2818afe802f011c0308023071a00e43b0923711c61f8c00b8a4513fa4f9459140178b3e008c01c80610ec248dc47186970d0a19dc0398005003e1b5c3878051002e332200fc005004600e40308761015216f400f923711c221f43fe88e3111a272c4f2890111fa27740a4846314361d0418286430c8201d200fc0050d0a008c01c80610ec248dc470887d11c6223438e801f093a093c66b807f06be289200fc005004600e40308761246e238443e87fd015216f43218641003e0b6403f82e1121e242c0918a2480eb02848f2401f807201843b086850e3a007a039c6850ec248dc4718697147a27d416c82ca80bb2c1c579861b15d901162f684310b4e1a14420884b111a113c22d86bb0166198201ec0d704ca46fc0484007807a011401c80070265011601c80dc807b001c04b8039014e03a42b794a5144d001e06d809501b6003c0a2856b009e074c02e80250226001c24b8072800f036c007856b009e074c0a28193031e01141f6807b25f6001c03a803d1e62406a03ac0070ad6013c06d800f028a074c0c9804507da10640c7807b25f62004205805d04f20d6c508803d1c6e47446cf8031010e0784806403d81b6003c0a281d307820762003c0db0ad6013c0e9818f001e05140c9804507da01ec97d8f0100ba16f418e80bf0782) (q (ReplayFast.packedGroup 6 0xf341f28546800f001401d800d001e051406b8009069e4d44003809700fa00741e68961005e0dec1d4857d1561007600280d7001e0f2403580990006016400bc17f2731004600280d703820a5414793d4801b0014004800d079a003c9fd801100560002008c005001200341e6800f018a4fec0e1815d021605e4ae98131002248ac9bb839101fa06f41984011801e03149fd809700fa09ec748912f036a3e52006c00f0792005c008853705a63c7c97d800c8023004400783c90037005c06992fb0cf1005ea608040802300141e4800f0006025c7778009062a15ac007800b009a2c6458a805f05060a0447188412309003e008800f012e005c030802311d205b42f8857f002a238c470884b10fa033c005809704321c749c681de802f00140078009012e007400b8579003e006c249826d004208f4b0695d300561702010c005003e003c00b857900361614ab392030cd60094008875107860084161821705f63274077888b010500861de83c32ace00840c980c92842018c0a7402182f6222c084401f801e005c2bc80252b4200841e1801e8043001400780172b4219ac00e8103001219f42bc848b0ea208f4a10804f0042062c9d88652803f063c0c694212ae24ec41b1401b800a005c00f852d042213bc00795670abe059c0b5801d0af20a94008801b09161d4400480e70ede09b40af8227004e0f0c1de802d02f61b6426080f313de1e6c0fb803f29c6252c1cf82e5026e19443f5402d800a003c00e80170af20044004819328420a34086814e804f0014007855f0ea200740b58017003e14b4108816709de0044073876f04da0404245800901fe08f200fc005001e157c0b3816b003a00443a88009004e09b40af8227043a007c63a823c803f0f0c00f4027800a009400b800f0af200740b580270abe059c152801100361d44004802f0cd2081c0168175276200fc093803700f601e4b4282230c9e0f3451d82370732007c08282c3044e0c0412a8035048e050c0218b02806b00140ba800904a62eac01a9308808703f48b384311629007e00780170af200940088097008a2d0c1238143160618b400f4037800a003c00b93b102ea045c0128579003a05ac01382a50022122c004809725f63c74022805b151e091c0a18043006e0ef40ec4037800a004400d8a3b006e24f49844037800a002411482371b36041c0ed82cc805b009400b800f0af205ac01382bb0281009e056817b00ee49a40a04017804a0044322800b002e025c58a804d00a2163c32b8b06804b0094076800501ae00440078751001206bc9cc93d52842009a012c00505460076005801d012d0046002800f012e002c0088039004a0a8c00e4025800a00e43a883bd01da25840164011804a002c0238011006e014604b8f33109e2c52010d2cf004215a2027c09b039e0b1c0684011800a0024a3893af002202340954037812e164c0378aa1009e238c472884b0f0a2c5401b86a300b9013e04b859319c1011e005800f02da05740128037812e164c7998b15009a011c00b884f11be2c1c4f58ada804b002c007809711d215e40aa811b28fe013c0b595670b262c540268047003e1a8c2f688e30bf25e0402880371459006e005800f004a0184011838d02da17c42b5857f2646005400d88e3021e4b845994025804a015c3878b15012e164c29086a3106e10c449288e30822525a02bc025012e2c1c2c983a5002a238c46f884b22ee5db45058025063a001406b8097001e1d440048b3304b610c41f08a57015e06bc9ea8027868a154a012c00f004a23a40138155029d009e007802511d2053c002800f02d6025c01285930af2046ca3f804f0a2614b4ab3802709de084402881c3027e00dc2e6824d02ae45ec0b0405183262cfca0a95fb00f207641de886e806f046c1e495d300a20cea013c11b0af2071a012c037004e0092016c539035d009e007816d004e025a012c037012e009401d802780de005c7998b15002a146cb8f40258816025c02b8025000a0f0c01393af09f602343758362804f0014007840b0ea2025c03780ed005a009c21f827107d2057c11380671dfe1cd43a2824c805b003c04b806f077a25842058065005a10f403383ed03f1019e04b8f330a360202032c3bd12c2022c1e1800f08161d4423483e910e600bc4a4849b09b2132c08a81fb0bde26bc32780d31dfd015e1de800f09165d542f891db07521914234887312c22524a258f1a80371c7404b85210035003e007800a80a3001400483c30559003e002800f012e164c00b801511c21ff443e80570e5201445cc8b47025a018401d8a45077a560453d8231011e59a4032978a80a3005c04b859300ce014458a8061007228d407d89ec80cf025c2b786a3012e164c00b801511ca1e1446f921511c6212c596805d813e083202bc0970b26005c00a88e310962b0c555805102e22a8c030938d144901462b78096801f025c2c98017002a237c90a800f00a22b0a007c005001e00e403080970b26005c00a88e110fa1ca402b8b99148a27f43688d3f0c5208c40089493039a2e5446b8b2280af025c2c98017002a237c90a805188ea251a007c0970b26005c00a88df242a1254007812c803f002c00f8bb6809b0b24005404780161a8ca829770801f5e3400740459cde025a01bc593012d00ae00b800a805315e402782b4804b) (ReplayFast.packedGroup 4 0x4c008800d0732064c2bc9111001e025c01980fd0e2e39541c84013800a0044007813d001a00041de83c3020a041c0098015031248740498055002e03641618d1b18c20cc40928390802f001400480ef0ace5a8c4138ddd1016105408c4013800a0f7408381050022003c09e800d00020ef41e18399001200540c981890bce15ac2bc84b7243a004c2f480550062005c06c82c32e32339c67d8d1b187e0384123814305020c842fe4017852201b200ac005042e505451f8bfa80230014006800101ae00e407693d50022051c01e82048027112c41d88db0029004600280d7000200e40768013273100360028001077a0f0c007800901162584ac0811b26ee0cec01486ff0df200340a281510206004406b81af2732172405580e48023001408181110f12472400c400d801e00a40714007801e02d2000c00f016a00140078009007600340038011079a4fec00b811f000205e40ba817706f6574c3ef822504d60b6c09885f302ce012200bc0050545004600280070076003406b800f0792530403580991e3e5a1498f80170005001e002800f00120044003801b0799001e00780c5000d0046002803b001a035c004834f000e00140078009018a0b4c03483cd002202da003c00500760034007814501ae00241a78007023604e400e8f7110e6))) (q (ReplayFast.packedGroup 2 0xef41e1800f001215ac5c8817d098a061c0258d5b067a230c14b800506fe04642098fd88023003caca83c300062c246788053021250543c4400d812e003c09e800d0022004c01980fd048e0cc41c885191bfa053a009c0150026004404b800f027a00041e18eef20564e04a0a95f6802b003c09e80010786) (q (ReplayFast.packedGroup 1 0x2c001800f012e04ec76d899f1629000e003800500020ef41e1800f027a003408b959505f20024001801105a62c2402984f303ca1e22004c00500aa) (ReplayFast.packedGroup 0 0xa025400380030002003c1e1809d02521ce405a85f0800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36885 : (runProg 6 (evenMask 217) (s36885,get4 s36885 0) p36885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h40 h62 h64 h78 h91 h94 h96 h102 h103 h114 h124 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36885 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7420,(R u1 Z8 1)⟩,⟨Z911,(R (R (R Z5181 u62 62) u114 114) u126 126),Z911,Z911⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6908,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3760,Z7558,(R u68 Z173 68)⟩,⟨Z1090,(R Z5403 u114 114),Z1090,Z1090⟩,⟨Z2105,Z6286,Z2105,Z2105⟩,⟨Z2753,(R Z7010 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z436,(R (R Z4183 u62 62) u126 126),(R (R Z7735 u40 40) u94 94),Z436⟩,⟨Z1231,(R Z5576 u114 114),Z1231,Z1231⟩,⟨Z2233,(R Z6534 u94 94),Z2233,Z2233⟩,⟨(R u121 Z2942 121),(R Z7146 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4646,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1485,(R Z5811 u124 124),Z1485,Z1485⟩,⟨Z2402,Z6745,Z2402,Z2402⟩,⟨Z3331,Z7262,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3603,Z7442,(R u65 Z27 65)⟩,⟨Z966,(R Z5215 u91 91),Z966,Z966⟩,⟨(R u68 Z1857 68),Z6094,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z6927,Z2661,Z2661⟩⟩,⟨⟨Z225,Z3799,(R Z7606 u40 40),Z225⟩,⟨(R Z1127 u94 94),(R (R Z5428 u91 91) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2149,Z6350,Z2149,Z2149⟩,⟨(R u53 Z2819 53),Z7044,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4308 u62 62) u126 126),Z7779,(R u15 Z499 15)⟩,⟨Z1300,(R Z5725 u103 103),Z1300,Z1300⟩,⟨Z2259,Z6570,Z2259,Z2259⟩,⟨(R u57 Z3002 57),Z7184,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4700 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1567 15),(R (R (R Z5841 u62 62) u114 114) u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2418,Z6789,Z2418,Z2418⟩,⟨Z3412,(R Z7297 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7468 u40 40),Z88⟩,⟨(R u68 Z1002 68),(R (R Z5283 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6162,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2683,(R Z6949 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z335 4),Z3839,Z7656,(R u4 Z335 4)⟩,⟨Z1165,(R (R Z5485 u91 91) u124 124),Z1165,Z1165⟩,⟨Z2178,(R Z6410 u94 94),Z2178,Z2178⟩,⟨(R u128 Z2894 128),Z7080,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4416 u62 62) u126 126),Z7812,(R u4 Z563 4)⟩,⟨Z1338,(R (R Z5759 u62 62) u126 126),Z1338,Z1338⟩,⟨(R Z2294 u124 124),Z6646,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3074 u64 64),Z7206,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4730 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5867 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2458,(R Z6829 u94 94),Z2458,Z2458⟩,⟨Z3483,Z7344,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,(R Z7512 u94 94),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R Z5334 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2073,Z6224,Z2073,Z2073⟩,⟨(R u53 Z2732 53),Z6979,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3883,(R Z7694 u94 94),Z387⟩,⟨Z1198,(R Z5532 u103 103),Z1198,Z1198⟩,⟨Z2210,Z6474,Z2210,Z2210⟩,⟨(R u57 Z2926 57),Z7116,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4582 u62 62) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1404,(R (R Z5784 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2342,Z6713,Z2342,Z2342⟩,⟨(R u128 Z3243 128),Z7234,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5095 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1729 38),(R Z5989 u94 94),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2491,Z6875,Z2491,Z2491⟩,⟨Z3539,(R Z7386 u40 40),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,Z7425,(R u1 Z12 1)⟩,⟨(R Z916 u114 114),(R (R Z5188 u62 62) u126 126),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1817 u103 103),Z6058,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z6912,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z180 1),Z3775,Z7575,(R u1 Z180 1)⟩,⟨Z1101,(R Z5407 u114 114),Z1101,Z1101⟩,⟨(R u121 Z2119 121),Z6306,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z7022 u40 40),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨Z464,Z4228,(R Z7745 u94 94),Z464⟩,⟨(R u57 Z1248 57),(R Z5585 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,(R Z6542 u94 94),Z2237,Z2237⟩,⟨Z2946,(R Z7161 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4660,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z5816 u62 62) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2406,Z6751,Z2406,Z2406⟩,⟨Z3341,(R Z7272 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7449 u94 94),(R u65 Z31 65)⟩,⟨Z970,Z5228,Z970,Z970⟩,⟨(R u68 Z1863 68),Z6118,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6932,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z262 78),Z3808,(R Z7620 u40 40),(R u78 Z262 78)⟩,⟨Z1134,(R (R Z5455 u91 91) u103 103),Z1134,Z1134⟩,⟨Z2161,(R Z6362 u94 94),Z2161,Z2161⟩,⟨(R u117 Z2833 117),(R Z7062 u40 40),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4316 u91 91),(R Z7784 u40 40),(R (R Z540 u79 79) u91 91)⟩,⟨Z1310,(R Z5737 u103 103),Z1310,Z1310⟩,⟨Z2269,Z6582,Z2269,Z2269⟩,⟨(R u57 Z3012 57),Z7190,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4706,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1571,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1571,Z1571⟩,⟨Z2428,(R Z6796 u94 94),Z2428,Z2428⟩,⟨Z3418,Z7302,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,(R Z7475 u40 40),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5296 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6182,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6957,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R Z7673 u40 40),(R u4 Z346 4)⟩,⟨Z1175,(R Z5493 u91 91),Z1175,Z1175⟩,⟨Z2184,(R Z6426 u40 40),Z2184,Z2184⟩,⟨(R u128 Z2900 128),(R Z7089 u40 40),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4546 u62 62) u103 103) u126 126),(R Z7833 u40 40),(R u68 Z577 68)⟩,⟨Z1346,(R Z5768 u114 114),Z1346,Z1346⟩,⟨Z2313,(R Z6661 u40 40),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7217 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5058 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2477 u64 64),Z6837,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3493,(R Z7353 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,Z7517,(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6238,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2738 117),Z6989,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3966 u62 62) u126 126),Z7703,(R u1 Z396 1)⟩,⟨(R u96 Z1210 96),(R Z5541 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2216,Z6486,Z2216,Z2216⟩,⟨(R u121 Z2930 121),Z7123,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4596,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1431 96),Z5789,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨(R u128 Z3247 128),Z7239,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5113 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u114 114),Z6002,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2495,(R Z6891 u94 94),Z2495,Z2495⟩,⟨Z3546,Z7398,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7430,(R u1 Z18 1)⟩,⟨Z938,Z5194,Z938,Z938⟩,⟨(R u4 Z1828 4),Z6070,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6917,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3782,Z7586,(R u65 Z206 65)⟩,⟨Z1114,Z5411,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),Z7028,(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4248 u62 62) u126 126),(R (R Z7756 u40 40) u94 94),(R u78 Z473 78)⟩,⟨(R u121 Z1268 121),(R (R Z5714 u103 103) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,(R Z6550 u94 94),Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z7176,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4672,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1505,Z5822,Z1505,Z1505⟩,⟨(R u15 Z2410 15),Z6761,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3355,(R Z7280 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,Z7456,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5261 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z6130 u94 94),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2671,(R Z6936 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z290 15),Z3827,(R Z7637 u40 40),(R u15 Z290 15)⟩,⟨Z1151,(R Z5466 u91 91),Z1151,Z1151⟩,⟨Z2166,(R Z6378 u40 40),Z2166,Z2166⟩,⟨(R u117 Z2845 117),Z7069,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,(R (R (R Z4362 u62 62) u91 91) u126 126),Z7789,Z546⟩,⟨Z1317,(R (R (R Z5748 u62 62) u103 103) u126 126),Z1317,Z1317⟩,⟨Z2275,Z6610,Z2275,Z2275⟩,⟨(R u121 Z3036 121),Z7194,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4715 u62 62) u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1583 96),(R (R Z5854 u114 114) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2448 u103 103),Z6803,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3462,Z7317,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3707,Z7481,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5305 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1949 38),(R Z6194 u94 94),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2717 u124 124),Z6967,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3862,Z7678,(R u68 Z366 68)⟩,⟨Z1179,(R (R Z5500 u91 91) u124 124),Z1179,Z1179⟩,⟨Z2188,Z6450,Z2188,Z2188⟩,⟨Z2904,Z7096,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z586 68),Z4556,(R Z7838 u40 40),(R u68 Z586 68)⟩,⟨Z1363,(R Z5774 u114 114),Z1363,Z1363⟩,⟨Z2320,Z6674,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7221 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z799 78),Z5078,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1668 1),Z5958,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2481,(R Z6850 u40 40),Z2481,Z2481⟩,⟨Z3501,Z7365,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,(R Z7522 u94 94),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z5386,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,(R Z6254 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2744 117),(R Z6997 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4135,(R Z7712 u40 40),(R u65 Z418 65)⟩,⟨(R u96 Z1216 96),Z5558,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R Z7128 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,(R (R Z4616 u62 62) u126 126),Z645,Z645⟩,⟨Z1450,Z5801,Z1450,Z1450⟩,⟨(R u38 Z2353 38),Z6728,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7246,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z885,Z5150,Z885,Z885⟩,⟨Z1776,Z6018,Z1776,Z1776⟩,⟨(R u128 Z2499 128),Z6899,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3559,Z7402,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,Z7435,(R u65 Z23 65)⟩,⟨Z943,(R (R Z5206 u62 62) u126 126),Z943,Z943⟩,⟨(R u68 Z1848 68),Z6082,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6923,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3789,(R Z7599 u40 40),(R u65 Z213 65)⟩,⟨(R Z1123 u94 94),(R Z5416 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2138,Z6334,Z2138,Z2138⟩,⟨(R u53 Z2809 53),Z7038,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z482,Z4275,(R Z7763 u94 94),Z482⟩,⟨(R u121 Z1280 121),(R Z5718 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6558 u94 94),Z2248,Z2248⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),Z7180,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4677 u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1553,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1553,Z1553⟩,⟨(R u15 Z2414 15),Z6781,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3375,Z7287,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,Z7461,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z5268,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z6146 u40 40),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2678,Z6941,Z2678,Z2678⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3831,(R (R Z7646 u40 40) u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨Z1158,(R Z5476 u91 91),Z1158,Z1158⟩,⟨Z2174,Z6394,Z2174,Z2174⟩,⟨(R Z2881 u64 64),Z7074,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4368 u91 91),(R Z7803 u40 40),(R u4 Z555 4)⟩,⟨Z1330,Z5753,Z1330,Z1330⟩,⟨Z2290,(R Z6630 u40 40),Z2290,Z2290⟩,⟨Z3060,Z7199,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z4723 u62 62) u124 124) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1637 96),(R (R Z5861 u114 114) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6816,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3469,Z7330,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3713,Z7501,(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),(R Z5311 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u40 40),(R Z6212 u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2726 53),Z6973,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R Z7689 u94 94),(R u68 Z373 68)⟩,⟨Z1186,(R Z5505 u91 91),Z1186,Z1186⟩,⟨Z2194,Z6466,Z2194,Z2194⟩,⟨(R u57 Z2917 57),Z7105,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4572,Z7849,(R u68 Z592 68)⟩,⟨Z1367,Z5779,Z1367,Z1367⟩,⟨Z2325,Z6690,Z2325,Z2325⟩,⟨(R Z3233 u64 64),Z7227,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z5084,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5974,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2486 128),Z6861,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3530,Z7374,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3739,(R Z7533 u40 40),(R u68 Z169 68)⟩,⟨Z1076,(R Z5394 u124 124),Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z6274,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2749 117),Z7004,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4171,(R Z7721 u40 40),(R u65 Z427 65)⟩,⟨(R u96 Z1222 96),(R (R Z5570 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2226,Z6518,Z2226,Z2226⟩,⟨(R u121 Z2938 121),(R Z7135 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4624,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1471,(R (R (R Z5805 u62 62) u114 114) u126 126),Z1471,Z1471⟩,⟨(R u78 Z2381 78),Z6737,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3317,(R Z7255 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z891,(R Z5162 u124 124),Z891,Z891⟩,⟨Z1793,Z6038,Z1793,Z1793⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6904,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7421,(R u1 Z9 1)⟩,⟨(R Z913 u114 114),Z5183,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1814 u103 103),Z6050,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6909,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3761,Z7562,(R u68 Z174 68)⟩,⟨Z1091,(R Z5404 u114 114),Z1091,Z1091⟩,⟨(R u121 Z2112 121),Z6294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2754 53),Z7013,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z4186,(R Z7737 u94 94),Z440⟩,⟨Z1235,(R (R Z5579 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2234,(R Z6537 u94 94),Z2234,Z2234⟩,⟨(R u121 Z2943 121),(R Z7152 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4648,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1487,(R (R Z5812 u62 62) u126 126),Z1487,Z1487⟩,⟨Z2403,Z6746,Z2403,Z2403⟩,⟨Z3335,Z7263,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3604,(R Z7444 u94 94),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R Z5219 u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z6102,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6928,Z2662,Z2662⟩⟩,⟨⟨Z228,Z3801,Z7615,Z228⟩,⟨(R Z1128 u94 94),(R (R (R Z5429 u62 62) u91 91) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨(R u53 Z2820 53),(R Z7047 u40 40),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z505 15),Z4309,Z7780,(R u15 Z505 15)⟩,⟨Z1302,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1302,Z1302⟩,⟨Z2261,(R Z6578 u40 40),Z2261,Z2261⟩,⟨(R u57 Z3003 57),Z7185,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4701 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,(R Z5842 u114 114),Z1568,Z1568⟩,⟨(R u15 Z2419 15),Z6790,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3413,Z7298,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,Z7469,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z5285,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1931 38),Z6170,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2684,Z6950,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z339 4),Z3840,Z7657,(R u4 Z339 4)⟩,⟨Z1169,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1169,Z1169⟩,⟨Z2179,Z6414,Z2179,Z2179⟩,⟨(R u128 Z2896 128),Z7084,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4418,(R Z7818 u40 40),(R u4 Z564 4)⟩,⟨(R Z1339 u94 94),Z5760,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,(R Z6654 u40 40),Z2295,Z2295⟩,⟨(R Z3075 u64 64),(R Z7209 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4731 u62 62) u126 126),Z758,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5868 u62 62) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2461,Z6831,Z2461,Z2461⟩,⟨Z3488,(R Z7347 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,Z7513,(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z5338 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2076,Z6226,Z2076,Z2076⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7695 u94 94),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R Z5533 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,Z6478,Z2212,Z2212⟩,⟨(R u57 Z2927 57),Z7119,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4584 u62 62) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1415 u32 32),(R (R (R Z5786 u62 62) u124 124) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2344,Z6714,Z2344,Z2344⟩,⟨(R u128 Z3244 128),Z7235,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5097 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,(R Z5990 u94 94),Z1736,Z1736⟩,⟨(R u128 Z2492 128),Z6878,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3540,Z7389,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3586,Z7426,(R u1 Z13 1)⟩,⟨Z917,(R (R (R Z5190 u62 62) u124 124) u126 126),Z917,Z917⟩,⟨Z1818,(R Z6061 u94 94),Z1818,Z1818⟩,⟨Z2576,Z6913,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z181 1),Z3776,Z7576,(R u1 Z181 1)⟩,⟨Z1103,Z5408,Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z6309 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2760 53),(R Z7023 u40 40),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4245 u62 62) u126 126),(R (R Z7748 u40 40) u94 94),(R Z465 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z5586 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2238,(R (R Z6545 u40 40) u94 94),Z2238,Z2238⟩,⟨(R u57 Z2948 57),Z7167,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4662 u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1497 u94 94),(R Z5817 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2407,Z6752,Z2407,Z2407⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7450 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z5231,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6122,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6933,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z268 78),Z3809,(R Z7621 u40 40),(R u78 Z268 78)⟩,⟨Z1135,(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),Z1135,Z1135⟩,⟨Z2162,Z6366,Z2162,Z2162⟩,⟨(R u117 Z2834 117),Z7065,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4344 u91 91),(R Z7785 u40 40),(R Z543 u91 91)⟩,⟨Z1311,(R (R Z5738 u103 103) u114 114),Z1311,Z1311⟩,⟨Z2270,Z6594,Z2270,Z2270⟩,⟨(R u57 Z3013 57),Z7191,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4708,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1572 15),(R Z5851 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2430,Z6797,Z2430,Z2430⟩,⟨Z3420,Z7303,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R Z7476 u40 40),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z5297,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6186,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6962,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3859,(R Z7674 u40 40),(R u4 Z351 4)⟩,⟨Z1176,(R (R Z5494 u91 91) u114 114),Z1176,Z1176⟩,⟨Z2185,Z6430,Z2185,Z2185⟩,⟨Z2901,Z7091,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4547 u62 62) u103 103) u126 126),(R Z7834 u40 40),(R u68 Z580 68)⟩,⟨Z1347,Z5769,Z1347,Z1347⟩,⟨Z2316,(R Z6662 u40 40),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7218,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5071 u62 62) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5914 u94 94),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6839 u94 94),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3495,(R (R Z7356 u40 40) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,Z7518,(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z5376 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6242,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2740 117),Z6990,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4126,(R Z7706 u40 40),(R u1 Z398 1)⟩,⟨Z1212,Z5544,Z1212,Z1212⟩,⟨Z2219,(R Z6493 u94 94),Z2219,Z2219⟩,⟨(R u121 Z2931 121),Z7124,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4600 u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1432 96),(R (R Z5794 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2348,Z6722,Z2348,Z2348⟩,⟨Z3256,(R Z7242 u40 40),Z3256,Z3256⟩⟩,⟨⟨Z859,Z5114,Z859,Z859⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6006 u40 40),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u128 Z2496 128),Z6892,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3547,Z7399,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7431,(R u65 Z20 65)⟩,⟨Z940,(R Z5202 u114 114),Z940,Z940⟩,⟨(R u4 Z1833 4),Z6074,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6919,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3784,(R Z7593 u94 94),(R u65 Z207 65)⟩,⟨Z1115,(R Z5412 u124 124),Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2806,Z7029,Z2806,Z2806⟩⟩,⟨⟨Z476,Z4250,(R (R Z7757 u40 40) u94 94),Z476⟩,⟨(R u121 Z1270 121),(R (R (R Z5715 u62 62) u103 103) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6553 u94 94),Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7177,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4674 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5826 u62 62) u114 114) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u15 Z2411 15),Z6764,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3357,(R Z7281 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,Z7457,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5263 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 (R u38 Z1877 38) 53),Z6134,(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨Z2672,Z6937,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z296 15),Z3828,Z7640,(R u15 Z296 15)⟩,⟨Z1153,(R Z5468 u91 91),Z1153,Z1153⟩,⟨Z2167,Z6382,Z2167,Z2167⟩,⟨(R u117 Z2847 117),Z7071,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4363 u62 62) u91 91) u126 126),Z7791,(R u4 Z548 4)⟩,⟨Z1322,(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),Z1322,Z1322⟩,⟨Z2279,Z6614,Z2279,Z2279⟩,⟨(R u121 Z3037 121),(R Z7196 u40 40),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4716 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1588 96),(R (R (R Z5855 u62 62) u114 114) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6809,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3463,Z7320,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3708,Z7483,(R u4 Z143 4)⟩,⟨Z1018,Z5306,Z1018,Z1018⟩,⟨(R (R u38 Z1950 38) u40 40),Z6202,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6968,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3863,Z7679,(R u68 Z367 68)⟩,⟨Z1180,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1180,Z1180⟩,⟨Z2189,(R Z6453 u94 94),Z2189,Z2189⟩,⟨(R u128 Z2905 128),Z7098,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4563,(R Z7840 u40 40),(R u68 Z587 68)⟩,⟨Z1364,(R Z5775 u114 114),Z1364,Z1364⟩,⟨Z2321,Z6677,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7222,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5080,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2483 128),Z6853,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3505,Z7366,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R (R Z7525 u40 40) u94 94),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5388 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2086 57),Z6258,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2745 117),(R Z6998 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4158,(R Z7718 u40 40),(R u65 Z421 65)⟩,⟨(R u96 Z1217 96),(R (R Z5564 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2223,Z6506,Z2223,Z2223⟩,⟨(R u121 Z2935 121),(R (R Z7131 u40 40) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4618,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1455,(R Z5802 u114 114),Z1455,Z1455⟩,⟨(R u38 Z2359 38),Z6729,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7248 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z887,(R Z5154 u124 124),Z887,Z887⟩,⟨Z1777,Z6022,Z1777,Z1777⟩,⟨(R u128 Z2500 128),Z6901,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3563,(R Z7405 u40 40),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,(R Z7438 u40 40),(R u65 Z24 65)⟩,⟨Z944,Z5207,Z944,Z944⟩,⟨(R u68 Z1851 68),Z6086,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z6924,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3791,Z7601,(R u65 Z214 65)⟩,⟨(R Z1124 u94 94),(R (R Z5417 u62 62) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2140,Z6338,Z2140,Z2140⟩,⟨(R u53 Z2810 53),Z7040,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4283,(R Z7766 u94 94),(R u78 Z485 78)⟩,⟨(R Z1282 u91 91),(R (R Z5722 u103 103) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2253,(R Z6560 u94 94),Z2253,Z2253⟩,⟨Z2999,Z7181,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4685 u62 62) u114 114) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1564,(R Z5836 u124 124),Z1564,Z1564⟩,⟨Z2415,Z6782,Z2415,Z2415⟩,⟨Z3376,Z7290,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R Z7462 u40 40),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z5274 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z6150,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2679,Z6942,Z2679,Z2679⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3833,(R Z7648 u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨Z1160,(R (R Z5478 u91 91) u124 124),Z1160,Z1160⟩,⟨Z2175,Z6402,Z2175,Z2175⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7076 u40 40),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4410 u124 124),(R Z7805 u40 40),(R u4 Z557 4)⟩,⟨(R Z1335 u94 94),Z5754,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2291 u124 124),Z6634,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3068,Z7200,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1638 96),(R (R (R Z5862 u62 62) u114 114) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6820,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3470,Z7334,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,Z7503,(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),(R (R Z5312 u62 62) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2001 u40 40),Z6214,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2728 53),(R Z6976 u40 40),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R (R Z7691 u40 40) u94 94),(R u68 Z378 68)⟩,⟨Z1189,(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),Z1189,Z1189⟩,⟨Z2196,(R Z6469 u40 40),Z2196,Z2196⟩,⟨(R u57 Z2920 57),Z7109,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z595,(R Z4579 u124 124),Z595,Z595⟩,⟨Z1394,(R Z5780 u124 124),Z1394,Z1394⟩,⟨Z2330,Z6692,Z2330,Z2330⟩,⟨(R Z3234 u64 64),(R Z7228 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5085 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5978,Z1706,Z1706⟩,⟨(R u128 Z2488 128),(R Z6869 u40 40),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3531,(R Z7377 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3741,(R Z7540 u40 40),(R u68 Z170 68)⟩,⟨Z1082,(R (R Z5395 u62 62) u126 126),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6278,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2750 117),Z7005,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4172,Z7723,(R u65 Z428 65)⟩,⟨(R u96 Z1223 96),Z5571,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2228,Z6524,Z2228,Z2228⟩,⟨(R u121 Z2939 121),(R Z7139 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4632,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1472,Z5807,Z1472,Z1472⟩,⟨(R u78 Z2387 78),(R Z6738 u94 94),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3319,(R Z7259 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z892,(R (R Z5163 u62 62) u126 126),Z892,Z892⟩,⟨Z1794,Z6040,Z1794,Z1794⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6905,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,Z7416,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3581,Z7423,(R u1 Z10 1)⟩,⟨(R Z914 u114 114),(R Z5184 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1815,Z6053,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6910,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z175,Z3762,Z7567,Z175⟩,⟨Z1093,(R (R Z5405 u114 114) u124 124),Z1093,Z1093⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z7016 u40 40),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4188,(R Z7738 u94 94),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5582 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R Z6538 u94 94),Z2235,Z2235⟩,⟨(R u121 Z2944 121),(R Z7158 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4652 u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1490,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1490,Z1490⟩,⟨Z2404,Z6748,Z2404,Z2404⟩,⟨Z3337,(R Z7266 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7447 u40 40) u94 94),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5220 u62 62) u91 91) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z6110,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6929,Z2663,Z2663⟩⟩,⟨⟨(R u38 Z244 38),Z3803,(R Z7618 u40 40),(R u38 Z244 38)⟩,⟨Z1129,(R Z5430 u91 91),Z1129,Z1129⟩,⟨Z2154,Z6358,Z2154,Z2154⟩,⟨(R u53 Z2821 53),Z7050,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4310,(R Z7782 u40 40),(R u15 Z512 15)⟩,⟨Z1305,(R Z5731 u103 103),Z1305,Z1305⟩,⟨Z2264,(R Z6580 u40 40),Z2264,Z2264⟩,⟨(R u57 Z3010 57),Z7186,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4702 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1569 15),(R (R Z5845 u62 62) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2420 15),Z6791,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3415,Z7299,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,Z7472,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5290 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1941 38),Z6174,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2690,(R Z6953 u40 40),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R Z7661 u40 40),(R u4 Z340 4)⟩,⟨Z1172,(R Z5489 u91 91),Z1172,Z1172⟩,⟨Z2180,Z6418,Z2180,Z2180⟩,⟨Z2897,Z7086,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),(R Z4524 u103 103),(R Z7819 u40 40),(R u4 Z566 4)⟩,⟨(R Z1340 u94 94),(R Z5765 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2299,(R Z6658 u40 40),Z2299,Z2299⟩,⟨(R Z3077 u64 64),Z7212,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4732 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1649 96),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2467,(R Z6833 u40 40),Z2467,Z2467⟩,⟨Z3489,Z7350,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3724,Z7514,(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),Z5339,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6234,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2736 53),Z6983,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R Z7699 u40 40),(R u1 Z392 1)⟩,⟨(R Z1207 u32 32),(R Z5535 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2214,Z6482,Z2214,Z2214⟩,⟨(R u57 Z2928 57),Z7120,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4586,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1419 u32 32),(R Z5787 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2345,Z6716,Z2345,Z2345⟩,⟨(R u128 Z3245 128),Z7236,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z5994,Z1740,Z1740⟩,⟨Z2493,Z6884,Z2493,Z2493⟩,⟨Z3542,Z7392,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z7428 u40 40),(R u1 Z15 1)⟩,⟨Z928,(R (R Z5192 u62 62) u126 126),Z928,Z928⟩,⟨(R u4 Z1822 4),(R Z6062 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,Z6914,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R Z7582 u40 40),(R u1 Z186 1)⟩,⟨Z1105,(R Z5409 u124 124),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z6310 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R Z7024 u40 40),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4246 u62 62) u126 126),(R (R Z7754 u40 40) u94 94),(R Z466 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5708 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,(R (R Z6546 u40 40) u94 94),Z2239,Z2239⟩,⟨(R u57 Z2949 57),Z7168,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4666 u62 62) u126 126),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5818,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2408 15),(R Z6758 u40 40),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3352,(R Z7278 u40 40),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R Z7451 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5233 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,Z6126,Z1865,Z1865⟩,⟨Z2668,Z6934,Z2668,Z2668⟩⟩,⟨⟨(R Z277 u102 102),Z3823,Z7627,(R Z277 u102 102)⟩,⟨Z1137,(R (R Z5463 u91 91) u103 103),Z1137,Z1137⟩,⟨Z2163,Z6370,Z2163,Z2163⟩,⟨(R u117 Z2836 117),Z7066,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4358 u91 91) u124 124),Z7787,(R (R Z544 u79 79) u91 91)⟩,⟨Z1312,(R (R (R (R Z5741 u62 62) u103 103) u114 114) u126 126),Z1312,Z1312⟩,⟨Z2272,Z6602,Z2272,Z2272⟩,⟨(R u57 Z3014 57),(R Z7192 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4713 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1573 15),(R (R Z5852 u62 62) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2433,Z6798,Z2433,Z2433⟩,⟨Z3422,Z7304,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,(R Z7477 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5301 u62 62) u114 114) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6190,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R Z2715 u114 114),Z6964,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3860,(R Z7675 u40 40),(R u68 Z361 68)⟩,⟨Z1177,(R (R (R (R Z5497 u62 62) u91 91) u114 114) u126 126),Z1177,Z1177⟩,⟨Z2186,Z6434,Z2186,Z2186⟩,⟨(R u128 Z2902 128),Z7092,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4548 u62 62) u103 103) u126 126),(R Z7835 u40 40),(R u68 Z581 68)⟩,⟨Z1349,(R (R Z5772 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2318,(R Z6664 u40 40),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7219,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z797 78),Z5074,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5923,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z6842 u40 40) u94 94),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3498,(R Z7359 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,Z7519,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5380 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2081 u103 103),Z6250,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6992 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4127,Z7707,(R u1 Z405 1)⟩,⟨(R u96 Z1213 96),(R (R Z5549 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,(R Z6494 u94 94),Z2220,Z2220⟩,⟨(R u121 Z2932 121),Z7125,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4604,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5795,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2349,(R Z6725 u40 40),Z2349,Z2349⟩,⟨Z3263,Z7243,Z3263,Z3263⟩⟩,⟨⟨Z864,(R (R (R Z5146 u62 62) u103 103) u126 126),Z864,Z864⟩,⟨(R (R Z1764 u102 102) u114 114),Z6010,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u128 Z2497 128),(R Z6895 u40 40),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3548,Z7400,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7432,(R u65 Z21 65)⟩,⟨Z941,Z5203,Z941,Z941⟩,⟨(R u4 Z1834 4),(R Z6077 u40 40),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6920,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3786,(R Z7594 u94 94),(R u65 Z208 65)⟩,⟨Z1118,(R (R Z5413 u62 62) u126 126),Z1118,Z1118⟩,⟨Z2136,(R Z6326 u40 40),Z2136,Z2136⟩,⟨(R u53 Z2807 53),Z7031,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4252,(R Z7759 u94 94),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),(R Z5716 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,(R Z6554 u94 94),Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R Z7178 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4675 u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5830 u62 62) u126 126),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2412,Z6776,Z2412,Z2412⟩,⟨Z3359,Z7284,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3644,Z7458,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5266 u62 62) u103 103) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6138,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2673,Z6938,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z301 15),Z3829,Z7641,(R u15 Z301 15)⟩,⟨Z1155,(R (R Z5470 u91 91) u124 124),Z1155,Z1155⟩,⟨Z2169,Z6386,Z2169,Z2169⟩,⟨Z2859,(R Z7072 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4364 u62 62) u91 91) u126 126),Z7794,(R u4 Z551 4)⟩,⟨Z1328,(R (R Z5751 u103 103) u124 124),Z1328,Z1328⟩,⟨Z2281,Z6618,Z2281,Z2281⟩,⟨(R u121 Z3039 121),Z7197,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1594,(R (R (R Z5858 u62 62) u114 114) u126 126),Z1594,Z1594⟩,⟨(R Z2450 u79 79),(R Z6812 u40 40),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3465,Z7323,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3710,Z7486,(R u4 Z144 4)⟩,⟨Z1023,(R (R Z5308 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1990,Z6206,Z1990,Z1990⟩,⟨(R u53 Z2724 53),Z6969,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,Z7682,(R u68 Z371 68)⟩,⟨Z1181,(R Z5502 u91 91),Z1181,Z1181⟩,⟨Z2191,(R Z6454 u94 94),Z2191,Z2191⟩,⟨Z2908,(R Z7101 u40 40),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z589 68),Z4564,Z7843,(R u68 Z589 68)⟩,⟨Z1365,(R (R Z5776 u114 114) u124 124),Z1365,Z1365⟩,⟨Z2322,Z6678,Z2322,Z2322⟩,⟨Z3211,Z7224,Z3211,Z3211⟩⟩,⟨⟨Z811,(R Z5082 u114 114),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5966,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R Z6857 u40 40),Z2484,Z2484⟩,⟨Z3506,Z7367,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,(R Z7527 u94 94),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z5390,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2089 57),Z6262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2747 117),(R Z6999 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4159,(R Z7719 u40 40),(R u65 Z422 65)⟩,⟨Z1218,(R Z5566 u114 114),Z1218,Z1218⟩,⟨Z2224,(R Z6510 u40 40),Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R Z7133 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4620,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1469,(R Z5803 u114 114),Z1469,Z1469⟩,⟨Z2375,Z6733,Z2375,Z2375⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7251 u40 40) u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z888,(R (R Z5155 u62 62) u126 126),Z888,Z888⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨Z2502,Z6902,Z2502,Z2502⟩,⟨Z3566,Z7408,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,Z7439,(R u65 Z25 65)⟩,⟨Z956,(R Z5208 u91 91),Z956,Z956⟩,⟨(R u68 Z1853 68),Z6090,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6925,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z218 65),Z3793,Z7602,(R u65 Z218 65)⟩,⟨Z1125,(R (R Z5420 u91 91) u103 103),Z1125,Z1125⟩,⟨Z2145,Z6340,Z2145,Z2145⟩,⟨(R u53 Z2817 53),Z7041,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z490,(R (R Z4306 u62 62) u126 126),(R Z7770 u40 40),Z490⟩,⟨Z1288,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1288,Z1288⟩,⟨Z2254,(R Z6561 u94 94),Z2254,Z2254⟩,⟨(R u57 Z3000 57),(R Z7182 u40 40),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4686 u62 62) u114 114) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1565 15),(R (R Z5837 u62 62) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2416 15),Z6786,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3672,Z7465,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5275 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6154,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z6943,Z2680,Z2680⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3835,(R Z7649 u94 94),(R (R Z333 u79 79) u103 103)⟩,⟨Z1161,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1161,Z1161⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨(R u128 Z2890 128),Z7077,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4413 u62 62) u126 126),(R Z7806 u40 40),(R u4 Z560 4)⟩,⟨(R Z1336 u94 94),(R Z5755 u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2292 u124 124),Z6638,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3072,Z7204,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z728 15),(R Z4726 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5864 u62 62) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2454,(R Z6823 u40 40),Z2454,Z2454⟩,⟨Z3471,(R Z7337 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,Z7509,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2002 u40 40),Z6218,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u53 Z2729 53),Z6977,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R Z7692 u94 94),(R u68 Z379 68)⟩,⟨Z1192,(R (R Z5507 u91 91) u124 124),Z1192,Z1192⟩,⟨Z2198,(R Z6470 u40 40),Z2198,Z2198⟩,⟨(R u57 Z2921 57),(R Z7112 u40 40),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,(R Z4580 u124 124),Z599,Z599⟩,⟨Z1396,(R (R Z5781 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2334,Z6694,Z2334,Z2334⟩,⟨(R Z3235 u64 64),Z7229,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z833,(R (R Z5086 u62 62) u126 126),Z833,Z833⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨Z2489,(R Z6871 u40 40),Z2489,Z2489⟩,⟨Z3536,(R Z7383 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R Z7553 u40 40),(R u68 Z171 68)⟩,⟨Z1087,Z5398,Z1087,Z1087⟩,⟨(R u57 Z2100 57),Z6282,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2751 117),Z7006,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4181 u62 62) u126 126),Z7724,(R u65 Z430 65)⟩,⟨(R u96 Z1226 96),(R (R Z5574 u114 114) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2230,Z6526,Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z7142,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4642 u62 62) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1473,(R Z5808 u124 124),Z1473,Z1473⟩,⟨(R (R Z2395 u102 102) u126 126),Z6740,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3321,Z7260,Z3321,Z3321⟩⟩,⟨⟨Z895,(R (R Z5170 u62 62) u126 126),Z895,Z895⟩,⟨Z1799,Z6042,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6906,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,(R Z7417 u40 40),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3583,(R Z7424 u94 94),(R u1 Z11 1)⟩,⟨(R Z915 u114 114),(R (R Z5185 u62 62) u126 126),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1816 u103 103),Z6054,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2573,(R Z6911 u40 40),Z2573,Z2573⟩⟩,⟨⟨(R u1 Z176 1),Z3763,Z7574,(R u1 Z176 1)⟩,⟨Z1098,(R (R (R Z5406 u62 62) u114 114) u126 126),Z1098,Z1098⟩,⟨(R u121 Z2117 121),Z6302,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2757 53),Z7019,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4196 u91 91),(R (R Z7742 u40 40) u94 94),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z6541 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7160 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4656,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1495 u94 94),(R Z5815 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2405 15),Z6749,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7448 u94 94),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z5221 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),Z6114,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6930,Z2665,Z2665⟩⟩,⟨⟨(R Z249 u14 14),Z3806,(R Z7619 u40 40),(R Z249 u14 14)⟩,⟨Z1132,(R (R Z5454 u91 91) u103 103),Z1132,Z1132⟩,⟨Z2157,(R Z6361 u94 94),Z2157,Z2157⟩,⟨(R u53 Z2822 53),Z7051,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z517,Z4312,(R Z7783 u40 40),Z517⟩,⟨Z1307,(R (R (R Z5736 u62 62) u103 103) u126 126),Z1307,Z1307⟩,⟨Z2266,Z6581,Z2266,Z2266⟩,⟨(R u57 Z3011 57),Z7189,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4704 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1570 15),(R (R Z5848 u62 62) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2421 15),Z6795,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3417,(R Z7301 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,(R Z7474 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z5291,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u38 Z1942 38),Z6178,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2698,Z6956,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R Z7667 u40 40),(R u4 Z345 4)⟩,⟨Z1174,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1174,Z1174⟩,⟨Z2183,Z6422,Z2183,Z2183⟩,⟨(R u128 Z2899 128),Z7087,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4528 u103 103),(R Z7821 u40 40),(R u68 Z574 68)⟩,⟨Z1343,(R (R Z5766 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2302,(R Z6660 u40 40),Z2302,Z2302⟩,⟨(R Z3078 u64 64),Z7213,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z5057,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5871 u62 62) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6836,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3491,Z7351,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R Z7516 u40 40),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z5364 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6236,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2737 117),(R Z6986 u40 40),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,Z7702,(R u1 Z395 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z5540 u62 62) u103 103) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2215,Z6484,Z2215,Z2215⟩,⟨(R u57 Z2929 57),(R Z7122 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4590,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1420 u32 32),(R (R Z5788 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2346,Z6718,Z2346,Z2346⟩,⟨(R u128 Z3246 128),(R Z7238 u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5101 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5998,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u128 Z2494 128),Z6886,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3543,Z7395,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z7429,(R u1 Z16 1)⟩,⟨Z935,(R Z5193 u91 91),Z935,Z935⟩,⟨(R u4 Z1827 4),Z6066,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z6915,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3780,Z7585,(R u65 Z202 65)⟩,⟨Z1108,(R (R Z5410 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2783 117),(R Z7025 u40 40),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4247 u62 62) u126 126),(R (R Z7755 u40 40) u94 94),(R u78 Z472 78)⟩,⟨Z1256,(R Z5710 u103 103),Z1256,Z1256⟩,⟨Z2240,(R Z6549 u94 94),Z2240,Z2240⟩,⟨(R u57 Z2950 57),Z7173,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4668 u62 62) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1499,(R (R Z5821 u62 62) u126 126),Z1499,Z1499⟩,⟨Z2409,Z6760,Z2409,Z2409⟩,⟨Z3353,(R Z7279 u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7455 u40 40),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5234,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z6129 u94 94),Z1871,Z1871⟩,⟨Z2669,Z6935,Z2669,Z2669⟩⟩,⟨⟨Z281,Z3826,Z7628,Z281⟩,⟨Z1146,(R Z5464 u91 91),Z1146,Z1146⟩,⟨Z2164,Z6374,Z2164,Z2164⟩,⟨(R u117 Z2843 117),Z7068,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4361 u62 62) u91 91) u126 126),Z7788,(R (R Z545 u79 79) u91 91)⟩,⟨Z1316,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1316,Z1316⟩,⟨Z2273,(R Z6606 u40 40),Z2273,Z2273⟩,⟨(R u57 Z3015 57),Z7193,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4714 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1581 96),(R Z5853 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2439,(R Z6800 u40 40),Z2439,Z2439⟩,⟨Z3430,Z7305,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3706,Z7480,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5302 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6193 u94 94),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6965 u40 40),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3861,(R Z7676 u40 40),(R u68 Z365 68)⟩,⟨Z1178,(R (R Z5498 u91 91) u114 114),Z1178,Z1178⟩,⟨Z2187,Z6442,Z2187,Z2187⟩,⟨(R u128 Z2903 128),Z7095,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R Z7837 u40 40),(R u68 Z583 68)⟩,⟨Z1358,Z5773,Z1358,Z1358⟩,⟨Z2319,(R Z6666 u40 40),Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7220,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5077 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6845 u94 94),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3500,(R Z7364 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,Z7520,(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),Z5382,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2082 u102 102),(R Z6253 u94 94),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2742 117),(R (R Z6995 u40 40) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4128,Z7708,(R u65 Z415 65)⟩,⟨Z1215,(R (R Z5557 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2221,Z6498,Z2221,Z2221⟩,⟨(R u121 Z2933 121),Z7126,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,(R (R Z4614 u62 62) u126 126),Z644,Z644⟩,⟨Z1447,(R (R Z5800 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u38 Z2350 38),Z6726,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u128 Z3298 128),Z7245,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z882,Z5148,Z882,Z882⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨Z2498,Z6898,Z2498,Z2498⟩,⟨Z3550,(R Z7401 u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7434 u94 94),(R u65 Z22 65)⟩,⟨Z942,(R Z5205 u124 124),Z942,Z942⟩,⟨(R u4 Z1838 4),(R Z6078 u40 40),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z6921,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3787,(R Z7595 u94 94),(R u65 Z212 65)⟩,⟨Z1121,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1121,Z1121⟩,⟨Z2137,Z6330,Z2137,Z2137⟩,⟨(R u53 Z2808 53),Z7034,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4256 u91 91),(R Z7760 u94 94),(R u78 Z479 78)⟩,⟨(R u121 Z1279 121),(R Z5717 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z6557 u94 94),Z2245,Z2245⟩,⟨(R u121 Z2982 121),Z7179,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4676 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R Z5833 u62 62) u126 126),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2413,Z6780,Z2413,Z2413⟩,⟨Z3373,Z7285,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,Z7459,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5267 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 (R u38 Z1881 38) 53),Z6142,(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨Z2677,(R Z6940 u40 40),Z2677,Z2677⟩⟩,⟨⟨(R Z328 u79 79),Z3830,(R Z7643 u94 94),(R Z328 u79 79)⟩,⟨Z1156,(R (R (R Z5471 u62 62) u91 91) u126 126),Z1156,Z1156⟩,⟨Z2173,Z6390,Z2173,Z2173⟩,⟨(R (R Z2880 u40 40) u64 64),Z7073,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4366 u91 91),(R Z7797 u40 40),(R u4 Z554 4)⟩,⟨Z1329,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1329,Z1329⟩,⟨(R Z2289 u124 124),Z6622,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7198,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R (R Z5860 u62 62) u114 114) u124 124) u126 126),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6815,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3467,Z7329,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3712,Z7499,(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1995,(R Z6210 u40 40),Z1995,Z1995⟩,⟨(R u53 Z2725 53),(R Z6972 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R Z7688 u94 94),(R u68 Z372 68)⟩,⟨Z1182,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1182,Z1182⟩,⟨Z2193,Z6462,Z2193,Z2193⟩,⟨(R u57 Z2916 57),Z7104,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4568 u114 114),Z7846,(R u68 Z590 68)⟩,⟨Z1366,(R (R (R Z5777 u62 62) u114 114) u126 126),Z1366,Z1366⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,⟨(R Z3232 u64 64),Z7225,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z5083,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5970,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z6858,Z2485,Z2485⟩,⟨Z3527,Z7368,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,(R Z7528 u94 94),(R u68 Z168 68)⟩,⟨Z1070,Z5392,Z1070,Z1070⟩,⟨(R u57 Z2091 57),(R Z6270 u40 40),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2748 117),(R Z7003 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u114 114),(R Z7720 u40 40),(R u65 Z424 65)⟩,⟨(R u96 Z1219 96),Z5568,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2225,Z6514,Z2225,Z2225⟩,⟨(R u121 Z2937 121),(R Z7134 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4622,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1470,(R (R Z5804 u114 114) u124 124),Z1470,Z1470⟩,⟨(R u78 Z2378 78),Z6734,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7254 u94 94),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨Z890,Z5158,Z890,Z890⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,⟨Z2507,Z6903,Z2507,Z2507⟩,⟨Z3568,Z7409,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,Z7441,(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R Z5213 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),Z6092,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,(R Z6926 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3794,Z7603,(R u65 Z219 65)⟩,⟨(R Z1126 u94 94),(R Z5424 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2147,Z6342,Z2147,Z2147⟩,⟨(R u53 Z2818 53),Z7042,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,(R (R Z4307 u62 62) u126 126),(R Z7776 u40 40),Z493⟩,⟨Z1299,(R Z5724 u103 103),Z1299,Z1299⟩,⟨Z2256,(R Z6562 u94 94),Z2256,Z2256⟩,⟨(R u57 Z3001 57),Z7183,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4688 u62 62) u114 114) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1566,(R Z5838 u114 114),Z1566,Z1566⟩,⟨(R u15 Z2417 15),(R Z6787 u40 40),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3380,Z7296,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3674,Z7466,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5282 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6160,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,Z6944,Z2681,Z2681⟩⟩,⟨⟨Z334,Z3837,(R Z7654 u40 40),Z334⟩,⟨Z1163,(R Z5480 u91 91),Z1163,Z1163⟩,⟨Z2177,(R Z6409 u94 94),Z2177,Z2177⟩,⟨(R u128 Z2893 128),Z7079,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4414 u62 62) u126 126),Z7809,(R u4 Z561 4)⟩,⟨(R Z1337 u94 94),Z5756,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2293 u124 124),Z6642,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3073 u64 64),(R Z7205 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4729 u62 62) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1640 96),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2455,Z6826,Z2455,Z2455⟩,⟨Z3472,Z7340,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,Z7510,(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),(R Z5326 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2003,Z6222,Z2003,Z2003⟩,⟨(R u53 Z2731 53),Z6978,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z384,Z3882,(R Z7693 u94 94),Z384⟩,⟨Z1195,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1195,Z1195⟩,⟨Z2207,(R Z6471 u40 40),Z2207,Z2207⟩,⟨(R u57 Z2922 57),Z7115,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4581 u62 62) u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1398,(R Z5783 u124 124),Z1398,Z1398⟩,⟨Z2336,Z6702,Z2336,Z2336⟩,⟨Z3237,(R Z7232 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z840 65),Z5087,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5985,Z1726,Z1726⟩,⟨(R u128 Z2490 128),(R Z6872 u40 40),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3538,(R Z7385 u40 40),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3758,(R Z7555 u40 40),(R u68 Z172 68)⟩,⟨Z1088,(R (R Z5401 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z6284,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2752 117),Z7007,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4182 u62 62) u126 126),Z7727,(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z5575 u62 62) u114 114) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2232,(R Z6533 u94 94),Z2232,Z2232⟩,⟨(R u121 Z2941 121),Z7143,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4644 u62 62) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1484,(R (R Z5809 u62 62) u126 126),Z1484,Z1484⟩,⟨Z2401,(R Z6742 u40 40),Z2401,Z2401⟩,⟨Z3323,Z7261,Z3323,Z3323⟩⟩,⟨⟨Z901,(R (R Z5176 u62 62) u126 126),Z901,Z901⟩,⟨Z1805,Z6044,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3577,Z7418,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36885 ok36885)
