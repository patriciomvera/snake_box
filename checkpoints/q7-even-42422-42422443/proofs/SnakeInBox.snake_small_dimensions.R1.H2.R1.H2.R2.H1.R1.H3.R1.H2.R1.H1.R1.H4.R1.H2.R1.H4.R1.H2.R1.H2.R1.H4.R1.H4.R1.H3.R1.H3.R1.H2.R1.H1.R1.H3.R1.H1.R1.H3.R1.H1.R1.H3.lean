import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s22771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981897977524863054) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (node (lf 53332690034775) (lf 1153035863883120662) (lf 53332690034775) (lf 53332690034775)) (lf 3416479)) (node (node (lf 1006739467) (lf 15436333158) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550665770) (lf 6644269068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66527500755017) (lf 140750642249788) (lf 66527500755017) (lf 66527500755017)) (lf 3547567)) (node (node (lf 14564139161) (lf 119858445107246) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 124805710315558) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 3219847)) (node (node (lf 7046766631) (lf 1026940568519524406) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632368042000) (lf 124809469689950) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8523800663) (lf 5637586949))) (node (node (node (lf 1335431) (lf 981902375571374166) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (node (lf 140202699612319) (lf 1153012775078117412) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 6420178585566483398790) (lf 1026940572411920474) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 69823216672815) (lf 16844587028) (lf 69823216672815) (lf 69823216672815)) (node (lf 109412288176133264657432618) (lf 7674737355146901635140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375445)) (node (node (lf 14966579351) (lf 113261777895476) (lf 14966579351) (lf 14966579351)) (node (lf 5167996939) (lf 101161714024504) (lf 5167996939) (lf 5167996939)) (lf 958547) (lf 125353386082309)) (node (node (lf 3959808043) (lf 117660227125306) (lf 3959808043) (lf 3959808043)) (node (lf 46734814781461) (lf 140749299908620) (lf 46734814781461) (lf 46734814781461)) (lf 141303956299993) (lf 918836587625283642))) (node (node (node (lf 122887) (lf 138547525812320) (lf 122887) (lf 122887)) (node (lf 33538661720085) (lf 1144027563506270286) (lf 33538661720085) (lf 33538661720085)) (node (lf 811075) (lf 7231952430489609371686) (lf 811075) (lf 811075)) (lf 3244321)) (node (node (lf 1204243) (lf 112161729380396) (lf 1204243) (lf 1204243)) (node (lf 8338874188302428700867) (lf 1130517865746268182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 1153043564356943952) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 11476983971) (lf 8043744285419708792884) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 14496325692) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023603) (lf 139648581034110)) (node (node (lf 97318390292645) (lf 13690896460) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441649815) (lf 140747018305550) (lf 119311441649815) (lf 119311441649815)) (lf 2072827) (lf 14362386518))) (node (node (node (lf 1187975) (lf 12080889908) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855654) (lf 1144034160576036954) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892455) (lf 1153030368069730352) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 118208171548823) (lf 927837185984872494) (lf 118208171548823) (lf 118208171548823)) (node (lf 56630687948871) (lf 15234564128) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 3391851)) (node (node (lf 8412526040113757855876) (lf 14362001462) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912858267791) (lf 124807723941956) (lf 114912858267791) (lf 114912858267791)) (lf 7852564565) (lf 927840488345157684)) (node (node (lf 105015240155307) (lf 14362001492) (lf 105015240155307) (lf 105015240155307)) (node (lf 1117012018962432152) (lf 140749299908628) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 115457101795695841518534718) (lf 16912449543)))) (node (node (node (node (lf 548871) (lf 1117005966346223694) (lf 548871) (lf 548871)) (node (lf 11215841098488869093392) (lf 139652607492186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701911) (lf 140749299908640) (lf 69825498701911) (lf 69825498701911)) (lf 3178761)) (node (node (lf 13624270987) (lf 1035940075085283404) (lf 13624270987) (lf 13624270987)) (node (lf 12819325099) (lf 124808529051660) (lf 12819325099) (lf 12819325099)) (node (lf 13282196222757367775272) (lf 122060286967868) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342661)) (node (node (lf 1794207) (lf 138550143057966) (lf 1794207) (lf 1794207)) (node (lf 5436416069) (lf 1022425978204897318) (lf 5436416069) (lf 5436416069)) (lf 17248919761) (lf 3441021)) (node (node (lf 3825606697) (lf 139646433230902) (lf 3825606697) (lf 3825606697)) (node (lf 14027432137) (lf 17181728984) (lf 14027432137) (lf 14027432137)) (lf 7986667575) (lf 119855693643830))) (node (node (node (lf 1597579) (lf 1117010364392734806) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 112156629172300) (lf 12148170899) (lf 12148170899)) (node (lf 140202699514015) (lf 7231952429390097743908) (lf 140202699514015) (lf 140202699514015)) (lf 3178773)) (node (node (lf 1140973581) (lf 139648580960352) (lf 1140973581) (lf 1140973581)) (node (lf 140200551768223) (lf 6644269076) (lf 140200551768223) (lf 140200551768223)) (node (lf 1941707) (lf 1153035866970128452) (lf 1941707) (lf 1941707)) (lf 3408215)) (node (node (lf 105014031999119) (lf 12080382004) (lf 105014031999119) (lf 105014031999119)) (node (lf 14698520779) (lf 118759604641848) (lf 14698520779) (lf 14698520779)) (lf 811091) (lf 1294343)) (node (node (lf 11611234443) (lf 126456320278586) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 140750776483852) (lf 1761367) (lf 1761367)) (lf 141303956054201) (lf 963872583899070522))) (node (node (node (lf 1171591) (lf 1117018060974129252) (lf 1171591) (lf 1171591)) (node (lf 1098979476296319140) (lf 125351037239380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1859779) (lf 8191210143922015158310) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 1237139) (lf 119858310889516) (lf 1237139) (lf 1237139)) (node (lf 55531042054213) (lf 124805575901216) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501005) (lf 140752387375198) (lf 8389501005) (lf 8389501005)) (lf 3375461)) (node (node (lf 55528894341157) (lf 9371927873127721943092) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697860) (lf 6980132924) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1859795) (lf 1026915281966759980)) (node (node (lf 129754184655018) (lf 125358016593996) (lf 129754184655018) (lf 129754184655018)) (node (lf 9076798002144061571270) (lf 999917874062278670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701) (lf 14630469639))) (node (node (node (lf 1187973) (lf 136350046027830) (lf 1187973) (lf 1187973)) (node (lf 66524279136297) (lf 9372081023002843512934) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798886) (lf 140749300367408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227961)) (node (node (lf 963853893275631750) (lf 1035923578652377134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217821735768226848774) (lf 1022408385884373028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523735119) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 15435874358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297862) (lf 124809066889286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712114405) (lf 1026919677798285319)) (node (node (lf 105015240155279) (lf 15435874388) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696389844703002698) (lf 17180360724) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 140204310257855) (lf 927853682484691020)))) (node (node (node (node (lf 286739) (lf 117656804573268) (lf 286739) (lf 286739)) (node (lf 11879702697) (lf 16912449632) (lf 11879702697) (lf 11879702697)) (node (lf 69825364451407) (lf 118760006991904) (lf 69825364451407) (lf 69825364451407)) (lf 3293449)) (node (node (lf 9887797105876965343236) (lf 1144027565653999694) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723570860077) (lf 15234564108) (lf 68723570860077) (lf 68723570860077)) (node (lf 893003) (lf 1153029269497610302) (lf 893003) (lf 893003)) (lf 3342663)) (node (node (lf 1794187) (lf 1144009971320225838) (lf 1794187) (lf 1794187)) (node (lf 14027399367) (lf 140752723427366) (lf 14027399367) (lf 14027399367)) (lf 140753462198480) (lf 3359103)) (node (node (lf 11879653543) (lf 1135033558256894006) (lf 11879653543) (lf 11879653543)) (node (lf 5839167571) (lf 17181925480) (lf 5839167571) (lf 5839167571)) (lf 17114783975) (lf 126452897726518))) (node (node (node (lf 7158066364012550996100) (lf 1026940570734198874) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 8043744299713359953998) (lf 1482805) (lf 1482805)) (node (lf 1144036915530023070) (lf 118758262145060) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293461)) (node (node (lf 2214731789) (lf 1144052854421438588) (lf 2214731789) (lf 2214731789)) (node (lf 1144019321196232862) (lf 138002668584980) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1958091) (lf 999917877820375110) (lf 1958091) (lf 1958091)) (lf 3391835)) (node (node (lf 158331889188880) (lf 139650057355316) (lf 158331889188880) (lf 158331889188880)) (node (lf 13893197963) (lf 104460248924220) (lf 13893197963) (lf 13893197963)) (lf 2023669) (lf 10604306516)) (node (node (lf 12550758539) (lf 9298077849736501100602) (lf 12550758539) (lf 12550758539)) (node (lf 12618104419007622332438) (lf 140747017977870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1121531563521802424) (lf 13691297868))) (node (node (node (lf 57349) (lf 1135033558995271782) (lf 57349) (lf 57349)) (node (lf 134152768102564) (lf 1135043453861691476) (lf 134152768102564) (lf 134152768102564)) (node (lf 107598678076773038304280644) (lf 8191291208715307974694) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 1728659) (lf 136350985551916) (lf 1728659) (lf 1728659)) (node (lf 125907840344261) (lf 15234203680) (lf 125907840344261) (lf 125907840344261)) (lf 2072813) (lf 3506533)) (node (node (lf 125905692565667) (lf 9372062981116543303732) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535523106831) (lf 17181728828) (lf 44535523106831) (lf 44535523106831)) (lf 2007157) (lf 927837189810274350)) (node (node (lf 34637904994343) (lf 139651667968076) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002144061472918) (lf 140747018665998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065690684) (lf 15301927012))) (node (node (node (lf 1253521) (lf 1116994972773449786) (lf 1253521) (lf 1253521)) (node (lf 136901614280873) (lf 124804099325964) (lf 136901614280873) (lf 136901614280873)) (node (lf 1108016365720846534) (lf 140749836877880) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391803)) (node (node (lf 1677910037) (lf 7600896323561772761134) (lf 1677910037) (lf 1677910037)) (node (lf 118211393151171) (lf 124805576097828) (lf 118211393151171) (lf 118211393151171)) (lf 2089199) (lf 3506547)) (node (node (lf 8486285992611741450374) (lf 1117004865827602486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125265038) (lf 124809066971216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443547829) (lf 442373)) (node (node (lf 96218744414351) (lf 119861129461846) (lf 96218744414351) (lf 96218744414351)) (node (lf 14967070931) (lf 140752387293204) (lf 14967070931) (lf 14967070931)) (lf 9408965512754617893054) (lf 1035940073541779532)))) (node (node (node (node (lf 1335429) (lf 125353386082388) (lf 1335429) (lf 1335429)) (node (lf 797232803100295312) (lf 138553766936676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 140202699612375) (lf 17181638688) (lf 140202699612375) (lf 140202699612375)) (lf 3260685)) (node (node (lf 9961593105863934074886) (lf 117658348159062) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1564735) (lf 124809066430478) (lf 1564735) (lf 1564735)) (node (lf 909387) (lf 999917877283504190) (lf 909387) (lf 909387)) (lf 3211601)) (node (node (lf 14698373279) (lf 981883680853508148) (lf 14698373279) (lf 14698373279)) (node (lf 14564335817) (lf 1022424879364341808) (lf 14564335817) (lf 14564335817)) (lf 140753461969072) (lf 3473791)) (node (node (lf 12416589993) (lf 1144052852273938486) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 140747554865164) (lf 14698602707) (lf 14698602707)) (lf 1693419988264583272) (lf 12482723845))) (node (node (node (lf 565253) (lf 1135026961925505114) (lf 565253) (lf 565253)) (node (lf 29140480991253) (lf 981897974907617358) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520556703776) (lf 1153035864822644772) (lf 193520556703776) (lf 193520556703776)) (lf 3277079)) (node (node (lf 5436088337) (lf 11543167020) (lf 5436088337) (lf 5436088337)) (node (lf 13624713411) (lf 17181728788) (lf 13624713411) (lf 13624713411)) (node (lf 2056395) (lf 140750776762438) (lf 2056395) (lf 2056395)) (lf 3539291)) (node (node (lf 2617548835) (lf 981883680853753908) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 138001997414460) (lf 44535388921869) (lf 44535388921869)) (lf 2007219) (lf 126454441500774)) (node (node (lf 26941055082509) (lf 9298140900131284402234) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 8191102044336818536462) (lf 122610110881991) (lf 122610110881991)) (lf 1024123) (lf 688133))) (node (node (node (lf 598041) (lf 1144052852877934716) (lf 598041) (lf 598041)) (node (lf 34638441930791) (lf 9298140915524447191126) (lf 34638441930791) (lf 34638441930791)) (node (lf 1099008066820260004) (lf 1153022671488221232) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260721)) (node (node (lf 1237015) (lf 9150503889449974857772) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 138002668584992) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676941) (lf 3457383)) (node (node (lf 6641602578041397330052) (lf 102261024309302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929465358) (lf 140750239850558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121131061) (lf 12080021509)) (node (node (lf 34637770711055) (lf 13825212494) (lf 34637770711055) (lf 34637770711055)) (node (lf 136354006221000) (lf 882795691481792532) (lf 136354006221000) (lf 136354006221000)) (lf 14093884496544902529118) (lf 16644087928))) (node (node (node (lf 1646745) (lf 14362591318) (lf 1646745) (lf 1646745)) (node (lf 136351858458776) (lf 16844587020) (lf 136351858458776) (lf 136351858458776)) (node (lf 9076870067985174806694) (lf 1153035866164822072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 3825410069) (lf 112161863598126) (lf 3825410069) (lf 3825410069)) (node (lf 7896134315035445444742) (lf 140752723410980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911055) (lf 3424633)) (node (node (lf 1384489) (lf 138546787287094) (lf 1384489) (lf 1384489)) (node (lf 53331750412361) (lf 138002668781648) (lf 53331750412361) (lf 53331750412361)) (lf 8121147495) (lf 112159112134710)) (node (node (lf 8781442908838841073806) (lf 136353804124246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2072795) (lf 1153022669743390742) (lf 2072795) (lf 2072795)) (lf 141304291885304) (lf 1144026464598868044))))) (node (node (node (node (node (lf 90119) (lf 113258758144078) (lf 90119) (lf 90119)) (node (lf 26941189365801) (lf 126458467762266) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690034767) (lf 140751985098774) (lf 53332690034767) (lf 53332690034767)) (lf 3482023)) (node (node (lf 2885804043) (lf 16644292728) (lf 2885804043) (lf 2885804043)) (node (lf 11585104751533025091626) (lf 15234203660) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 66527500738633) (lf 140750776483900) (lf 66527500738633) (lf 66527500738633)) (lf 3178821)) (node (node (lf 1302675) (lf 11677728814) (lf 1302675) (lf 1302675)) (node (lf 4899528773) (lf 137999849848870) (lf 4899528773) (lf 4899528773)) (lf 17248936145) (lf 3375485)) (node (node (lf 3288670245) (lf 1035947767908483126) (lf 3288670245) (lf 3288670245)) (node (lf 14027448525) (lf 138003609223262) (lf 14027448525) (lf 14027448525)) (lf 8523800631) (lf 9060384822))) (node (node (node (lf 1597575) (lf 117656804655190) (lf 1597575) (lf 1597575)) (node (lf 3959840787) (lf 138555109113976) (lf 3959840787) (lf 3959840787)) (node (lf 140202699579599) (lf 6789194542823244169252) (lf 140202699579599) (lf 140202699579599)) (lf 3244303)) (node (node (lf 7600770206283894702214) (lf 1035947771666677850) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911243935) (lf 124805575901204) (lf 105015911243935) (lf 105015911243935)) (node (lf 1958125) (lf 891820485338775620) (lf 1958125) (lf 1958125)) (lf 3424597)) (node (node (lf 12819095695) (lf 12080283700) (lf 12819095695) (lf 12819095695)) (node (lf 6107553867) (lf 124806918275128) (lf 6107553867) (lf 6107553867)) (lf 958515) (lf 102265185689658)) (node (node (lf 11745468587) (lf 119859250413626) (lf 11745468587) (lf 11745468587)) (node (lf 1531287650685304900) (lf 140749836845068) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 141303956299961) (lf 927843783054671879))) (node (node (node (lf 188423) (lf 139647037456480) (lf 188423) (lf 188423)) (node (lf 93091568025198314593337380) (lf 9372081009808703979598) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 811043) (lf 828753597881057318) (lf 811043) (lf 811043)) (lf 3277089)) (node (node (lf 1543675923) (lf 113261241024556) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 118757322940438) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 140751447851088) (lf 8389501029) (lf 8389501029)) (lf 3440993)) (node (node (lf 12013887651) (lf 963869282746941492) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531386380) (lf 15235481660) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056419) (lf 11543814188)) (node (node (lf 96768634470564) (lf 117661435084876) (lf 96768634470564) (lf 96768634470564)) (node (lf 135804250415255) (lf 1153029266276384782) (lf 135804250415255) (lf 135804250415255)) (lf 2089211) (lf 14362001415))) (node (node (node (lf 1253511) (lf 1294390) (lf 1253511) (lf 1253511)) (node (lf 93696104730988573316399126) (lf 9298276025712291807322) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 57731273252903) (lf 1153035865627951152) (lf 57731273252903) (lf 57731273252903)) (lf 3408183)) (node (node (lf 118208171532435) (lf 95663149203502) (lf 118208171532435) (lf 118208171532435)) (node (lf 98530627489893313900199942) (lf 16845176864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523735143) (lf 3457387)) (node (node (lf 1368103) (lf 14630469686) (lf 1368103) (lf 1368103)) (node (lf 122609573945487) (lf 140752723673156) (lf 122609573945487) (lf 122609573945487)) (lf 7852564533) (lf 98965106884660)) (node (node (lf 97318524510351) (lf 14630469716) (lf 97318524510351) (lf 97318524510351)) (node (lf 136354006106264) (lf 118759604289556) (lf 136354006106264) (lf 136354006106264)) (lf 141304358953183) (lf 16912539772)))) (node (node (node (node (lf 155659) (lf 1135020364855738446) (lf 155659) (lf 155659)) (node (lf 1369121227842846736) (lf 15301640288) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 69825498701903) (lf 140749836845088) (lf 69825498701903) (lf 69825498701903)) (lf 3211529)) (node (node (lf 1400971) (lf 963883580558852174) (lf 1400971) (lf 1400971)) (node (lf 1126004372998078634) (lf 138002668584972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282196222757233557544) (lf 17181638716) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162439)) (node (node (lf 1532051) (lf 139649654702126) (lf 1532051) (lf 1532051)) (node (lf 7047028805) (lf 1022431475763118118) (lf 7047028805) (lf 7047028805)) (lf 17248919729) (lf 3473789)) (node (node (lf 7046832169) (lf 1117018059967332406) (lf 7046832169) (lf 7046832169)) (node (lf 14027432081) (lf 138003608305758) (lf 14027432081) (lf 14027432081)) (lf 17114800375) (lf 119855827861558))) (node (node (node (lf 1335443) (lf 1135024762902249558) (lf 1335443) (lf 1335443)) (node (lf 12550824099) (lf 1026932871938179148) (lf 12550824099) (lf 12550824099)) (node (lf 1144036915530088654) (lf 972878685588095012) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195157)) (node (node (lf 2214731791) (lf 1144039660281905252) (lf 2214731791) (lf 2214731791)) (node (lf 105015844126878) (lf 15234203668) (lf 105015844126878) (lf 105015844126878)) (node (lf 1941675) (lf 1153043563551637572) (lf 1941675) (lf 1941675)) (lf 3424599)) (node (node (lf 122608365592727) (lf 125356405981236) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758980235) (lf 124809066774584) (lf 13758980235) (lf 13758980235)) (lf 811059) (lf 1294471)) (node (node (lf 11745452195) (lf 136351925076026) (lf 11745452195) (lf 11745452195)) (node (lf 52232641372183) (lf 140751447654412) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315284696) (lf 981886982408585274))) (node (node (node (lf 1237127) (lf 1135032459483644004) (lf 1237127) (lf 1237127)) (node (lf 134152768102578) (lf 126450683084884) (lf 134152768102578) (lf 134152768102578)) (node (lf 1859747) (lf 1153025969352065062) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 12013723795) (lf 11543511084) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 124806381305888) (lf 55531042086981) (lf 55531042086981)) (lf 8389500973) (lf 3391845)) (node (node (lf 88253503491431971867082756) (lf 1144013269855109172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 15234564156) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 837765197262700590)) (node (node (lf 129753983303844) (lf 126457528238156) (lf 129753983303844) (lf 129753983303844)) (node (lf 8191327264458147414166) (lf 140751985033230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436586065756268) (lf 14630838362))) (node (node (node (lf 1253509) (lf 138549069316150) (lf 1253509) (lf 1253509)) (node (lf 66524279136281) (lf 9372081032898448162936) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563297027211302) (lf 118759604322360) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113)) (node (node (lf 963857191877664902) (lf 1116988373153005614) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 98531217821735768159698950) (lf 1022413883442593828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523735087) (lf 3359091)) (node (node (lf 88859811120685952419553286) (lf 16643981366) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8191291231262545068174) (lf 1130525565549002822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114357) (lf 1026919680147488820)) (node (node (lf 131404458762415) (lf 16643981396) (lf 131404458762415) (lf 131404458762415)) (node (lf 1558312547588464722) (lf 140750239547412) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 9445881521099734106334) (lf 981896878013235276)))) (node (node (node (node (lf 548883) (lf 119855827861588) (lf 548883) (lf 548883)) (node (lf 11879702673) (lf 17046683744) (lf 11879702673) (lf 11879702673)) (node (lf 69825364418639) (lf 140750239547424) (lf 69825364418639) (lf 69825364418639)) (lf 3326217)) (node (node (lf 9887797121270329483268) (lf 138549069316180) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 68723570810925) (lf 17181728780) (lf 68723570810925) (lf 68723570810925)) (node (lf 892971) (lf 1153030369009254462) (lf 892971) (lf 892971)) (lf 3375437)) (node (node (lf 1794235) (lf 12080037940) (lf 1794235) (lf 1794235)) (node (lf 14564270279) (lf 140754334040102) (lf 14564270279) (lf 14564270279)) (lf 140753462198448) (lf 3383707)) (node (node (lf 12416524455) (lf 1144040757645852726) (lf 12416524455) (lf 12416524455)) (node (lf 6107603027) (lf 140747017928716) (lf 6107603027) (lf 6107603027)) (lf 17114783959) (lf 136348502523958))) (node (node (node (lf 106501) (lf 1026940570868416602) (lf 106501) (lf 106501)) (node (lf 33538930286643) (lf 963883576398102606) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332689952801) (lf 140748494700580) (lf 53332689952801) (lf 53332689952801)) (lf 3162391)) (node (node (lf 3288473613) (lf 95669054717996) (lf 3288473613) (lf 3288473613)) (node (lf 139650795946142) (lf 15235481620) (lf 139650795946142) (lf 139650795946142)) (node (lf 1958059) (lf 140751985492038) (lf 1958059) (lf 1958059)) (lf 3440987)) (node (node (lf 1297089471455625232) (lf 918833285667848244) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8043708269824413548682) (lf 107758783856700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056437) (lf 117658348478550)) (node (node (lf 6862972516324592599178) (lf 1135009369000935482) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122610110882003) (lf 1153003977508569102) (lf 122610110882003) (lf 122610110882003)) (lf 1153058410315055288) (lf 13691314252))) (node (node (node (lf 139271) (lf 1135043454599921784) (lf 139271) (lf 139271)) (node (lf 34638441930803) (lf 1144052852273938516) (lf 34638441930803) (lf 34638441930803)) (node (lf 107598678076773038304280612) (lf 1153035864956862502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408175)) (node (node (lf 10182836929063844724740) (lf 138550008840236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 918844288368394372) (lf 124807723647008) (lf 918844288368394372) (lf 918844288368394372)) (lf 1941709) (lf 3359079)) (node (node (lf 99517413531813) (lf 9372080995515052818484) (lf 99517413531813) (lf 99517413531813)) (node (lf 52232238784527) (lf 17181925436) (lf 52232238784527) (lf 52232238784527)) (lf 8389599349) (lf 981880385338818606)) (node (node (lf 26941189316623) (lf 13825114190) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 140747554865172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516) (lf 15435874309))) (node (node (node (lf 1384593) (lf 13691502668) (lf 1384593) (lf 1384593)) (node (lf 136901614280857) (lf 15233875980) (lf 136901614280857) (lf 136901614280857)) (node (lf 1108016365720846502) (lf 1153025970560024632) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440955)) (node (node (lf 2214797335) (lf 7896044228741662457902) (lf 2214797335) (lf 2214797335)) (node (lf 127007486173379) (lf 1022424878559035428) (lf 127007486173379) (lf 127007486173379)) (lf 1958095) (lf 3252619)) (node (node (lf 1035920284480454790) (lf 1117005965339246646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092016033906830) (lf 138003206504528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135043461982748852) (lf 1089590)) (node (node (lf 105015105872015) (lf 14362083414) (lf 105015105872015) (lf 105015105872015)) (node (lf 14967070923) (lf 140747554947094) (lf 14967070923) (lf 14967070923)) (lf 17249067261) (lf 1117004866700378188)))) (node (node (node (node (lf 1597573) (lf 126452897726548) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (node (lf 122610245099679) (lf 140752387293216) (lf 122610245099679) (lf 122610245099679)) (lf 3293453)) (node (node (lf 113810124972175) (lf 1026938373388664918) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638576148527) (lf 1130525561790906382) (lf 34638576148527) (lf 34638576148527)) (node (lf 909355) (lf 140751985426494) (lf 909355) (lf 909355)) (lf 3244369)) (node (node (lf 981886983952547978) (lf 1026919677798301748) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1663051) (lf 124806381764656) (lf 1663051) (lf 1663051)) (lf 140753327751344) (lf 3506559)) (node (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 828752495148040204) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164280) (lf 12483338298))) (node (node (node (lf 1351813) (lf 1144034161180262490) (lf 1351813) (lf 1351813)) (node (lf 33538930286629) (lf 9150566958536455831630) (lf 33538930286629) (lf 33538930286629)) (node (lf 1859683) (lf 1153018272770555942) (lf 1859683) (lf 1859683)) (lf 3326231)) (node (node (lf 11879456911) (lf 918828887084285996) (lf 11879456911) (lf 11879456911)) (node (lf 13624729795) (lf 137998775877654) (lf 13624729795) (lf 13624729795)) (node (lf 2056363) (lf 999917878491463760) (lf 2056363) (lf 2056363)) (lf 3162463)) (node (node (lf 11208532131) (lf 98962489638964) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162629) (lf 114355853721660) (lf 59928820162629) (lf 59928820162629)) (lf 2056439) (lf 136350046150776)) (node (node (lf 33538393350157) (lf 1144016568389992506) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653084887) (lf 1153012773601722382) (lf 135804653084887) (lf 135804653084887)) (lf 1040507) (lf 1089620))) (node (node (node (lf 598057) (lf 11544018988) (lf 598057) (lf 598057)) (node (lf 34638441930775) (lf 9371927891819419615318) (lf 34638441930775) (lf 34638441930775)) (node (lf 1062975421309026468) (lf 140749300006960) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309873)) (node (node (lf 10256632912558071889926) (lf 1135001672419541036) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1026932878649892996) (lf 15235481632) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15906676909) (lf 3211625)) (node (node (lf 8412490009117514285188) (lf 13690830902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858300615) (lf 1022425980218163268) (lf 114912858300615) (lf 114912858300615)) (lf 8389566565) (lf 12080685108)) (node (node (lf 91277957943850287122169894) (lf 136353267253326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311374549144) (lf 118758261948436) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529086) (lf 16644104312))) (node (node (node (lf 1646761) (lf 14631026778) (lf 1646761) (lf 1646761)) (node (lf 136351858360472) (lf 124805575901196) (lf 136351858360472) (lf 136351858360472)) (node (lf 66527500755045) (lf 140751985377336) (lf 66527500755045) (lf 66527500755045)) (lf 3244349)) (node (node (lf 3825475609) (lf 113261375242286) (lf 3825475609) (lf 3825475609)) (node (lf 8486430125394151096454) (lf 140754334023716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911023) (lf 3449251)) (node (node (lf 2751782949) (lf 981902372551442486) (lf 2751782949) (lf 2751782949)) (node (lf 101553310987325458780586000) (lf 140751447810128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147479) (lf 112159246352438)) (node (node (lf 8781505959783715651726) (lf 138552827412566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2072781) (lf 140747555176470) (lf 2072781) (lf 2072781)) (lf 3162371) (lf 113258758045774))))) (node (node (node (node (node (lf 155655) (lf 1026933973798649934) (lf 155655) (lf 155655)) (node (lf 26941189365777) (lf 136354072559706) (lf 26941189365777) (lf 26941189365777)) (node (lf 69825498701915) (lf 1153043560464629782) (lf 69825498701915) (lf 69825498701915)) (lf 3514795)) (node (node (lf 1171595) (lf 16912728188) (lf 1171595) (lf 1171595)) (node (lf 11585104750433446281258) (lf 124807723646988) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66527500738601) (lf 118761215098940) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 1302667) (lf 126455514972206) (lf 1302667) (lf 1302667)) (node (lf 5436416071) (lf 1130507971215212582) (lf 5436416071) (lf 5436416071)) (lf 17248936113) (lf 3391869)) (node (node (lf 3825541157) (lf 1117012562409111606) (lf 3825541157) (lf 3825541157)) (node (lf 114912858316945) (lf 15235481704) (lf 114912858316945) (lf 114912858316945)) (lf 7986798679) (lf 117656670355510))) (node (node (node (lf 1204363) (lf 1026938371845161046) (lf 1204363) (lf 1204363)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (node (lf 122609976598687) (lf 792723698397610020) (lf 122609976598687) (lf 122609976598687)) (lf 3260687)) (node (node (lf 7600842263877932630150) (lf 1135026963469008986) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 140200551866543) (lf 124805710135316) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941731) (lf 1153030369411907652) (lf 1941731) (lf 1941731)) (lf 3473749)) (node (node (lf 14966579343) (lf 117659824472116) (lf 14966579343) (lf 14966579343)) (node (lf 13893214411) (lf 1022424879901212728) (lf 13893214411) (lf 13893214411)) (lf 974931) (lf 1294341)) (node (node (lf 11611234467) (lf 12483035194) (lf 11611234467) (lf 11611234467)) (node (lf 1531287650685304852) (lf 17180360716) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 141303956283609) (lf 927843786880041018))) (node (node (node (lf 319495) (lf 1035953267547095140) (lf 319495) (lf 319495)) (node (lf 93091568025196665124454420) (lf 981902372551442516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1876195) (lf 140748628918310) (lf 1876195) (lf 1876195)) (lf 3293473)) (node (node (lf 3422724115) (lf 11543412780) (lf 3422724115) (lf 3422724115)) (node (lf 55531042021443) (lf 124809066496022) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315693645) (lf 140752388292702) (lf 7315693645) (lf 7315693645)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 9371909858729212428340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027432139) (lf 122052435230780) (lf 14027432139) (lf 14027432139)) (lf 2056403) (lf 11543830572)) (node (node (lf 1062946280693907620) (lf 119860458373196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631495) (lf 1153030365788028942) (lf 122609976631495) (lf 122609976631495)) (lf 2056411) (lf 14362402902))) (node (node (node (lf 1384583) (lf 113260301500470) (lf 1384583) (lf 1384583)) (node (lf 1515577) (lf 9372081016405773746266) (lf 1515577) (lf 1515577)) (node (lf 65427854647335) (lf 140751985311792) (lf 65427854647335) (lf 65427854647335)) (lf 3424567)) (node (node (lf 711652314142883974) (lf 981880382318624814) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 98531217785703672605851654) (lf 17181728800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449927759) (lf 3506539)) (node (node (lf 30239724216359) (lf 786486) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 140754334285892) (lf 113813078204559) (lf 113813078204559)) (lf 7852433461) (lf 981883683873701940)) (node (node (lf 105015240155303) (lf 786516) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794139) (lf 140749836845076) (lf 1794139) (lf 1794139)) (lf 141304358953151) (lf 17046741118)))) (node (node (node (node (lf 286731) (lf 1144027563506122757) (lf 286731) (lf 286731)) (node (lf 1369121227708629008) (lf 15435874400) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232909938767) (lf 14496006176) (lf 52232909938767) (lf 52232909938767)) (lf 3227913)) (node (node (lf 1663115) (lf 113260301647950) (lf 1663115) (lf 1663115)) (node (lf 33539064504365) (lf 15235481612) (lf 33539064504365) (lf 33539064504365)) (node (lf 909421) (lf 140752387293244) (lf 909421) (lf 909421)) (lf 3227975)) (node (node (lf 1794195) (lf 8486430111093989425198) (lf 1794195) (lf 1794195)) (node (lf 7047094345) (lf 124809066627110) (lf 7047094345) (lf 7047094345)) (lf 15906513073) (lf 3506557)) (node (node (lf 7046897705) (lf 1144039658134208566) (lf 7046897705) (lf 7046897705)) (node (lf 941365585509941392) (lf 140754334498910) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130791) (lf 125353251864630))) (node (node (node (lf 1597587) (lf 1144031962157006934) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 1004422578034032798) (lf 8191183121224739258404) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227925)) (node (node (lf 3288473615) (lf 1135033560538775654) (lf 3288473615) (lf 3288473615)) (node (lf 139650796044462) (lf 124807723646996) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958115) (lf 936857581124190278) (lf 1958115) (lf 1958115)) (lf 3490135)) (node (node (lf 122608365592719) (lf 136351522422836) (lf 122608365592719) (lf 122608365592719)) (node (lf 13893198019) (lf 118759604838456) (lf 13893198019) (lf 13893198019)) (lf 679987) (lf 112160790339660)) (node (node (lf 12550791339) (lf 138550948364346) (lf 12550791339) (lf 12550791339)) (node (lf 12618104422856248672326) (lf 17181638668) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1153058410315284664) (lf 1026922978548154426))) (node (node (node (lf 1368199) (lf 1144039658738401380) (lf 1368199) (lf 1368199)) (node (lf 1098979476296319140) (lf 138546787385428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1876069) (lf 8191246172719034187814) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 14161207443) (lf 125355869110316) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 138001057775648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005) (lf 3424613)) (node (node (lf 88255274414891845003001860) (lf 9371972909123995729972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535523139599) (lf 16845176892) (lf 44535523139599) (lf 44535523139599)) (lf 1728691) (lf 11678031918)) (node (node (lf 129754184655012) (lf 136353133035596) (lf 129754184655012) (lf 129754184655012)) (node (lf 9076798002144061571222) (lf 999877189581914126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347516) (lf 1106016))) (node (node (node (lf 1384581) (lf 12483543098) (lf 1384581) (lf 1384581)) (node (lf 11511025036863824265240) (lf 16845135932) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 131407143297191) (lf 999900278654730296) (lf 131407143297191) (lf 131407143297191)) (lf 3309881)) (node (node (lf 963857191810515078) (lf 1135002771930923054) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 118211393167559) (lf 1022418281489170468) (lf 118211393167559) (lf 118211393167559)) (lf 7449731119) (lf 3391859)) (node (node (lf 127005338427555) (lf 16912449590) (lf 127005338427555) (lf 127005338427555)) (node (lf 8781587041621250719886) (lf 140752723689542) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980549861) (lf 1144013270459334708)) (node (node (lf 131403519221903) (lf 16912449620) (lf 131403519221903) (lf 131403519221903)) (node (lf 1558312547588464714) (lf 140751447654420) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 9445881521099734106302) (lf 112159246516300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926265428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686313) (lf 126459138850916) (lf 11879686313) (lf 11879686313)) (node (lf 12913288357382577635406) (lf 140750776483872) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3195149)) (node (node (lf 9961448974183116652550) (lf 139648580960340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1423171021246464044) (lf 78071969841166) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 909411) (lf 972891881472655422) (lf 909411) (lf 909411)) (lf 3457357)) (node (node (lf 14698143891) (lf 918833285130797108) (lf 14698143891) (lf 14698143891)) (node (lf 14027399365) (lf 96763667513392) (lf 14027399365) (lf 14027399365)) (lf 130857723101360) (lf 3408255)) (node (node (lf 11879653541) (lf 1135043453861691446) (lf 11879653541) (lf 11879653541)) (node (lf 5704933395) (lf 90162369560588) (lf 5704933395) (lf 5704933395)) (lf 16577781975) (lf 138547525812278))) (node (node (node (lf 172037) (lf 1035947770123173978) (lf 172037) (lf 172037)) (node (lf 31339638579221) (lf 9150548944137946316878) (lf 31339638579221) (lf 31339638579221)) (node (lf 193520556818512) (lf 1153025969217847332) (lf 193520556818512) (lf 193520556818512)) (lf 3211543)) (node (node (lf 5435957261) (lf 9297942734051098345516) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 138003608223764) (lf 4765294659) (lf 4765294659)) (node (lf 1859787) (lf 999907975907491910) (lf 1859787) (lf 1859787)) (lf 3473755)) (node (node (lf 1297089471455625232) (lf 9371864822732938641460) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1679437) (lf 124807723647036) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 119857371734106)) (node (node (lf 1417261) (lf 8043744288718243676218) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 140747018076174) (lf 119311441748167) (lf 119311441748167)) (lf 1153058410180837560) (lf 13825515598))) (node (node (node (lf 204807) (lf 1144052852273938437) (lf 204807) (lf 204807)) (node (lf 31339772796967) (lf 981902372954128470) (lf 31339772796967) (lf 31339772796967)) (node (lf 107598678076771388835266596) (lf 140751985229862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457327)) (node (node (lf 10182981044251920580612) (lf 139649520484396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412634141899923931268) (lf 138001997414432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941677) (lf 3408231)) (node (node (lf 125905692598437) (lf 12482723894) (lf 125905692598437) (lf 125905692598437)) (node (lf 43435743043599) (lf 1022424880303865918) (lf 43435743043599) (lf 43435743043599)) (lf 8121131109) (lf 1135002772669693998)) (node (node (lf 34637904994319) (lf 117661569302606) (lf 34637904994319) (lf 34637904994319)) (node (lf 136903762043081) (lf 17180131348) (lf 136903762043081) (lf 136903762043081)) (lf 1153060609606975724) (lf 15436128358))) (node (node (node (lf 1646737) (lf 13825720398) (lf 1646737) (lf 1646737)) (node (lf 101716906541208) (lf 124804636262412) (lf 101716906541208) (lf 101716906541208)) (node (lf 1071983720075411622) (lf 8191246182614638837816) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473723)) (node (node (lf 3825410071) (lf 8043618181331607306286) (lf 3825410071) (lf 3825410071)) (node (lf 127008023044291) (lf 124809066610724) (lf 127008023044291) (lf 127008023044291)) (lf 1958063) (lf 3375481)) (node (node (lf 1035923583082487942) (lf 1135020364117164086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 1130525566220091472) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 442375)) (node (node (lf 7010555477762724118670) (lf 125358687682646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1827035) (lf 1153012774138593302) (lf 1827035) (lf 1827035)) (lf 17249067257) (lf 1117004866834595916)))) (node (node (node (node (lf 1138823) (lf 138547525812308) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (node (lf 140202699612367) (lf 6789149506826970382372) (lf 140202699612367) (lf 140202699612367)) (lf 3326221)) (node (node (lf 113810124955787) (lf 1144031963700510806) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216705591) (lf 140752723230734) (lf 69823216705591) (lf 69823216705591)) (node (lf 811083) (lf 1153043563148984382) (lf 811083) (lf 811083)) (lf 3260753)) (node (node (lf 10671546511) (lf 102266661453876) (lf 10671546511) (lf 10671546511)) (node (lf 5302231115) (lf 140752723509296) (lf 5302231115) (lf 5302231115)) (lf 974965) (lf 3539327)) (node (node (lf 3154485291) (lf 113262180548666) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 140748494503948) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583224) (lf 12482723847))) (node (node (node (lf 1613957) (lf 125353386082400) (lf 1613957) (lf 1613957)) (node (lf 33538930286613) (lf 9298140911126400680014) (lf 33538930286613) (lf 33538930286613)) (node (lf 827491) (lf 828753594928267302) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 14026940559) (lf 981879282806997036) (lf 14026940559) (lf 14026940559)) (node (lf 14161600707) (lf 82470016352278) (lf 14161600707) (lf 14161600707)) (node (lf 1663147) (lf 140751985573968) (lf 1663147) (lf 1663147)) (lf 3318163)) (node (node (lf 11476967587) (lf 1116991671688134708) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 124808529051708) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 138549069406332)) (node (node (lf 33538124849165) (lf 9372080998813587701818) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110881943) (lf 1153018271159943182) (lf 122610110881943) (lf 122610110881943)) (lf 1007707) (lf 1106004))) (node (node (node (lf 79791760605869320014184452) (lf 11678236718) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339772698647) (lf 1144031961552781398) (lf 31339772698647) (lf 31339772698647)) (node (lf 1099004218327990436) (lf 1153025970023153712) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424565)) (node (node (lf 10256777027746147745798) (lf 98967723868206) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630279) (lf 16846094368) (lf 1630279) (lf 1630279)) (lf 16980484269) (lf 3309929)) (node (node (lf 8412526037914533249156) (lf 13825065014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122609573945547) (lf 1022431477776384068) (lf 122609573945547) (lf 122609573945547)) (lf 8389566549) (lf 12080021511)) (node (node (lf 91277957943849737030778894) (lf 138552290541646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136354006220952) (lf 140748494503956) (lf 136354006220952) (lf 136354006220952)) (lf 14093884496544902398014) (lf 16912449541))) (node (node (node (lf 7379454317793767374980) (lf 1294432) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1116994424494424216) (lf 124805710135308) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 57731273498697) (lf 118760006991932) (lf 57731273498697) (lf 57731273498697)) (lf 3309885)) (node (node (lf 12416393367) (lf 11677630510) (lf 12416393367) (lf 12416393367)) (node (lf 8486466154191170060422) (lf 1022418281623388198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718415) (lf 3506553)) (node (node (lf 3288670247) (lf 1117010363385823286) (lf 3288670247) (lf 3288670247)) (node (lf 12396576851988690042896) (lf 140754334384208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147447) (lf 113258623778870)) (node (node (lf 8781505959783715618958) (lf 139652339056726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16913219788) (lf 1153025968278323222) (lf 16913219788) (lf 16913219788)) (lf 3195139) (lf 963883579015348302))))) (node (node (node (node (node (lf 286727) (lf 1035941173053407310) (lf 286727) (lf 286727)) (node (lf 11215841098488869093392) (lf 138553095848026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690001999) (lf 140747555536918) (lf 53332690001999) (lf 53332690001999)) (lf 3383707)) (node (node (lf 11476787339) (lf 17046945918) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909034) (lf 124807857881100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13282128667113555558440) (lf 140751447654460) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227973)) (node (node (lf 1532063) (lf 136351119769646) (lf 1532063) (lf 1532063)) (node (lf 7047028807) (lf 1022424878693253158) (lf 7047028807) (lf 7047028807)) (lf 16040730801) (lf 3416479)) (node (node (lf 7046766629) (lf 1135026961187029046) (lf 7046766629) (lf 7046766629)) (node (lf 14027448521) (lf 17181638755) (lf 14027448521) (lf 14027448521)) (lf 7986798647) (lf 117656804573238))) (node (node (node (lf 1335435) (lf 1035945571099918422) (lf 1335435) (lf 1335435)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (node (lf 140202699579551) (lf 1153018272636338212) (lf 140202699579551) (lf 140202699579551)) (lf 3326223)) (node (node (lf 7600842271574581174406) (lf 1144034162723766362) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 140200551866527) (lf 124806918242324) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056429) (lf 936856481612562500) (lf 2056429) (lf 2056429)) (lf 3490133)) (node (node (lf 14966841503) (lf 119858847760436) (lf 14966841503) (lf 14966841503)) (node (lf 13758980291) (lf 1130517868027969592) (lf 13758980291) (lf 13758980291)) (lf 974899) (lf 1294469)) (node (node (lf 12550774955) (lf 125356808634426) (lf 12550774955) (lf 12550774955)) (node (lf 1531287650685190164) (lf 140750239547404) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 136905641107641) (lf 102263641767994))) (node (node (node (lf 581639) (lf 1035953267681312868) (lf 581639) (lf 581639)) (node (lf 101167217918116) (lf 1135024762163740756) (lf 101167217918116) (lf 101167217918116)) (node (lf 1892579) (lf 7231979452087373643814) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 5570207763) (lf 117659287601196) (lf 5570207763) (lf 5570207763)) (node (lf 46734412161093) (lf 1130525562327777302) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693613) (lf 17181638760) (lf 7315693613) (lf 7315693613)) (lf 3514795)) (node (node (lf 1351717) (lf 981883681256456244) (lf 1351717) (lf 1351717)) (node (lf 14027432133) (lf 138003608223804) (lf 14027432133) (lf 14027432133)) (lf 2056371) (lf 94567060373548)) (node (node (lf 1062946280693907620) (lf 13690994764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653068487) (lf 1153035863346249742) (lf 135804653068487) (lf 135804653068487)) (lf 2056379) (lf 14630821978))) (node (node (node (lf 1646727) (lf 126454441230390) (lf 1646727) (lf 1646727)) (node (lf 66524279136309) (lf 9372081021903331885156) (lf 66524279136309) (lf 66524279136309)) (node (lf 108203214782563847118798918) (lf 1153043562209460272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 7895918115861830975622) (lf 95663954509870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821732469624815622) (lf 17181925408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449927727) (lf 3285391)) (node (node (lf 56628540203047) (lf 15301640246) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 1130517868967493702) (lf 131405532684431) (lf 131405532684431)) (lf 16980582645) (lf 1026919680013271092)) (node (node (lf 97318524477583) (lf 15301640276) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232909905995) (lf 14496006164) (lf 52232909905995) (lf 52232909905995)) (lf 141304358756543) (lf 17046757502)))) (node (node (node (node (lf 548875) (lf 1144027564110495822) (lf 548875) (lf 548875)) (node (lf 11879702701) (lf 16643981408) (lf 11879702701) (lf 11879702701)) (node (lf 69825364451415) (lf 17180360736) (lf 69825364451415) (lf 69825364451415)) (lf 3260681)) (node (node (lf 9887652990688889487364) (lf 1026933975342153806) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860085) (lf 124809468690444) (lf 68723570860085) (lf 68723570860085)) (node (lf 893027) (lf 17180721212) (lf 893027) (lf 893027)) (lf 3260743)) (node (node (lf 1532043) (lf 9298086850338686091310) (lf 1532043) (lf 1532043)) (node (lf 13490512069) (lf 1130525563401519142) (lf 13490512069) (lf 13490512069)) (lf 17248690353) (lf 3539325)) (node (node (lf 11342766245) (lf 1117019159478976566) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 17181728872) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 126452763508790))) (node (node (node (lf 1597603) (lf 119855827910746) (lf 1597603) (lf 1597603)) (node (lf 837768498751226002) (lf 1135020364117213262) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1144036915530088606) (lf 1153022670682914852) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277077)) (node (node (lf 5435957263) (lf 1144040759793533030) (lf 5435957263) (lf 5435957263)) (node (lf 139650796044446) (lf 124808529051668) (lf 139650796044446) (lf 139650796044446)) (node (lf 2056431) (lf 1153035867104346182) (lf 2056431) (lf 2056431)) (lf 3359067)) (node (node (lf 999903581552427150) (lf 138550545711156) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 14698537163) (lf 1130525564609478712) (lf 14698537163) (lf 14698537163)) (lf 111830139851395718072385586) (lf 113260301967438)) (node (node (lf 12550758563) (lf 139650460008506) (lf 12550758563) (lf 12550758563)) (node (lf 12618104422856248672278) (lf 140752387293196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445854497302812229816) (lf 1144016568994218042))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 1630343) (lf 1630343)) (node (lf 134152566751396) (lf 1135033558256894036) (lf 134152566751396) (lf 134152566751396)) (node (lf 57731139018789) (lf 1153030367398641702) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 1466515) (lf 126455380754476) (lf 1466515) (lf 1466515)) (node (lf 125907840311491) (lf 6644269088) (lf 125907840311491) (lf 125907840311491)) (lf 1941733) (lf 3457381)) (node (node (lf 99517413499043) (lf 9371981916323250487348) (lf 99517413499043) (lf 99517413499043)) (node (lf 52232238784583) (lf 17180680252) (lf 52232238784583) (lf 52232238784583)) (lf 9224480056518695862450) (lf 11678048302)) (node (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 1153043559927758862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436586065756220) (lf 15301910628))) (node (node (node (lf 1646725) (lf 927843788423544890) (lf 1646725) (lf 1646725)) (node (lf 11511308765289616048152) (lf 124807724097604) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135805189808295) (lf 101162049568824) (lf 135805189808295) (lf 135805189808295)) (lf 3359035)) (node (node (lf 1253401) (lf 102266258800686) (lf 1253401) (lf 1253401)) (node (lf 127008023060679) (lf 90166597746724) (lf 127008023060679) (lf 127008023060679)) (lf 1958119) (lf 3424627)) (node (node (lf 783718705347707014) (lf 17046683702) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8781650092566125297806) (lf 140754334302278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980549813) (lf 102263507337270)) (node (node (lf 105015105904807) (lf 17046683732) (lf 105015105904807) (lf 105015105904807)) (node (lf 1558312547387064394) (lf 17181638676) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 9445881521099197104318) (lf 1026932874287022156)))) (node (node (node (node (lf 1138821) (lf 125353251864660) (lf 1138821) (lf 1138821)) (node (lf 11879686289) (lf 136354743648356) (lf 11879686289) (lf 11879686289)) (node (lf 122610245099727) (lf 140751447654432) (lf 122610245099727) (lf 122610245099727)) (lf 3244301)) (node (node (lf 9961593089371192508422) (lf 981902377114878038) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1423205656064065580) (lf 1022424877082640398) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1007727) (lf 1153035866567475262) (lf 1007727) (lf 1007727)) (lf 3457359)) (node (node (lf 14698143883) (lf 963869282075590708) (lf 14698143883) (lf 14698143883)) (node (lf 14564270277) (lf 124806381404208) (lf 14564270277) (lf 14564270277)) (lf 1153052362329948336) (lf 3441023)) (node (node (lf 12416524453) (lf 1144050653250650166) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 17180033036) (lf 6107619411) (lf 6107619411)) (lf 2039929) (lf 139647037456438))) (node (node (node (lf 303109) (lf 1117012563415990362) (lf 303109) (lf 303109)) (node (lf 33538661834773) (lf 9371909873022863589454) (lf 33538661834773) (lf 33538661834773)) (node (lf 193520556818464) (lf 1153029267752779812) (lf 193520556818464) (lf 193520556818464)) (lf 3227927)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 15234564116) (lf 13356277955) (lf 13356277955)) (node (lf 1859755) (lf 1153043563685855302) (lf 1859755) (lf 1859755)) (lf 3490139)) (node (node (lf 1297089471455625232) (lf 9371873829932193398836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535388921925) (lf 108858295500860) (lf 44535388921925) (lf 44535388921925)) (lf 2007251) (lf 125354929872996)) (node (node (lf 33538393350181) (lf 9298122885732774887482) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441748119) (lf 1153011674090078222) (lf 119311441748119) (lf 119311441748119)) (lf 2056315) (lf 13825531982))) (node (node (node (lf 598033) (lf 1144052852273938439) (lf 598033) (lf 598033)) (node (lf 31339772796951) (lf 9150566962934502342742) (lf 31339772796951) (lf 31339772796951)) (node (lf 1099008066820260036) (lf 1153043561538371622) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211569)) (node (node (lf 10182981059645284720644) (lf 8043699245025388494892) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1026930679425286276) (lf 124808529051680) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484325) (lf 3424615)) (node (node (lf 125906229502117) (lf 981886979388424246) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232104501263) (lf 138003206357054) (lf 52232104501263) (lf 52232104501263)) (lf 8121131093) (lf 98964972421172)) (node (node (lf 25841409253391) (lf 119860592590926) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903762043033) (lf 792723697592205332) (lf 136903762043033) (lf 136903762043033)) (lf 2089087) (lf 15436144742))) (node (node (node (lf 1384601) (lf 1294420) (lf 1384601) (lf 1384601)) (node (lf 136351858458792) (lf 15233974284) (lf 136351858458792) (lf 136351858458792)) (node (lf 1108012517094375590) (lf 1153030368606601272) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506491)) (node (node (lf 2214797333) (lf 837765194645454894) (lf 2214797333) (lf 2214797333)) (node (lf 127008023109831) (lf 124805576458276) (lf 127008023109831) (lf 127008023109831)) (lf 17114718439) (lf 3408249)) (node (node (lf 1035923583015338118) (lf 136347495596086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412365) (lf 124808529248336) (lf 53331750412365) (lf 53331750412365)) (lf 8523817079) (lf 1105974)) (node (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794253) (lf 1153018271696814102) (lf 1794253) (lf 1794253)) (lf 17249050873) (lf 1135019265344110668)))) (node (node (node (node (lf 1204359) (lf 139647037456468) (lf 1204359) (lf 1204359)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (node (lf 122610245034143) (lf 7010510435711887654948) (lf 122610245034143) (lf 122610245034143)) (lf 3162383)) (node (node (lf 113811198828687) (lf 119857371414618) (lf 113811198828687) (lf 113811198828687)) (node (lf 69823216705583) (lf 140754333843470) (lf 69823216705583) (lf 69823216705583)) (node (lf 614443) (lf 140750239891518) (lf 614443) (lf 614443)) (lf 3342673)) (node (node (lf 12819095703) (lf 112162266251316) (lf 12819095703) (lf 12819095703)) (node (lf 6107537483) (lf 140754334122032) (lf 6107537483) (lf 6107537483)) (lf 958563) (lf 1105925)) (node (node (lf 3959791659) (lf 12482936890) (lf 3959791659) (lf 3959791659)) (node (lf 981902380672499858) (lf 855775192826560524) (lf 981902380672499858) (lf 981902380672499858)) (lf 13872496543863466164280) (lf 12483354682))) (node (node (node (lf 1105927) (lf 126452897726560) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 9371927887421373104206) (lf 31339638464533) (lf 31339638464533)) (node (lf 843875) (lf 7010591501604692099110) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (node (lf 14161633475) (lf 1022424877619511318) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023323630321834) (lf 999913473465630800) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375457)) (node (node (lf 12013838499) (lf 1144013269855010868) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162573) (lf 138002668585020) (lf 59928820162573) (lf 59928820162573)) (lf 2023635) (lf 139648581017726)) (node (node (lf 90673421238059478307651620) (lf 113263388508236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804250415303) (lf 1153022669206519822) (lf 135804250415303) (lf 135804250415303)) (lf 1007675) (lf 14362001413))) (node (node (node (lf 1106053) (lf 1116988375703683118) (lf 1106053) (lf 1106053)) (node (lf 34638307581975) (lf 9298276023513268551766) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003074083391570215076) (lf 1153029268558086192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 118207768879251) (lf 11677384750) (lf 118207768879251) (lf 118207768879251)) (node (lf 47834058006599) (lf 138003608223776) (lf 47834058006599) (lf 47834058006599)) (lf 15906480301) (lf 3359083)) (node (node (lf 8412526040113556504708) (lf 688182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912858300559) (lf 124809066872900) (lf 114912858300559) (lf 114912858300559)) (lf 8389566517) (lf 12080701492)) (node (node (lf 97318524510375) (lf 139651802185806) (lf 97318524510375) (lf 97318524510375)) (node (lf 1117012018962432152) (lf 855775192826560532) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 14093884496544365527102) (lf 16912523388))) (node (node (node (lf 1138699) (lf 15302115428) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 124806381305868) (lf 1531963) (lf 1531963)) (node (lf 57731273498665) (lf 140750239547452) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 14563877015) (lf 117659421818926) (lf 14563877015) (lf 14563877015)) (node (lf 8486466157489772093574) (lf 91266109374502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718383) (lf 3187075)) (node (node (lf 3825541159) (lf 1135024762163740726) (lf 3825541159) (lf 3825541159)) (node (lf 12396644407632502259728) (lf 122060287008862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8523800679) (lf 113258757996598)) (node (node (lf 8781505959233624260750) (lf 14630518874) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 1153030366324899862) (lf 1826911) (lf 1826911)) (lf 3227907) (lf 981897974504865797))))))
set_option maxRecDepth 524288 in
private def p22771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec67e4d998076083c0d181c694b7017452d8092988701a40368218988313c42f64c1d807600f460e8c43089e31026cbc4ef08e536562138d5c8d5f1abc38986bf0869363e222856908ad1b3e37486ce8563170c2e381e90561363627184668c1b1bcc306805c97c7363c02e4b918d9a1bec3844b6f81fa01f2319c6ff0c651bb638386ed0a5d2d965b288bf051e22da5b2c291052624725a6c8b3052223ba307c60f00b9297609988ed91da18da315c7010c55296e371860a94ab190409b4a418186037251bc5c314aa28ce51984010806101451b4a33946629042068a5c9467103c2088a3294ab17142e18a5b14c228e651c841314a9296e2e285c3146228fe52d8407147d28c6204840b14612ce620789f2962703fc072461597c6185233cc679144d2c163408a268ccb1bec3324b038ac61bbe37d86ef0a5d2bee31e861f8dfe187a476c6f30c811a0634089ac8dc71c0430a4681853a25b233cc29d053e23b21f3cb031b36150c29d84af0a66144c28885ad1b2a066405f83e70cf201f4682804f08e616dc42843e787ce19e601d803d17222bec2278b6487cf156c26180bf0a6614ec2d68d95087a0f9a2dbcb911626118c5b743e7895e150c29d8d0508e6066403e85c50b8616dc2e387e70f3e1f2c3eb84e30afe2c141078d8d0e8a0a640cf82910eee088468c86750ce619e437486fb0d021b8c377871d094214bc1f385e0960b170c3f385c70f3e1d3c14f82ad0eee059c5824b039b36150c29d84af0b8e14cc6ca8d970a26144422b85ad08b2066405f803d00fa341402784730fc61e7c3eb8b0305220a3c3a281570ebd2c0e5a68b0308c62ce26cbcd9b095e365c6cc81990a25366e29d84af0a66144418c85aa9b3336546ce8a190b8e2d4c6cc82171b35367625d85c714322d4c0e48d9b934e0a444664d998f9e1f4403e4d978a7614cc2d64d958a7614cc2d581010b5920ce16183a2906320cc418807c9b271a841d24d9199ba198a307c60f01aa1b9c3174d8f8c1a1bcc34d4d8d897612bc682807d009207fa6c5c0bd00f93626080807c9b0f286426588cc8507067c14882829b0b083c27a81fa9b0703d41d74d81999e157424885ca9aff19e434086b89afb170c2c884f70bd935ee2df829d0c0d33c667886ae9ac335842f646ab8df61aaa6bcc101033202fc03e4d778d0219e26bac6e90db134662df829d1a311c4617b84708bb71c4433785bb0bb6149c1404d738d8210da6b8ccf30e0535be1cb840107d135b62e385d50a720a2a6b5c57f09c61762693c3dd1a4d34de0cc827c8dc30e0c1b646b18d621b8469b4d6986ea14426b3c6431a1f343c02e46698de619a2336c6bd0cd935961cb83ae9ac7134c2884d618a820a2a6afc6e30941357627885ea927b164c2f547058aba24f2300c6010e09347e2de831f0992347a6adc1ad097d35661928d57813e0dba6aac5c7035a0a9427f828b0a8217c26a9c4df039135460d381c89a9f1c4c3574d278b7a0fb41f584991a4d177e2dd85de9a9b13a42ef46c589e217ba303c5830bb90f762dc87110e2a181c30087030d620f72302c6050d890f761f683eb092214842e543d987b201e41ee4d4b8b8e0a9c2f843d1813608621e5c3d10a7e0f2a6a4c4eb0b76160c15085da9a8f0cc419680309a8b16ec2e586031a8716ec2bf84e30bb5350621f846a9a7f0c946904d3d8be617b269dc18f08b134e6223844b02e134de1f4852909411b7e30386df0941194e25081db0dc21c1c3294d3589421c0c38986de8d6f181435b4d33899234c620885bb1a5e172c38186070d5e1c446724d2f88220c8c27485bb0a3a14842ec8cef07d134b638386b09a570cac19380309a531764677ccef0d611b5e36b87169a4f14942ec4d258892112c0184d238b02104c2ec46958dd21a52690c4df1a0d347e38a86010d621c4430387030b9614841f44d1d8b76176a68dc4450ada135c22c4671888a136c68346039a261c421aac43f0ce219d430086030ca61b5437181dd08d60d5425046d78df61b5a13cc2790941346611082809a2f068411082868bb316ec2ec46938d5e1c4c3494d158d5e344e38987028cab1ba432a4d1182de13ec0b94d0f8dce183a635c2b705f5094601d818f02760572123c2470a7209425f3c04d032207940b74be38e0218fa1ddc0b1026108de112828a846708cc11a823718d508ce5f3823317c50ece1d983bb0a9d11b6223846d097d343602782bb064a0be2685cd07097e171408d4d09828206ca683c5c7034e12fa682c04d032601f21e3c329097d0f161e383c50a9d340e13d82750ad6093a680c7070da9191e380864699ff063c026813b02e5000600780030002017417186090d171bfc34545d38c0e1c0c2e94cfd834e072a67dc5c109ae15b42ea4cf980e20f6a67bc391075933d62808372822b045408b803099e71c4c3374cf18e261afa677c6010e290d0e1bb831d068533b6178803099b310f42b184c719b133ae112824e99d3111422b4ce7828e08040df4ce58b7613a419185d90a4a0fa2671c3170b5533862af84cb0526173266fc71519bb1c1c3384cdb843e0a0266cc14908a9335e2dd86af0d62181c30087030e2a172c24685d899ab128438a82798e0e1b8213bc27900ee09da669c55309921732668c2210509333e2de839307d1333615b830f0ad20b5a665c7130e21) (q (ReplayFast.packedGroup 6 0x6540b04da586460fa26cac3a31b1b1a8c3594d818aae16626b7c60b0cb608326b0c4c91a89357e16584509a7b06841434d17888a33a422d85330ae2065425f81c102b1344e27e85ea99cb1aac1d64cd1833a1b321b5c4b106d5315662a84631965333e15b82fc94b71adc1f44a41863e333a389c03314b51c1e0248da48e0316e46c04457888a115a37fc5c31ac11bee2088ce4803716fc00d46f980862902379c43f1b191bc62e18d948dd716ec68942838b7e0a0a374c5bd1add1b9e26f81ca8dcb170c69e46dd8536345a303c5bb0c0d114621e845081a700d40694467887e119a0a6c0370299052e01b814a859b00e4166408f8066023a048c0330121024e019809281bb010c06e40db8086036a04ac0410129025e02080968133010404c4169808a05a206bc03501ad05ae022816a81ab00d406a46d38b7e3342172c04705c90b9e02382e685c7011c17142eb808e0baa174c04705d117762dd85dc88d310fc23446cb8e0e1b2a308c7130c211b1e38986d28cc31c4c33046498dce192230cc6e70c31196637386588c4b1b9c312469d8dce1a72347c6e70d1d005637980148d0f1bcc343464f8de6193a31bc6f30c6d18b6379862c8d1b1bcc34646ad8d8e1ab2353c6c70d4d1b363748d5e8d7b1bec37c465d8df61972351c6fb0d451a2637d86cc8cff19fc344469f8cfe1a7a348c67f0d211aee35e86dc8cfb1af433e465b8d7a196a325c6bd0c9517f638085fc8d0b1c0434245fb8dfe17ea326c6ff0d75184e37f864c8a5f1bc429746118dd614ba250c6e509410176309805c8c17184402e46098c1601722ffc60900b900562ff80148bfb17f400a4d4d8b763532140c5bf05010a1e2df8286850b16fc14245cb8b72172a2e8c5b90ba1334e2dc8cd28bc316ec2f043ed8b7a0fb21f4c5bd07d10fae2de83ea87df16f41f74453887a114a22ac43d08a90aee02782ba9627012c58947b58b861ed2620c5c31881365e2238d96983f0e0c60f4afd89a62bf26a8c4df1aa10f9e2e083e69b0b068c6c246c58b861b126aec5c31ab924f62e1893c9a2301346884d3b888a34ea635c04f18d5348e2748d22846f171c11b416f809a05ba0b8c04d02e105ce026817282ef01340bb42fd809e0bf217dc04f05f50be602782f885ff013c17f45ed8b8617b22f7c5c30bdd17ae2e185ea8be3170c2f84175809a05d20adc03b02b5051622581448583112416040a58092029223cc44708f1039e02580e681d3012c07440ed809603b2075c04b01d5029e02480a68143012405040a38092028a072c04b01c91166222845888bb111422e4477888e11da23ac44708e911ce223847288e3111c2384159807605620b0c03b02c1057601d815c82bf00ec0af42d5807a0b52169c03d05a50b6601e82d885af00f416b42db807a0b6a145c5c7051533862dc8ce088b7111422d445f888a117a2eac5c10ba90d7e024835e99c716e46714bdf80762f7a6d3c4cf1b1d366626a8d989a73013469c4ccd807a33325cec1bb036e2e722fdc5fb002936960508087011212fa15ec2fd08920af42a74d01896e06c40d7854f073b0e6c1ce803086bf02f41af8d0085770aec17d4d9b8a6a14f42d54d018112028a671c5bd0b7e26e266dc5690b5506fe2638149037d311e2c784f30e23111c38845b58b6a30fe02783ca88af15a467184568b6b163c1e583cd057a0bea2d9c5b30a6216d2610c10104e9307e279832506dd2f7e032802102b92bf627983830a2d0e1e27983870a21174e2dc85d295d310fc273858715d12a960d0829f15492ba60b38468954b13ac2edc5b90bb51b662ad84c30b9b16e42e6466f888e369200bc7df0b7200f46c783e7002e366436c87cf0eb61d0c261855b0ee60d543cd819f052219bc3da87e50ba634623dac58b188119be1108d990e860a440cf803d1b1e1f3c2ad84c30b720a6433746d9802e36643ef803d1b1e00ec3e7874305261ac60a48c328ccf041c393465f8cbe1946374865080bf30cc5f4823f18e1005e01d80170a6a152c02f824f0eb511ae1918cce80bf005c22387d50e9a017c0368d3900d600ec118877304ea059c57e8aa5047e2ba200bc7df007a363c02f8019007601b41f3801708d6175c5ef87cf0e9a1e6c3ad843d09d60a7c0b78773055a36942c182210faa059c6238c1f089e11a436c86e90cce0984132824686ab00ec1aa446b8b7200f46c7805f003201b40b78da517be1f3c3a687e50f361dcc3ea843d0986162c6ae8c410342139c2c3816707fe0aac6ca842908421f043da87c705c20c8c3588d0108d52f7e01d875b06ab15ac6754017807a363c02f801900da05bc6d2801706aa175c035823100da09d402f801902de00ec156874d0f361dcc3ea829f02ce2f7a1aac3550f9d2f7e61f8bdf047e307a1aac7730e9a1f540b3805f00da00640b7803b1b361d0c0a48c20802f017c036801902de36943ef803d1b1e0f9c00b87e50b72162c6ae8c4105320aac21487cf0e9a1e6c3b987d50f6a130c14781a10036139c2c3816706a9173e2dc85ce8037068466d401780da01a41f38d9b04321f942c58d5d09e2310428b801700360fd414484bf06ba0d141994da58b1a365a6d1c4ef0a25344e1cb840f07d5176e2e68d130bb51a5e37486969b43103c2ec466f8502174e2e9866e9b3f0ed42a74d9d8b7e068414d82809b37) (ReplayFast.packedGroup 6 0x16646f584669d9302fc10c4ec79a3a126c1404ec58d7a16726b4cd6906813b0e27785109d8313c449e4ebf8d9e1ad275ec6b70e1a174275dc19f05013ae62028d6a8493150412446cb8d961bda75bcccb1a393ad6114824a9d6707340e4814f035200c2758cccb0bb13abe2af828f0b99392626d8e489a03171c6804ead8aba172a06fc02b004a037c74e40cb819a032c2a746278d22189a073c0ff0782039a755c4a309620d22318c0d304da19b43184ea9806602d42ff4cc78ae2117a1b8c6910c750dae1b583708cb713dc2f842098c16196c1044275863201ec03c827504f5315662a8cc682d3036c00881689d4f06043894ea589fe0aa42f7464b860e1832067c0cf0a9d016e0c7816e80b3016402b805b0296192c318861b0c33034c005808e801b016402b800d00221862751c3c101d13a8630b808e8c33023c30c80d49d330d1c1694e9380160242745c0811d153a0e0698e8301b93a36038838c9d17025c31086e301213a2668e8ced99be0a02667c39d1d3a0f240718cec991306540ae4c85832e056a606cb65125e234c14689ac81fb13cc1c184d301fa14525f3c39907992f661cb8a068b4715ec20083ac8a933224642843318190ac62468d1c81fb13cc1c1832505620dbc1b4854909a6066405d8e930b4612fc0d28e9917ce179423980fc8b47168c562c5c10b8617e22d1c4f307060c94158836f0a9206647498d2103d217d415642b18a92134c1c184f30a2a168c09682b08b470e0c27984d30a2a179c2a4832506da2f642d18ccf1d12171c56282ae9d130c9425f81e11d15333e0cc866f03ca05bc15681410b8e12fa5ecc38309e6134c28a8549064a179c2fc85c1033209ec0388e98953300d401c803717b1152629e844708960e0c26983251d1a13cc28a8ea10a920124096809d02520da474e8cce8a9313cc1c184d30a2a3a842238e8907060c94279836d088e14f42a4830f06020dbc19a8a989d430c94750844508920d2418782d69d430c941b680bb03d2378a158c0bb03d20ac43834ac5864a049c1b74a99869604ac54c448b8c161aec2454a9995322dc45af8b0d170a2b1456d8041015e00e40c080f317c53a7e6f085ce9d3b0e741e646d78afe350c36b86f29d3701c413d40fd864a170c2f385e501fa333e1a483c5861e333a07ec199009e0c9474682f105da01f407e83cd0a6e15341e282d706913a6625f81e1055a341c10c4e978272052a74acab704822bda1e2c04f088a11641e284bf0a9e04f41b7808707393a4e0f480bb04313a462ad8d449d1f0c941a44e8d807a0d22745c325055a0acc2e38e8b0a920a2425f45498892152417e842506de04a41e64e8b861e0d22744c1e502e93a1e2c18e4e9d0b132c2e84e838c5618d2740c1ad046d39fe0c38d0e9cfb154c2e74e7b8aba372273cc4c51ca9186630c862e9cef15dc2ee4e31854a38c273ac5810bb939ce26485d09ce3149424c83e89cdf1c6c38685df0bba1234736c51d0b9539ae27c87118b2a1c42734c1490ac6114a733c28f0035399627585de9cc715742e74e338ade175237fce330dfe1752730c5790ddd397e0d181c89cbb068c25f4e5b8162024a72cc39307d5395e27f82a50be1395616584549ca7055c1274d01844a340411b4e519a8e12fa727c5cb0c06177270ac4f91c2939362b88ce89c2f15a470b4e4b893a0fa26e5c4cb0b95349e2648dca99af335c6934e4982ae11620edc16703b5391e2ca84729c8b10fc2c386ee99a313b46684e438abe173a6ecc2671bb1390630887029acf359c0984e3f80f601dc1f14e3d8afa375a71dc391075d38e62a98db69c6f12f40e440eb81fe03aa71ac325085905d60c981748dff128c25586fe9c6714c429c85ed09660a2a718c4ff035a1bfa717cd1507d938b6112824a9c5715746db8d15148138a61c883a29c4f069c1454e25844a153a711c6a30d7a1bbc1d282350b393886186818d17c72f8c1be4e1f8986156c2e54e1d834e08da70dc14f038938661c98e049c2f163469d4e1585ee0da2709c55d0b02384670584368bd7164427b85ea9c1f335c1f484910932172c30185d89c1b15943774e058aba371c66b83e90e2a3812705c6c10d7e18046658e098b9612342ec4e0799960fa4702c4990bb1380e16e83ac9c030eb416e84709bf71adc1f54d3b88e211dc25184fb1a7637ec0b74dff8c0617326fec6a70e1937ee09d84589bf30adc17c4dad9b6e0ddc6d6870c9bef13142b083910d4b0b2c1d183410d2a1a9260bc6ad0a5d305660b8c1506a22ed26fac685059937ce69683e884eb16ac2b582749be315746db4def8e0e0db26f6c5991bd71b1c37a4de98c021aa2168c4d905a233a26f3c6ed0e29379635b852e9b9f0b2c6e74de3810a02826f0c6010ded377e07e80e49bbb04041f14ddb8aaa11ec2cd4d739b8e35ca6ecc59d0d7a1aca6ebc5531b8e1bdc2ce41fb83f607f40d581729bab0eb435586b29ba706043064dd1835a0a2a105c60b0cb6082a6afc47b098a357a6e7cd951481373638a8d2d1481372e68a85cc9b93132c2e64dc79a5a18043804dc585960e442b083a29b8717f43104dc1810a028a6dfc58b0bd536f618f86e899e333c421b4dbb88a236e61d186d18d4e1b426dbc4c90b9536d62a98db3899236ac6d8cd150b9536be27e893c9b5b181421a4dab872e36a618f83e882c3))) (q (ReplayFast.packedGroup 6 0x68c26a84be9913137c3738c89039135b626e81a71ad937fe6ff8d1c9ef73abc6b88e669d77087c1468eba999f10946674cd58b76335206ac0f701a918c607c8630857b013c15e4ecd8b063b32714c55d1c510d9e214836681bf01ac06f4f79880235ca6e7c5611b9d3dce1108f729ec313dc7b04f6581f23d9278cc0af1e313c861878f209d2f05ec74b4b0181762c02745c0a91d15376e2bc8dda9eef133c76146f981e21be2379c57f0de51bc62c986f08dcb13c437246dd8b7e1b72237c04108dd169e18785a69eeb0c5c77f465b8b22196a6fcc30f1bf10f9e25383e698d70c3c6354ecd853a3b3468c4f73833e0a741404f618b2211c266ac43f19aa350a114c2291ec134ae0858d2a9ee315ec3774ef38be633ea72fc20f1cbd35766bb870f0b9d06a62c58d5c82af15c40ab86e71de606a40d280310452093a7b7cf3d08e10fb620883ec9d1312342498e889b1306646c44f6d8dda198c1304de38a02378a23bc59508ed3dae0ac8e4d02b53da62b484589b8302f41b181251b813d9e280836c85a315c4168461589aa145202cc6150775003600680589ecb08fc06b4f638cb2190a046c58f07a5022e046808b097d3d86113803080b704ec02d4aed856e2bb27afc0bd07193d7627983251eb7134c25f4d918442098c6c882809eb3164c6204d5d8bea3572712c5c71c4917b627f82a90bd93d5e6838d25821e042c6924f5589a60c9460f81e383c632ee05d870699630c741a04a5586220bea0fec0ab14a907d60fe84b303e91c7638e85de97932f2465d835119613d4e27784709ea3133c22c40d1899e116a067c0d1019d3d3e04080a901213d361a78f349e970c4c03e4f498d220172065c5a50b42032a0e6c3b907b5070e0e184ab03993d1e07f8f4587820f6a06ac08100ae1b8c3158091058e03527a1c3a907b13d061b882e69e7f133c6744a9d82b22a740ae4f2f9e5e034a79ec2b7061e0b4a79dc31707b53ce605a833d01213cde2c984231d313cd618282e29e67020405480969e63133c2894f2f8c5618fc09847b58bea1ed23a0c3ab05c51cfe3a0873f00f93cb618c83e08c97011c3254f2b82423c6a30cc6e30c313c9e2c7858d05f93c8615b83c505f213e42394f1b877a03aa78cc353012d3c460ec80949def063c77b460f806a183a77dc1231bc53a6627e85f09b5f154c2e64cf9884636ba1b3c4fd1df617ba0f6c36506ce12fa0f1c1e303da12fa336c60b0cda09b25bbc0c916252cf601480a4964701d467c4b0b8b520f62580c1e702e2009c0524aed862a3a6256bc0851a492abe74a8b4a95570e4c76e4aa7910e21b414e8862945b269414e89648c373c6c5768b2304822a9a23fc5f70ba90a5e26e85350baa17dc23f829709ba14d41fd85d5088a112416c8ad3096e06d40e48a770c36143c56b461b867a02d4049429788fe137425b81b50b92186c33e81cb03923c7411882968d0f08f407c80d28cf703c406180da852f0a5c568447f89ba14d41fd84b70baa172479381cb032a3c74118844508920b645558447089606d4287820f1d4e05c423f8a9116c22ddc058833d0d0d11fe7888aaf017219ec23f8b071e322ab223fc0b90cf60cf423f467b94e629f407b867a88ff02e423f8a730d0f024c790861a88ff111c07b847f14fa19ee02281810cf511fe04986170c5a1a1c069800500261c4c166848508fe28b2555c447088a112416c844b036a2d2c5558b3515060c2c07b80b10a1e083c59e8171067a2c2c5804f2986320f8a753cea716c20c245bb4e9784823a5a793c4dd1e4b12dc0e44f2381ee2aca33dc60d0cf60a5a790c67d052d3c7e01d81ca9e3b11142258c889e373c6c555823b15453c6e11e823f15e13c5e12782769d4f0c341858b5c951302c405c8a88961701147534aaf9e222abc5ae8a89161603dc18580b11e2d3c6607b8f17808a060478ac60d0c12185c30cc62b0c313c4e31180969e2300d401c8aac97032b6c5b8843317013c3e31c80dc9e1b01e403d827c9e17248c49582cb123d3bf6222844b1df93c262278ad29e0f03cc06e4f05816e35ba781c09b06dd3c0624f83ee9b7713141658dba87d710041cb83ea9dff111422482d68413074c104488d868e0c5416a46138c2617fa209c8990826223277ec19702b928e62eb8a3314713bee09183729d47083c2894e498be635725e1c111021a00c254fc5711c9111be021846f17652a7626d8ce88ed303fc751446f808e2f1423783c11795169e15b82d688df2f2c0238bc5008a2eec5e8846f01fe0c4c1ef856b199a169c2b48bb117862efc1288bb7047e113c3b4446f808a2eec0238bc5153e2a745e580ff07820c4c074802d019611bc17e4ef9865e0dba0c9c19302e53bde09d81588b470e5c2d14ef5845606bc1454ef389b20b3c22f4ef1817e0d22286c50d0a0e12fa702c3930822381270ac32507063852777ceb10de93bb62f98ec09d9319bc6d18ec303223b22775c12708613ba62688e329dcf1bd42ce4ee58b020e5c7074d279a4e36aa771cdff0bb1146e1cb8d148a33146c25185189dc3099c63d4d158b9634546d24edf89fa10a46a54edd8d5e369276dc57b1db3172c6f085989daf10642f846c78d8e1c0a76ac39907913b4e17b8595079136862c08da09da3183452a4ecf999635aa766cd770e3a3472765c5f30ba937ae365845288cf) (q (ReplayFast.packedGroup 6 0x27fc1c986ef0c221acc3648a411abe0ffc2f58a0ca08714bc2f98b389a330fe4297ca11134a088429782991f42232c59c85bf0afa155c43e82a9120604244ff83931c8235745058a9f12512ce64d2852f055a346459c90429a3314bc2cb8a110bf234626ffce891bfd41661c982b09a33088414c8fa11f12232a24dc703093633cc68c505783423ada301c6031c3d3ade2e9828085630ac424784951d6e172a82ac717170e1bba829c4ef1c01390621e8e411c3d414617882c09f2714c47c94fdb899e3f6a827c55720913b360cf8ecca09b059c339866504c13f6e7ed8474a08313442b690209da70e6420b8ed29c971c2438186ef1a9e392a814c399082e04247695013834240a27dfc4191f7d3c0678082869f43067c14890311ae20a02297ce530a5d2d6618e8fa08a5f2d644d2852f16730e4c4b28a13053a08842be855720262834820841113b239ac59c5041844216fc7f3cd7b0e2e1bbc24a901a9abf155c6af4ed38b2a0bdc7698fab96ee0f4a5accb5913fd31ce24d828696b30fe45ac452f934a14bc1ff8b590be61b12297cb5918e627fc29785930dc931ce1c9887d12ca08846398d7d141a3eac35486c512ca15f4213842913e63f9c4ec4c738be62d62297c5bf0b2e0f6429789f296b321f40838b5896ff099c6394b5994222dfc50985970bf225942be8557134a088414e8b59206627fc1c982b0a067042443e42b18b721bb437787150e120ac25bfcb7f1f4f2694729c10710f92dfe82689f3072228442dc89650aae08845bf83ff204e196c2a08a0d1c8a1c248188e1f0b9e232c505828f1ca624a25bfcb7f13fe2594110904d13e60e4450885b90aae3e9c2c88a0d1c8a1acc38487009f4f259450885b9209a27cc43e8b7f13fe0884813842913b213c47e690410d652dfe4b28221209a27cc1c8859707b228442dc85570a5e0ffc32d8a0d1c8a40ca297c96504420e442be855710fa10845bf8c990a5e184435686f51f4e096c2ce504d8b26409c213887ca03716f42ec871720361c52825c3911fbd3f4e35185571fa60e9a824c6110d423f7a6c9c557072218446c9466b8d3a19aa823c6ef0d660fa26c6c3a51b1a0fa2822c7171ad5410e1fc89fea0830e442ab8e011f5a2832814c4ed063a1b7a73dc291205239ea7e4c3231f9133966728716a07f02e481ec18d1acd40ee25981c885630ac42e55039831a18c281bc4d5039140d623d8e689133103c44c4e018af60e443558e00a0671c246db83f7138d40c61488e7a9abb0a3c6ae502f8e12387a580c19116013a8e26d84f51d4540b626a8e5e8d131314344502b8b26153a814cd710505409e27885f0a04b00ec127502389fe395276bc41d1d3139562c98ed68d1309942ab86891caa051c1234cd589c633526e6cdcd0bb940862778f6e8ca710fc27381670ca534a66948a409edf3dbc6744d69898a0b2c18f84f109a239241ff8a410d6a1a546b4501f8d6e290280ec41108d5406e3778d2d1c95406627983830a29405e04f8c1ea02b13ac68e4eb79d6e1c0a809cd431f561c52808c12f010a02926aecd5d0035356e27a8d5a9efb13d47be500f862e0f8a806c3cd07960e6c17d500b83220862689c41d1a254026213839e9d8b3b143845007854e17ba802c4231c29400e2c984271a953566278842907063562800c2251ff53d5e1c18e8e9aa7083c0d18d52829f069c7ab86e7029e34aa515c4c9145533c62018cf11fd93ffe1548ffd88523a627fdc2a51ba13fe627b84709cbb137414b8e5c85b70c5c16d4ff786ea0daa7f4c59309fe3fa27fac4270be13fce214865a9fd3109c7f44ff186ee100c3578a4088bf00f401d845e9fc70b0c7f14fef81fe0f4a7f6c40308d53fae27f8fe9855217c26e7c3931b9d3c367868ddc9fcf0b841d64fe587223e9a7f1c6a307453f8621f84e506461b32730c43f1cc1339e267851519ce11627efcfd307453f7608382b29fb73cf46744fd987223eb25f3c58f17cd3f5e22782cc9fab0c343064fd3858633a21bdc30d06f53f462c684709f9f14e42a085b09f9b10342354fcb863a1b327e4c4ed0d993f1e026804f08f13f1603d81709f873f0c38485ce9f8715f47624fc1827605c27dfc5931da93ef604b8afb95f604ca7ddc2990cb53eb621f8fac8da30cbc6ab44558da211527dcc3a30d4e14ba7dbc43f09ca1b327dac3990a9d3ece2ab8fae9f63155c7cc4fab8aae3eaa7d7c57b0b313eb62c286ee9f5710fc2bc8f8e828b089c0a24ec58aae3b120a2c1a502893ea601d81c29f4f15ec1d7411b805a046a729c5711ca53e962548514878f134c1e34fa380ee01c410c4fa1899a1b327cfc19904310ae615c83329d3701cc74d4f6d887e161c0b38f6c87df0e4c18f83ee9f3b066413d4f9b8b1a11ca7c8cce91f220b4a151c2a31d01385e2b48e1709b3116422e830f056e13641694f998af616726f7c4b3096e12f46f74f9787260fba7cac04b009204ba15fc2bf073d3e4e77b84589f2301ec0ac84589f1f16f41c986ec9f1b09ec1264d578a02355a6f9cda1072e103c6f987149f17135428b42498a62092270dc1a51c353e2627a820f1f0f135428949778aee160c4bb44538986156c2294d2186523482681c03b00da01ac68182469c5f0c7c7178e1e9f0b00c47c1c04f1ec105160a781449f03134437285310ba93dfe23d8ae89efb) (ReplayFast.packedGroup 6 0x28bc3844e558e22058c4fe4e539a5a1ba26f0c571209d0ec60238043076133d63848571145f1a8c729416382c633d41108de109e2395413f8a2f09e2395414c8fa11fd240b442d4a4f949e387a22fc4d708bd3976036803b00d609ec1234de182c633d420c85931c923766084888499eb058c3888109110d32c6165866296ff1c2c34a866294d311ec6af86cb1b01293e23d8dd890ab027c67a466386ee32c2330cd711b39116e33186b284c3155c3318a4f0ddd058e2ab816310aa290c278845b0b260884493826112020a6c7d088c9153e280470f86c70e12280c5bf826508e6016c123426190aa116c534416390aa116c2ab84f10b26170c2be822104fe281c2f986e509a21bc414c8e330556249c133859d0dee1bd466e86611d7609844648163041e39740d1905d0a2d37666f08d808d8f387c3638f7e94d33fa443d466389ae15b42ab86a31fbd116e2be8557072614bc27882210b7e116c5218e410cc6218443f8571099e29a421f848f1102172c7358e4b080621d2331c557072608842c984270be20a64331848f0b961c0c6a78cf31e01198e2be8557072608842df86ef0ce61acc780445b8aae15f422d88850be6134467c852f1c6621d44308dd91fd9116e27883930b26155c37884271fd217cc2f889090a5e0a64331843d087e286450f84cf1cd6365c4ee805b1fda116c7f186b28cc715f42ab8393075208842df8f8f0dde184433186f70d661a842ce8fed074a09ac13389dd127239ac1318167143d29a61c9904e94cf099c46e4a438afa099c1478e9f0b3921563888e5f1412155c29788551486123c24e85cb0e06353c7cb4a438aae15f41c985bf044239043888f8f0dde1bdc384859d1b6e372c133885690ab1c44533843f14d239ac42a8a431c9b353c7f64a678afa155c1c98711044216fc7c786110dee21546c08a6908f6299c2678e4c90af1f943f38a1b13a224c40ab88d490ab215442b85570d7e1bd483184031cd6290a6cec2211b3939361c985570e2215f411085bf1f1e184437b86a10b3a0e8c13382c31c9a254a72fc52f0e22282426885570e2215f411085bf07260fec72f856d13a23fc44ef8e6b144210fc8244e5f8726155c388857d044216fc639ca1b1f722742527c43d143528be08482aa9273030c74148b583420a02388ca4f116a35ec49c852f0e220a746a18a2e949f22d46bd8711053a15f468e84e9126524e638888b5127235ea517c4050812280c73589f09273279420289e29267275c20289d88e230fe438889330aae0a742be88b51a3a12341108c728e230a742be88b51a3a13a44ee8d43143e13843889054926724cc527829d0afa22d468e848d044228bc2a98938945f22d46bd829d0afa34742748d43145d293e45a8d7b149a41a44658405119129365088405140d28be5278a4d145e40a48394933853a22d4499857d1a3a1234110893998e627b2499c5530aaa15647518a188c2b083c30a48b59266155c29088b50e2a34b41fd83f9127124ce45a8e5f1266088414e871519ba14bc83383f920f2232272fc8b5044215f414e87170cca41ac38d86050d7a0fe44f187b913ca10148314933916a1c5469683f907f624cc29085571273278c4e08dff13c924ce45a893307f60fe438b86bd0afa2a7c49c852f20ce28044e286890b3924e649988b509ba2a7c1fd83f90e32278c4e089e7063e419472f88fc926722d438a8d2d209614842ab855907f624cc1fc89391bfe24ea825d04b0afa41dc7f3852ea0ef1c5c35e90711245412e38b86bd0afa412c8378926a0970fe445a4b7f8d7a15f42ce48b58e2a180414e857d044222d42a9906916fe231482c8db711920fdc4604b7f916a154c110857d053a1c543008b7f153e412c82c8e1f13cd412e54f87150c02412c70f8a00a0970fdc54f85530e2a18046db8e1f13912dfe45a904b051e154c38a8601053a15f4110892320b236dc46dc92707ee247a45ac8db116a419c4f648db8a5e293245ac8db140e0a742cb85d70bf209fc1568b7f20f60a7438a8cdd143241dc0da88b4a0ef1c5c35e907713d941562cb85d70bf227ec82a89ec91b7236c50381090b2e175c2fc829d04fe0abc5bf907b87ee155438b86bd0afa27b42ce8689139d2dfe2cb827716fe24ba46dc221053a1c5c38a8cdd0d7a286446d9079833e0a1a46dc5970bae17e446d90778aae15f42ce88d304ce3a8e54f892e91b73a8c46d507589e60db2839c409148d2d662748b58a0e315f4837c2670b39418e2be859920c61672836c4ef19d20d1c28a4c738b961c0c6658cf318e5418e21b843501720c348314f639ec604c2639cc731a3939462798e50a0d7011402182629f9713247e55065887a131483250698522412a833c57d0aae3f9a832c5bf09d60684366506384d609a46b34fe7844216fc20283931fcd41862058d4ca0ab410c2ab857d0b2e08842df83a908120e441ec90551af522d611082870dba067c45a4fdb89de3f6a82fc4dd1c6541761af81f883ef068c27a820f03ed416e27a81f8a09715f42a9849a9bff10146d4490f89d6243a24dc221053a3a242e6849b1bfd243e274890e88eb13bc23a42ef8b2a13bc17784709f7310f41658fb8a08714bc4b24e538aae412a68cc1a704312ce627983831ac514be72990430a5e33ec505843d1672269411085bf0afa155c1fd89c71a32)))) (q (q (ReplayFast.packedGroup 6 0x2a9630185d88c2715bc4f6416b8c2605aa296cd87154a340c14a8d211c8a14b436c87031996130c2b5855105463f247708d310f7e10146b58d7b1f02276c2b58e6b131d3e062b589f89dc315ac0848a04954b361c68182951c8a14b4261856b0aa226345528906931b041c4d5452d9a0634847228295098615ac770898d1d5a1c0c665852d120e26ac275829f0bbe350c2058409143a3efc4ed452d9dc215ac4d58d030a5a15ac2b782910bf23e244684ee1820e361a73dc4c31d5939162b5852d1449126e148849a9a7b0a7c2ef4365897a0d940ff452d9fa60a5468184c30b7210f42b585310a5a34f44f5888308423fac4838ead09da06843858fcb07ee273269ece451dc114b6722856b140a3f4c14a8d03098615c42b585510a6a14cc29889eb13b63b5c20e832f05323ab438487031cf61a8c67988d11efa241c7b78d3d139a14b47c04fd39f9215ac722811314093f262b589aa9f8710847f54e459c8a15ac6818295098615444f5867d141d39660d08fc89c8b15ac4f583931cb215ac68185b9052a15442988e1f0e12361c76f896b135608847208e450b1228747dfce6b13f13e5e70f87090d460e4c7c0c2cb07453dfe17882c105b63efa7b7c383064a13cc1b48f578b4e1b2a772c4111a993b862b58a049d3f160c4b54e6f8b063f9a72cc56b13b5361e2b588829ae70fdc4c24d218ad6283a681c56b0ade288a4c6c56b13d5226e2dc843d1f92223e3858e1e8e030e4c2618d148cfb0e4c2018d148a4f03dc79742958ad615c414a8a168983160c24d4295852a15c44f34295852a15dc7709042852b410c14a85711d7d0a560838e6f0a4e1c0c7568df1052a3b94260853109ee3f1c2b8856f0a72340c4e4814f1b0d149e14a85711a9e149c33e8fed0802223c735889a8a4f353c08985711cb22802143c7090e061a8c35e8cf3050e14b42938223074a360481c859c852b410c14a898c874f00d401c83a6852b410c2b88e9f052919b621b843501f602e43364295852a39bc2b8856f0a6a14c44d384f10e020ffc6a5887e8e0335cc21b8a010d8218046f88ead139234846c34295852a15c44d3867d8ae2044c50042958ae214c414a83ff134e21fc322c4f11a950a5673782310aa2371c360843501723cc41c98e631b961c0435986a3074a03dc09882950cfa1912798c7031a9e3962780c4d30fc13afe74f89a6931b263475f4ee58ae2286a4c6c5790ae23b8468d898c9dc339bc701857110fe3b8407689a702322802770c10913013afe2b88a149d4703b44d44e9f81da259a741c4e90822176273cc3231cf139be2b8856f143138462b48e109bef0ddc18e8df69c2313c42c584569b63290475f86d09b5315742bb8e108a4b1324292851d1b6236a266dcd1f1cde177435b85251bfd115e2678f3119b6115c2888d799af216b273cc4e91be539a621a82dd1fed397e1bb8407086939562068db29c4715dc2ec4e03880a38626f2c21d0aca1bb2694c4051a513786202864f8bbe371c38a463786d20db404f842e83bf06440a081df02dd05a631b864f02d137660408094997702ec65d84f3014d364e05c8be29ab716f46de83971bc9346e32689af020e221a67acfdd1c4d33a61c989ee98e70e5c2068da4970f030c3074b29863e1b32561cd1b1dee11ca521c28f1261236e26390348fc3171c6ad47dd86163f5a1e3c5c5078d1efe2028ee481bf018c06f46d18ac239e2365c4d31ead1b0e20f86d08d1317cc7c046858ab2388a331c4d30a251936076871113dd18a6263847b1cd21b2c6ed452fa02202ec09744d9898a32c2243c221209a367220ac5311c910b4618c838c84d30e0c1b44163891e3aba076c26901da0e440b182d1124909a6134855704ce0a3c7e1439580b61362168c0ed07220e4c0b189f104d2155c2be852f07ee270c6db87090d7a1674168868913e90b462ab857d04d236dc38486bd0b3a09ac38686050e161a54264816301da0e443df87c304620e541c987110ae2133c6748fd30586034c331862920c6193420a426982c603b41c8839313f60fe44f8426183ca402a076c55704c2290c2be85bf044239042e481630b2e0f64168843f091e11042e587090d461af41d283a30b3a1664185826b04d2121c36d862b0d0a034c16680c101860cd456183fd021203b2168c52f0aae0984521857d0b7e088472081630dde1acc3848db71b96172c36184910dd21f7416888da8fbb28041fb89c88d8727d43e087c5124a270c0ab88c685a3133c6f0426182c6155c2be8597044216fc5c3826104ee24bc133859d0dee1bb41ec8b2884c32e1c130816305a21b0c82142d189e2170c21e843f1432287c26785710b223dbc7fc847308b20b44686906d08da077c02d46c382c62e1c4fd87e10fba155c2be82210b7e1bbc37686c30dee39546ec8a06970f09840b1859709a217cc7198c7307b2165c13b85570afa08842df8b8718f60fe437786ed1b26099c29786c30dee00d4493875d1ca931ce2cb8277124a0f6477048578b2217ac7fc83ff1c050986388816304c20e444fe426190ae058c2ab87110afa08842df89fd13a231cc2678cf5144e15b4297904f04c2127435983f90dd2282267ac4cf0e22058c4fe8557148636dc67a89309cab100483148579caa1c4411083fb09a60cd42ab857d0b7e289c7208a43143624c442b85712062) (q (ReplayFast.packedGroup 6 0xe9c7f689dc874f15bc17ac109140d0a1e200840714790a0e1c8857b0b72130c73d8e410e161c2438686cf0d461aac35e860508a20e9c1d883af1f663ec424282570cd90696076899c822b0434151852d052a14d42988483208619ac73d8a4f0e161c0c34a8d4f050e03b40d28645135213dc7e38e6b10ca11cc17a879b133a13647f687c3022a268a0d2c28309060a8c20c81a5039e14c4813811305550a0e43d852d052a0434821866b1cf615443818d4f149e15c47cb8fed11e20ffc141428790c60a54296810d0cd639ec24181a5054608c42a88531084e191427885f105320a1c4aa48659ec20a8a134c32504d1191621386448cd7120c15185311c8a109c322810d0a5a15bc3c0448390f2041c086852d03df120c4d041a5821a14b40d281ef090703b44b041ef834a22240f78295021a0a8c29889f1134223fc4798e5683df069408989a0834b0a54444810d0a5a410c73d870b0d2a293c26182a30a6a14c40d28419090613fc7f48e57204619ac07689a91cd626746cb8cb103de0f1c4cd466b852a043429690431cf61c2c34a8a4f09860f944b48d2119620fdc4ad4483852a043429690431cf61c2c34a8a4f098619ac4748e6b11c232c4241466b821a14b4076811311dd0696444810d0a5a26dc0d2866b11ca03b447a466b852a043429690431cf61c0c6a78a4f1fda19ac4708e6b11d119ae086852d01da19ac4d441a5852a043429690431cf61c0c6a78a4f054615447f48d0b1f2e3fb40d2886501da26a4735886e90cb219480288669a1704342968aa592c603b44d149b78546400415184f120062172444c56f11122422309c61312fd2226151810d0a5a15bc8008781935a03b44b6461381da26da241c3f70f850a1e0d0828688a30b24241845089f313c46b14283834a3dbc43a41a58f862222086cda9133e184c14a852d021a387c3858877098616e4151843d034a15e42bd8282834b184c14a852d13ca043470f870d0c0a1c0c6a787090d7a1aac26185b90aa213e420083971b7a31cc76d81a5086a10dc2ce83b11b06120c24287811b2513e630982950a5a387c38486bd0aa213e423d859889f3184c14a810d1c3e1c2c43b84c30b720a8c21e828393c227a47f48e6b11fa39644e941a58e121af4355857d072e35942ce82571c9504366d4899f0a5a184c0868295098610f40d289d313c60fdc4e08e39154a1c0a0d2c877054614c447e8fc313c504366b889e30c260a5415185710a623b5c20e82991ede0a0c4628537065e0a8c08681110c260a542968e1f0e121af408484fd0ae2154429a84d51a1606943dd87bd178613e46fe89e913c211ec7d74d719b52267a447c6cd111d0a0e14882831ae21b626fec32f1efd0d062bd82e109ca0d026d4c10710ed361e14888d4954b16fc8094a4f8af2293a526c13d03650a8e29682a31373346c4b74999937a03b44cc498781da256a3e1c9c10f8614b44ad80ed13351f262b789ce8f8715bc4e782a313a20a544e087c30f92196c479c3ff11e33cc470f47c9854e21ca3e1c11313891bce23d86f285471f0c08482a289f313e429882f308e104561e381410229180e14f86028f870a8c29688630e22044c43642a385461f0c43d47a393721c444c342a38f8614b4151871112c515ae1658df11bfa38a2233c29f11fd0d0623d8466854715ac1a0852d0f460a8a335c8f11cd623ca151c9a3054619ac48087c38a5a15ac1a087a3880a410a335c56b068214b414a856f208610143358e7b149919ae3818ccb1a92258a301c2a112a915ae309856b11fa0a543018d4912bd15ae296856b0e22257a2b5c99f054621da270c4f306d10d06296856b052a15dc1a084e915490d06270852d0ad60a5426183410aee154429a866b0e22393c15089d3133e23f41928f008cd713844af4453830a114a270c52d0ad60a542618341066a15dc118855109c21e8c2ec84e920863ab46d487091c1610d435e80b90b3a166407d8483090a09b4335837c8f470a54301856a89c31384296856b0aee0a542618341066a15448218ead1b521c243818e4f1c1610d435186ab0d7a332c05c83a71b0216742ec8483090a09ac12d84e91fca1f0c5f144e18a5a1c442b585771c32154414a8d8709860d0419a84e120863ab46d487090e06382c21a86a30d7a332c05c83a71b0216742ec8483090a09ac2748be30f9204644d48e6b0f45381e6a78e068ad70d041fb856f0a5a281c4f683410aee175c2b585f91422380459c89dc9c033fb46778e82868315bc1a0896d1da6138408c852d052a130c1a085770aa214c47178d8712b625a44aa8df11c9e1c24381829f1996237c2ec84fb09d23804238895d05ee2582769c52d068215dc7178e1912c53ac638184eb1d6138be4af83419dc23b4c1a08295138238bc4f14ee18a5a0d0438884e10232267a769c61306830a542b783411da6273c6e78a069da70d0429687110ade26b408c84e0868314b438884e10aee0a542a88ed306820464388899a8683130c2a882cb1be2393c385870305421a5466585d9093213a41a083750232267436188ee9da715dc70c84c30e22393c14c82a113463a0448044e189c239162b7888489c30a542708d878c0635aa270c295205e0a5430188770a5a15dc70c85310bb2138427488811c0221ec43c8ed310e934864b189611da62572681c2f106d1) (ReplayFast.packedGroup 6 0x39454b80410c12191c0e88af3047e034c008814b150a06f459a41d1818a2d7436d80c702fa039454b854b0a6a092c0be8ea31632010459280f9006a1114225825102be2c1c0da820881cb012c0728af300762542072c0d70c5e039458c80c516ba1b6c063817d164a03e401a823f01a6001400886090c8e2a140dc814a81cb012c0be8b2501f23a8c579823f01a60304072895081af031476f80d6829b06440f38d3881af00d40628b5d018e05f459280f91a1e0114583817d164a111406b825115e608fc3ae40d78a96111c29a8cff0499031e180830519622d7a062cad3018a02c454240c582fa2c9407c813102fa2c94537843b0c82190c32c814d15e6031c11880c4818f05f45928ea31632062407c8035088a111c225844902be09440ae8b61036a2c1c03d864b040e2d6c0e982fb06c22a5a062c17d164a10ec537814d15e63a8c58c81890c8219a431f862b01f200d406980d704de09b400280c3018e03142be85570c1a2afc3768d930dee16620a6c6410cd218fc323862b01f200d40c2823f1eca034c137826d000a004406380c50afa155c306814b029a184426386c908a105f60be8ad301ee00d45b08b19031602dc0e884b7088a12942238a850392321423e88ce82fb082c0be40e580d6047407241e983d23bea105c50f16c507460228d83160d05f62a18b191b062c1c01a80451dbe05f456980f71d4e07445aa820b03a62a5c0e78efb00ea01c45af8b630b520f8a105cea7041507460be804503a2082a642c445089606d40dc8c8515e5150e5698ec7152e2a1404085431b062c1c76f80451d4e2d74371803501ee39145798f4f02f618343208623012e0ddc0994ec7806a360c5838edf1d8e2bcc0bd8ea7008a2b4c07b860d0c820eec5424ec7809206642a18445089600ec77e815b046206d4542861901e2254455f45439b0618d401a8b07008a3b3c55f80f11d8e3b5c30485431dbf2d7436dc0b51509150e2a1831916bd150e5af8b071d9e2afc76386351dae1b6c29e854b0a86111c29a810116c21be41d482bd16b6118c1f0859709113b5e55f844708920c045b0830716b60bf4769c3a90df137660548dd89d9f2c1c7678b1902fa011401a8b611b263b4c30480b715a53b4e07b8ad29d9f2d8c0cc8d8b16bd3b1e0c08b609d6f01140c086089b270c046c98307196332c45ad4ea38a9614d41258f1c9d233a9c6874e459ac606d40474d6f81f602dc7b1820688fb233423e8d6e9c5f012402681fe9c530884711c19f1d6d025605580951c1b187c529c63d026126664cc8a529bfb01e403d827a9bdb16a42fc4dc3970a0c345b8488d888a11244464b6d96da2e3a6c9c30b16bd362e08085a904f5360e223844b03252db6588846316d932565c78b63089e2be2570cc9515c135c64dc8a249acb26bc14d896e9ac71114225824295a32b2c0db8ad09a43289c52189ae9a3b12b425285149a1707240ad466b8cd61c22680caf1162e06e45414ced8a7a14d42d84cb1888e11241e082fc992b3c245644b1d847e2bd256bcaf9163a06e4549465f88022822121c19502b506fe10f8563033e05240df865f048525460648ad688d315e42aa847b1bda11a24a7c951129a11ec4a74bcf821a40946804bc781622eae07b8130954b15dc7004a69863e0c8c4df4a4f8632362a51fd043141d28f66318c3903722eaa4dbc3dd1ad520568218814936315dc20285571c0e3b9a47fcbc706ae32ba479ccc1196e0d445e748f18b260e6443745cd865e1732474c06300ce06a41f146e189e6013c02483250dc123862748e2286bb13cc254835d0a210f466ab83d091130c4c18c836885f30c4c3b483c1005a0be2437c04b009e0f4a435cdc3012d219e17e83111df11eee3dd87bd00f921960408fbc90bf013c7a547c990d20a8442f47c38ac23ee2336c11f16ed19ae1cb8fac8c8b0a440cf829f09d614b2316cecf0e05173627e83728a47148c2e645db8afe1782243c587090d174e1c98e0c86630cc404e83728ae31c0c2e842858ba60a122b7cdf117221b42296c5db0a5a148c676452d9a3a14742ed44858b063b1a241c397081e160470743ed86460fb2239c4c31d210e9e2e28fb4870b0e147814395821a3ad46428cea86e328cc51f4341821a01b401d806b1f190b1643682a381da218a14acea312d10a1e2198c94822b164427b81151ec10a0e69d8115872a11ca086c551052a14b408a810d0af60e4414185bd050e130c70f8e410e161c2438186cf0d461aac35e8d4f08a20e8c1d2859d0b323f3416280c501f211ec151840120850a8e1d68d6505ca095c1b880da850f0a1c72242838506043408a8287052a15bc15183f706821f0c2b5886a868314b4086811507220a542b7855106821f246dd847b143d0d062bd84c30ad6172c38486bd0b3211ec4e542a387ee0a8c296810d01da0454296857b021a0a542b781131352293c53489b0854714b40868115052a15bc1fb87c30ad6044c3c04283850e21ea02ac40705050056316801500aa034a143c1090a5a043408a82a3052a08c42a88531050e0d0476f9043050610045524341850e042408a810d0a5a0a54118855120860a0c200840713ad0a1e296810d208614b408682a30ade14c41438edf0f010a1e2968115052a15bc2a88287143e0d044ee42878ade04540848287021a14b429890530d66))) (q (ReplayFast.packedGroup 6 0x1a4c122801900da05c403787d482e309143a6801900da11840b8823e8d2709143a6801900da16440b887d5047f1dcc133823e868308ec3ef406f82de365a034c23b0fbe00543f2803d1b4e1f3c152823b0bea005c26a806b00d201b403783410f750a9611d80150fca1ec42fa82a4847f059c60e423b88fe39743ad869300d600ec036823108fe1ac411d8c33047e09f4638423b88fe08c4349806b00da08ea358c47f04621a4c035806d17d208ee13e823b0ead1a7e62d8ba1037a309a349c5f3002a1f92334c4d90d263fb223ec4d109e2144a21dc10d19d5005621d87df0d3e11f4035803b00da00540db81bb0db611fc5ca875b04fa08f45cd4015802a1f3c23e806b00da1ac42fb86db0eb609f40a486688d631b2400a87cf08fa00ec358469f88fa1a7c39380150db611fc3a481b5048a01ac01d806d18861f3c13e8149184608f45eb423b807608ec11e8bdc8eaf00ec617824117c91d2639386c98db61d6a34fc43b0fbe1a7c23e8015036a091401d8c430eb61f3c0a48c248d3f1b6c393447d88761f7c268847d0d3e1d0a23ec47d053e10ec3a487df0db60054035806900da01bc3ad87cf0fb2087c21e85550aee405438a87bb1f1e1b223a4c43b0fbe11fe268856708fd1c9e21d87de8db71344086847f1cb919662c086588d3f3c7c0d3879a8cbb16042048ee28a5b13bc7e8445f852214b221dc45f0875196620485d888bf117c3b9434186821d0a308c29f1ccd117e122845f0e9911f6122874c88bf18446a487150c0237c423e87b1007a369c2ae85c90652134c1a480170a1e172c7d4845e88fb184432e847d0cb119766a487150c0237c42c1869f0cba0fdc3f9469f9a921c54300803d1b4e3ab426187ce8cbb1c5c35e855d20dd184630885830aba09143a687c70eb60a8410e90588c231844086803b19d61e6a308c221053a160c2ae90590f8d11f638887d886ab087423e434185961a7a152c4d3002d09166cc8341048a10ec15287430ee6197430887df06aa126e2c1849a8cbb15842ae87cf002a1f7a308c24506820e862fb8ee8848b0d0401e875b1b3209146d387ce848b1d0c0a482450fbe0fec21d8341007600f43d882cb0bee30da122c743029210f421d82a505261b6438587090e061b3c32e8cd90ee615942dd8583043a18441d082448d930fe43e3469f99c22e4466c435586aa1e6a0a5c0430295192e2c685aa8c8f156c6db434188761b24323869f054a1f6432583410ede067c818870b0e06332c39386db0ef11c9e367843d0b7615ac6af8b590f0a1e3c735877c8db700f4365877d0a8620521a0c64b0d921a7c15286470fb215dc01e81ad06821d5c67081490e1615bc367877911b61e3c22384fb078e1b2c3c48e050ef9192e15287d90e22192c32387d9054a15dc34f875b19c2099c76246c9854a191c3ec85530aee1b2438486bd0db603443c6906f0ecd034601d803d01a11b6e3ec803b007a0d0436d84cf198d1b6e40b878d01da1eb2364ce5d0c8e1a7c670875a8d3f36643a146478fbe191c1fd87b08cd301ac01d806f07c62f6c618823d1855191e3ef80150f9e191c3ec46598eb6192e1a0879a8c8f36643a1843b00da01ac13d803b048e0b2c036806b04f61d6c01d803d029230a413387728c3b0c7c6f94341844a0d022a1c40b11c111f621e8b02854b0a943f2872705521ed2236c2e119650a9615287d888a30b8467b42a5854a10ec3cd80ed0ee50a96152843b80de01ac03680690f750a963f282a51d023554718811307fe114421d445f8986132c3a444518ee61f1c3ad81e90fb110ee2f987de85f7154c76d40898996388a029c5611b7501461658cd8802b15b422f4009809a012425e84b103fd001e0288009000e00140018053048200547504027814a00a40138087011211b47e282fa85b302f41888361167a0bea0f4c2671c7905360da81cf0431015e02b80b1015610ec5448a71029a2a4453e81e9150e118c16c8a75001607a454382b51b8229cc54783ab07033d0437c42d9816210ec5448a91015629c40a68a7d03d22a1c23182d90092254216cc00b088a111c01d8845089e29ea0f4c36103d109be4d4829d12d107a6223844914a904de0bc818b030e07a2008c0b7026d002e0088f750015082e1828d0e81270c1c687400b8016024c5c281811b062c320f4c4b7088a12942258d0b15d5074e05d81e883a3187434f83808127004422285a700223bfc008888d1b862a34005826f0416074c19a81d116e202e4222844b00f63c8c30486e3012606d40ad8af5037a2d0a0e9c1d3002109be01a803314e5082e6c1826e80172a340e8820b002222346e18445170a2acc595800b0b4e2da2005c18d03a202c40198011008e192c30b80330c1218ac222844b08923bfc16c807b066a0244389800b036a034c0ad8b1c887702dc0588a7e84df011c0228b0884db28fc4f2420b81f62caa104ca4b08f62922103ca0f208624ea0e8c1d10021074e222844905b107467ba8ada82fb03c449c414b81e22e1a072ca31147100460088aac81af012c02783ce818f18cc52940c586320f6a008c01102fa2c940c4818516323a8c5794011950a004455f80c3018a2d740be8b2501f212b425280b5018e034c11f8af31d461452063c04302fa2c9407c80351d2218ba008c0c516ba05f459280f9006a031c06b862f0db6) (q (ReplayFast.packedGroup 6 0x17044ab8be2891317142e187ff080a2032238c4a7146212e42578369132a17142e1853b0b822b7c5ba8b6b017223d46f68b2f01f611c45c5818d07fa0cd42a28597091200d455a4489860a011c3058be30d760d442448a9b08c62c0458745458a8a14ec1f18fef07b1129e2e08a31094e0c5c25c85c506920ff2518c4b9095e0da42a2853b079228dc5c149bb84ba1e424abc33507f923d625784a70a2923964728957054223d2472c29d053e23924d8c403081628224cacb7d15ce10cc5c64991894a12d41a4498b831a3f524c4c393136125fe1c9884486630d5c198497791e60d4c1a78bc48ecf2e4c1a88ba88d3f1a7c5ce87668d5f100c3578c7292eb15847c746cd90aa406a290c4cb033a16e419184ed12ea1b3435a870b1b4a14846e549758a52147c68a4969872e375463949598b221b92291c291033e132c291828088af15a422b47b18bea1ec22b3c58d0acd25462af8d60929b068c22284db097d2416623890488bf067c22f448599e6332c110829d090919162658644929317cc82f4015809200523a0c3050e81251e01a8f14928b030c78349438726155c7ef46378a0218da4a0c2e10dda1aa467b48a999be3dca44cc0bb00f9225e44b88991151227614f889c845f050c0d98025045d24ee35f8436927324e42028409128124e64a3840f128524464a589490802251244fc5610aca253244cc899113d23de2c48d5a91c706f422788cc913b0a744714897912e229c200889c912f1024202889691e3163c2d548e7886632f2448c4ab094638ba445c88b1376262414d89109117222c47b82a112b1222e14f829d11cd104e20988911152101c44e44138826102c204888a81cb28cc072437180f601dc1ed40e581ca0dc4530448b889e0c2c24548ed892214841f444c18abe0a3c26045d38ba61aca46dc5570b39233e1c986d1859636e4368489b9b220eac6a0488d89923af46de485f852222e209ac4d109e217cc28840db84b604d447680da8bb315dc20285d885c70a3c1714599817216742cc824d1c41215624c8495208d180e30188df053a23ba422c51d080a37ea40bc51d080a407a40ac4050a3a17742ef86b71ce1114e0c684528fe7136c7b447e5806a03dc05b85fe8fbf065405347d98b06147435b84050b760e4c1f48499093a17846f2871486230c441b08f5e8c0f0ee421545678ace368c7618fc70b56026618c80988a3b181c23f851c8c0f1f64202871b12ee177228ec4050e3639dc3ef870d0bba177c303851d091a172c4ca47df880a1c6c38687e50fe620546a685dd0bbe147424685cb0fbd2056202871b1ce91fce202871b0c0d1f96202871b0c0e101438d85df0e361c34202848d0fca39b42ee47e5880a1c6c2ed89908fb3101438d8e770bb61c343f28d4d0bba181c2c087d9132a287c3efc97f188e25d23ecc71b080a17742ba86071cee11fc3ec83fb20821f7c4b847d9880a39dc3ec47e59bc2123475647df9b9e262a3ecc4050bb6181c4c745db89c6176a3eac1a9141d167e132824a831f063c7e045558aaa37ac2cf47cf8b7a2ca2193c32705811f1e14c8e668c93266c147891e84833a5c12086490c5e034a00ac015149d1f0600a8d248f77005442f47b1802a384222bc01508ad1eb600a8e50829f00540a7479b802a3e123c7c0151a55055e00a815684530054114478d802a36223c4c01517851e1600a8eb28efb00546674779802a3a721cec01507391dce00a8d468edf00546824031802a00c203ec01500f91d9e5d281b9186508b62e1902a845700542a3822d0456069c72840db81ea036a28dc4010a3501562ab8054850713bc141475b8ac23e5a3abc4c31135082e023820a8ba716f42e94701844a2f3a1cac5610e0100ae01583948e9b101466d46b18b7a396233ec55d0cf918962ad86b0897712ec31240d1808e03420b6c42502d906fe14681be870b0c941c243658a020d92243c29b090d1d262048e1281a703c40694245817a0912003c1bd000d11f62f9847c87370e6c82845cd883a17323a1c10d1c591c9e0868e248e0b043475a424f821a093a125c10d049515ce08685728db7106447846c98be635a2358c5b91c811a4e2ae90588ccf16f47254625895637ba286c4f31ea913ee2dc8fca8927157c6ae4461899e40821afc4051c1d0d0678c843315f5034e06180d2841702e4105433181e2030c1d5800f1e1d0bde443840b10e90b8e3008cdd043e3abc2498280854b16547e3424d81f61672046c04f00960e6404641df8c9a220a053c10d04990066269852d0cde111c1f38da31d8600640ef8d0d0a19028e1af80a701460e3404384f51eb5034618380d0801f18943478097001e0b8a123c033015217fa122c361014508fe17085a282db0054280859505ee11e442a833102da351c1ce80e307a508ee2a9855f0e0905c6184830d1945034601b8e7e813300546bc406f89f63e6c77b8e1680db133c7b4406b802a012c5b7403d815e0d4404c403b84b619ea00cc4d309de005e1c48510802b006400b801500d601b413d40178076091a00ac06f068200f42ad8667002a09143f287b50352005c15285f505560ffc26a86f108421d0c3e087c70522349a037c6670f3500f600c803b007a01bc66387ce80df133c3e74017847617d400b4069897a0d2200cc75b002a1f94036806b00d209f43ec80d10f9e) (ReplayFast.packedGroup 6 0xbec37b84911ca5174e2e9846a96570b747b089a88e3b0a7c38e88b49443277c1708a208ccf0e5c2008666965315648384b2789262402592c30517c52c7634287169637133c2884b19813e36121b9c049009e0dca4f0c3970726278258bc92313d6099c4af4b0f924e258c1338a0492fb16044be43558b120d52522c4c9118123667428e7d1ce623624bec58312f907be4f081ef13f125ee4bd8a4501da295a586c96313c603b450248e18d6e1c6c4704a87853a257252fc43f150d184e52f8613148d16be08685ae9613136c0974987930e27022d7c2710b5d25f62bb897c960f16042c28a2094a30a744b1497994a21c444bc47818f02288a581c55d0abe248a358c43d0d612c0636583c504d12bf655f8da7059e00c257dc5f7167118961108624835b06b468c4af5868a140a579c58904421bba575c4f5041e3e2a573c177174912c60728c8c895312a4258851095c7043412585410b59120e2ad848286bb0d7483a499180160b0c4c84adf8312062c6374add832e0562560c54b1ac6093a305cac113d90a4e42d88850526218208dc743023628e2121c60b183104f609e824286d30da46f1836a895712ac259851493ab27544fe840713bd2b6e4308885051e21b2515c4c314552b662af821f05092b5611e85268a7703cc098405980b2396a299c5330a7616c24a6c0f902b91406280894c95a7181472f40978156025a2cdc5771dde166a566ca0b13ca0b2c4e3465f8812197a563c9a31b7a266a562c9271b7a247a560c8c50522267a55fc15100d9148e66e86010a4509c6139827095773f3c05345ab8a6e14fc2d54ab587160e2403e4ab380f23a32245c18709152756205840913a92ac669787be955b36f435b851c94d728444d2828f12510b4605e82d08a07140c53541e389e60e0c0f18afc9557259432689a483bf218c0ef886c954335c44d189630e222812366c40507261b32051c0bd01452a6e0808d3694d7142425f4a6597fe301c2318bf494c732dc664846318ad0dce27983728f47298c3d18a649333266453547378e6e19f439e4a9787ea02320f1c1e306d91c766bb871c84270e4c6c642118422084c03e4a8f988e26a2546c215042e01f2545cc9d182610cc64b4419883206a2476c5d111da173a544c4f31f4a0da2543c5bb0afe379c6b54a85868a145a36cc4d320311ac636c84c30d621c2a138c27100f919f6261867c94ff0e4c6ca8fec94fb0bc413446fb9a5e173c3818d4f19961bea53cce070d7d28b65168a1286570cac05241e183c207ac25f4381860a0e02514ca0f208628a2244c6031aca122253ac433026529ce2018aaa89bf04c431e863f0c661b8c74980dc8457152c115434181720d020bbc0f709bd05d60ba817690cb16f47f0456789a2159a123c041048d07c604381f084d313cc134439b865a0e6a26fc0b110c9053e26f814e94e315fc70c4a6f9426276420889fe9363164c7fa497798ba2fdc12d8c58926710941b547f393621fca47fc3071acd1fce49989de83e307c4684417780b605dc11380a682ab05543f948f392ee23fc47941f9834607e23ffc7ff189d1d061a7874094c303dc0798bd2901b02ac0588b928fff09745ff417182e23b4440687fe82df05040b74329865238d252ac3251ecd294e07980fb17f1293e0c48d6694972474491891301da24b2034c4ab00d129261fa83fc8f031e044f64a398452092a14ac29513d128de2bd857913ed28ce0058a318c363c2a4cac06700c60f6a406c171101a3b424abc0ff09b524e6192832f07f924460ca85fe91eb129425b81ca91cf129479244ff895238da251c4a3207507e627f81f8913303dc6b3480d86160c1c65047ff995a0c0c653411b8052046a0e1c00b038629fc58b8b1b11c62baa105c4fd06de0dac19682fc82e302e409986410c861834105817083f7196c27f81fa8f37031c78346bb809a064403e460b91ce33122ffc049113117162e28cc3060e32ba2e2c30d060a32e22a3c10d04e216c2045c5c309ee022c3cd4545809e0c3c03e40979c1a025a0dcc44f03722332049c0470125136e06480e880071b8c001808e894f18fc5e344898c06242a07cc4db1b1d0016244800501f210cc55840f9956a001624480f9132a170c2e08005094e37b45c144a788662dcc18985a91bb900162448005165e10cc59340058912129c00284330b8a170c2a38b3f049608f425c400589122dd405c80f7006a2d1c11e81311e5e1904002898b1715129e24480f701f2129c5ba80b917060f0456380c3168e08f479744a7875210cc5b983c1158205f411e8b3e891303e44ca8ad915ba129c2a28488897324e448844a7862603bc2538f451575129e0788aa089130c4c56f84891e8e2aea244c48906262b6425384b9061a2b8a25ccaa1008600d42ff84af8c663b4c1ed44a78086122456c85c50b822a8401a8ac507ae0ff45718a37066a0c341a58be289130c4c35d83e30202182a238c0ff07c103e651885c3132a170407c8ad916ce11c424484af0972129c3ff8ded164d1ffe0c68b78897302c454544af81ee2ac2253c0471acd122601a8ab088e30c1c5bc40f9946212e4257836908e226542198ad5069e12242a287ff094e203456680f9154120362e185c11bd91ffe2e185c10bf21aee2d4860b95c6063456644a7869e129a2a2c0b514f1129e18280470b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac67a4507834e32243c786711aa2042c08780310a0e29ba454c2a71495105620a8b5c913713442f98e3290e333fc09d8d111fa121560ea80948dff157437f43538b52403a0bbc35302ed1f860258c3e8dff0c8c10946ad854e1bfa1acc0ab01720d6212bc47f139a270c4ad83f9138a27042ab840f0b0216ec51489890d9a094c12b851d0d5a38ea3e0c3930ae3101449d44859d1212142b847ad89de2b0a250c4a10d6e36f21f5c6b707d512ae09e84aa825735f409585ea8e8b1e7c3f182910e891e362c08da1081e0e5c67242fd9fe63cdc17e45af8b5e23f2007c0af06a2003a3bcc5531db11dce4d1829111911c9e2658a448e3b361c4d7400b8102002a383c2e101651b460d3903688bf135422f4657851e255230dc7731a0600c22a5c4cf0a95186652889a28c2b132c26488d68383070467a45d5961a268a2d7c8ef11be03b448345899336261c4e6454f9152176a250c43f09ce12822a5c19b0895000e00189b28a7b000c57a450b8006142a195c0030655029600180a483c7000c0f145038006140a0f0c00303c1022e001808a8147000c051422d800608b21d3c003074d14d60018cba8a1b000c3d644bf800634fa25bc0030fc10f1e00183c6896b000c7be44ad80063d72252c0030a19125e0018726819f000c06741ed800607b2065c0030195122e00187068767000c1d9445f8006341a225c003097d1126001854e888f163c2d74445882211ac6778ee486e71044470435d92f626d20d2c1a512b90b264f6901d13b90a5e15a82e6849f1bd42cc422b89ea1852106ca2312da19344d64209899e1452103c4e909c624320e8c871053a21a2005c309001507261478ad8838f13ac38e41c386ba0daa06dc0f301b5015e1ea80568383135411541b98aee1de209ec1c10279064e2c4889a8307060c80d4189806e122a0c1c49710a9057e2b088ce826f06246b740b3881a25a204cc4cb08bd015e1e688f0801b1584368400b867a02d40e88f38800f113c423400380060264031806707c6000c04c8445088e2c945c24003838e000c00382971ac62b0425682971582358c25285350baa0264222844706e6299c5c08209155e081a003c003000e143c4c88448800f14f4005803915ca2ae45c78a9300ae03dc18581931e3a358c11881b50c323adc6c18b108007002c01c84b7088a12940e480b302be093c0e181b915962334003830b026e113c53d8aa3041a03dc32b80031e09001e565800b15ee2adc5488e950306001c07b8947059200320e3c1c70896143c25a81c70a7b3a8c0c94373894a14d41b944b58896071c149850f1711112e0e38b63052e358c2a5844b014e12b622283fb1465112e29a8b63038e026414b8d630a963c5a1b9c50f0ba90a4e05f83190f19093e25b84a5038a002c16184451591071e0e3829705260264005854b088a112c1fd8e3f02b6093c7868a30838f0dcc473815f8a96111422581c702bd0dce25287c1096e152c222824f038a2b42149c00b0a9611142258293052e0fec570854b05260a5c5b0824f013209da149c7c1096e152c22284a508960a4c12581c902be186c45b41c796c2092a044c291011102660e383730a1e26440e3854b001602647518acc86e714f429a80990b59064e47a83728133071c22584470326129429a8a770b52066400582c30a7a12d42568ef10692026408087bb088e2db43eb44ad894a14d453b85a90baa12b454b8b34895b019c2244373801611145a88b8f1526238c57c41c78a96071c125837307f6071c22584b7094a0724222815f0c36070c0dc8c0d0ebe1f020e3c4b7094a072453b85a9038d0dce2568d1d14ee16a4005854b088a112c1258373052e2b5a570c24b15af057c5184ad1838630340dc4acd849611145184a9787fa2a5c22444ad894a12b42894acb836e06ec53d4449889611243c483fc838f2d8425b84a5038e002c161844515ad22de25b84a5038a2d7c68088b694ef29dc6764ac995922b8456888cc950726944658291142129de6cd85f714ed06e6005844515062bc40dc8b4a94ef366c566850f052712dc25281c916c212dc25281c905262d0a1b9c4b5089611241fe8a490f120dcc033806107190a4e2a5824f16be041c14940b380ae2b2c0598a7696cf10b4153842a96c726445244acd80160b0c25a84a5159a2e045c483490bee2922566c00b058612d422284a506922b325b0c00b0586129422581971ed52d7e2a5824f096e12940e28c0c918723244628e0111850826507904304112d762688eca964b1f443ed847b0fad2b5e64a8ad711992a161a88b24834b06944ed49b389a62a1425f497992f226ca2e3c8611106099c431450b8b8e06b428584be96b713c4279843096b3060404947798afa1de25aac9931ae12a6e511892f04ce25b2533c5a91535264e2bb8e9e8a9b15341e747798af2264a29bc3cb009e1de21e6c5310a6e0f322a2c9d3138227bc4f18d3313d905562d381550a890efe46f8a67120d0cae1df8d9e857731ac195834900ea0aea195ce8f06560d22052c0a5036607b25a3c99d13b619344ae407d87ae0f5403e4a6f859e3aaa3f9c7f314dd13fe14b84fe967f26ac1338954967b0a9c3da44ff834e137425184ff097d2cd608083da896310ac25848e191c24072597c2ad193911462c284509277381c49d45678bee13bc2b342fb9f5e) (q (ReplayFast.packedGroup 6 0x22c14888d101da2312000c2a905320bcc08384290352022c0008909120e23bc45987270aa638a2000c1090001024621f84e702ce120436f81dd0c1a0c84789400185e6041c21481a9011600040a0826311b21c0c6a78cf30121098e4d689cf140e36746bf8dbc82830bcc083808b04c605040568a1080030bcc08384290116000450887d5015a098e3818cf31b3a2692056c7271b5d000614c82f3020e10a40d4808b000202b446c8780815b041c045870319e6367473589a08003338c00089ad133626ac4d488bf13461c9c18f8e39087e139c0ce8d34800308041a582211b3a068433a86730cee35dc32a8d750cca1814387833f0b0e139c5748167090e098c0c68d4103ba03d416e8307015a2a240008375012e10e219fca1f1cfa2872048cd9d158d00b60118029005a00bc0d9809085e7080423e427d880236f43598d4f0d561afc73485a2839317cc752408b885210544b685c90116237c21481a912d6259415484291d4a3ffc2c88d59039209f408384fd12c2027c6c2895510be154c04f8d85021a0cfc38487030e1a1aac35e8d4f0c0a3ebc08482411b0a0cfc3858651117a260c30a819f08f626047a88ce719fe143c0fa41c984fa041c17982a9013e35646c28b6512aa22e44b2819f0996072448b89150212223448c433f8aa6372466988ba85e7172404588de84fb17240458fe911bd090620085a30dd210d416e831b06ea1382045c08b12bd050621487d48117022c1c183608117022c79b842909fa0502045c241089a0cfc21481a90ae613f413e865b0116050649c812306dd022e2c885c30a12365c7b082f306b6140c0a080cf01150d8608483fc84fb10a413e433f99f210a42f5827d82122c041fe4241820e255412084290352041c133c1090ba909062ae84290352041c1a5896512d61dd43b8896704820a647fe8f370aea25847bc84011c56371c36086f70b3210d2120c96b092609045254245953e22e2120c10d099e157454f88b90522372438486a3128507ce33085ce83d70a4482b41cd821a08a42244145828a39ac0ba41bd820e26b20c7c6d519ba1b720c4c92512c2099c4fc41598aca3f62095c1a90f0103ce0848ada81cf03cc4908adb123a24bc6068a6b0806039c5218d3309d2247c6a988dd053e193c49140e7925e039c492812b0de103ce4978a6b123a2c0c49180f3148639bc48940f381e604ae2fa8a4a81e713f44978a6b19f2249420080f306ea07ac2148ada81f30b0c6d340f3886a1b046e3892281cf1d643ae875f064629ac55886e912621adc3868e1f1256036c3d8892c81b70c8c3748d4f0d7e1acc35e86ab081a0e5c2a9857b0d5e3ebc1d784370b3a02e41bc80f3207902f61c9831f0d49028650b892b04ce259a048c5c109a21432042c27d129a2b7203fc313039901ce5e08bb500962ecc010806501e601cc03f8bb702b22f7c0da8b93101a02140318067179603e41f14085809e2f140268bbb08de2f440c083070e260cd4011806705a501fe0268bbb00962ecc5c981bd04822ec2039c80d0462012c5d98bb101a618bc01a80f3009e2f140268bbb16b22f42022c2b50072011c0c3805d0d2219fc3ee837703123cd42cb8f42804f01146e940159812146400a8c65004e2ddc5fb4027804e31945f08319174202c400a80d9175618f431f84af0c661b8c03881010cf63d3c0488c5912ee2ef403f825d014207cc61d402797c22e8405880150a0e009c5de80851b8209146338c6100e62fdc06183ab0f3501ce00a8b7718c9009e5d08c65002a141c040802717ee3cac06480e718ce31841ab8096804f2e8419a8c6517c202c428380c3004e0ea43cd402781020c641ed833f15650056632812b177a009c604801518c610cc0928c66802b063c5fb812b177a01cc00a810117c2316406180bd18ba19f401d40bd8256048c5de4027831e2fdc0958bbd00e62c7c06d8c63002a04045f08c590d0e00ec33d8c5d04ba30ec0f980270df204b463083ab18cd009e05e831106c2134c0134687831e2fdc5f080c318b219f631a862b0d0e316a06dcc09031e2fdc07980b917c21b9c0c78bf717c2030c60480b902562ef40918c5d01b63164080867d18ce03cc1d58c6102660c4c257467d825604945de418f825604745de412b981204ac08f8bf701e6049c6338c6501562f845d080c301020d046318319031e040433e418f98b630240558ad518b104ae3c78bf70242319c62e8109181202ac5f0876f0c7a18fc30f86e3174202046ec8f33011e3c440e7834b0d3e30ec3f9812b031d1e3e60480f3015604c431e863301b231940398be10186149c33d8231184225da063c0c70df11dbe60480ab175501ce0398c648dcf29744a24073974201dc03d807317ee30245f084af178d01ce03983c106e10cfe1a5809680e730246308ba1016200cc634807301f6011c0bc88fe80e731a4039830d06160c1c6318c5f15da3182039c17918b201cc03d80770ede30ec0228197184e00dc6048ba10162359c2838c088127063404943399e9e3764799808106720cfc668808e8cfb2eac257c4af0c79141e07b8be0897f272c5018a1513ee10f447b41518ce209b209fc507020e069c37383f7027e12fc0a883fb0cf907ae6df81ea8cfb21f4338c87f110a21d443d867d10ed07ae49e83d9048504fe2838d511dea069c373813f09e2) (ReplayFast.packedGroup 6 0x1e44383878a822f03e404683ff08461b8408b87c482831cec3968db50e69045e3ed85530f9636cc3d940f9822e1f8c046814101f104f641d87ab053e1d4a07cc0f90b2e17cc031806707c606740278049027a1224004907507f210aa09ec0f90b2e17cc031806707c606741ff804f009a0fec1fc842b09e604f42ba8479146d04f609e864d0f5e1e9c3d58dcd0f4104f63cb87830f1637343bd40f98b2e17cc031806707c606741ff8065039209ec07c812b0912092c0de412b809a012427a81fe81f3165c031806707c617cc0ce83ff009e012425e907501f2106c2cb806300ce0f8c2f984b3054a06e4024804f097a41d4032827b04da1344026802100460fec16981db03ea345c09e818f037a04ac2ac87bd036e08cc2dd86cd0c31076e2cb806500c609ec03383e3003a008424481b3037a2a7c255818e833b0184027819d03920a2c6e88107097603e20e4c04f009615042a6419d87f2041c2174141811a17cc1ff8299028206740dec1b70aee17740ddc7170d7a1ddc594875e836f346c3cb419d8b2e018c0328225032709ec125418f809e012c124854d014d050604685f3024e0aba095c76d0ec61d845528764822f023408b88530bea046640e8859009e14b4428857f10820ffc08c882b02561b844058e0107ee20e2095c3ff009e14b44288d6b0e321a54271857f0046019c3fb82d31a52369c41c884b082e136440541199ad61c5c35584e3009e0124228880b20ea0c6c1978df31071045e2fb87da81f30fe4218408d8092013c1b587b7011a013c0258119025603e408b840711d20f2c084882081f3013c02487350db61ccc20380f8825740cc4174119822e100c3e64117811a013c02480f991d22f22046c141011a03e420683a9036d03e6095808d022e050403180670232210c41684030fc20f8c40f855d072a29fc07c884c823304ac04681170282063c0278823102204642968e050afe209a0c7c08d0256050408b841100c6013c02680670fc234bc1f1858f08ee21bc1c78e0f0b0615fc3c841178282207442c88411c02160c3ca408d8256023441c814103762102046c06300ce063c08b87e1011a204a08bc18f13ca0504031804f0092019c40f83db022d063e0a08063009e0124033855d033a06ec41d81190816063c1ed8bc8831f013c02687e10b1e16a44378477031e0e3c41a8a5f03261e2c626825518e906ee031806703761f84046c08d07c506ee0db840b080e20b20dbc06700c60f6c0278049179106760a08a3f108620bc04688231a461c543008df107ee1fb20a1c7fd011a2002095c12b0285064e026804908c62ee41a88c50831f013c0248cb5179a0d4465f41438be61f9a0a0c049009e0dac3db412b8092013c1b587b70bee09b408cc04f00c6019c1f18049022f102c5e440fd89922dfc75640ad88063692052c00105522c6204fcce3013d00b608a802d06c1027e51189cd135627e44838a1d140a13240d0831f094100b62148c1f04d21b2c15b830f02460bf2000c0010be600b2000cb39000100b60008429183e027413485c3095a134c6ac84fd070a041c0528143005a027c7cf86d8813f2934053402d820e00b40008383085206a4606826d07b21522016c0010852307c04e82690b8612b42698d59035213f41c2808b19f23cdc8018e150be60a640f880a5149a050c0168c0d04ee1e042d78a4b09262cfc4d48167187900b6134810d065603f40534001813e02b40de80ad000210a427e802d133617cc803402d88520724016808b085213f408388bf134623bc2f984cd0b7a0c7c0ce85eb0bde26a414c8652805b10a408c85f319f23a94197842909fa17cc01685eb0bde048c4338366815b10a420a80ac822b10a420a40ad84fe027c214812a813f027c0458117028203b42a982210b921c9c083818f0536182c82b409f8116045c0a08553015a08843938429035216e47ff8fe905523a9404f81150a62164428786c31aae082c1b58365061e172c67f845d0e1212fc73089e1161905060568117085206a404589cd11a20a4446c870319e636744838fe913f204244468a04815b10a40d48a0f0116045c11087270b72154c0a08fff1fd216444658a0d13e6042414880ad0cd627fa0a0c08b0442240c465829b03d5045e08388bf085206a44d5899b0002022c4d28e390e16195408b89a11e6e3fa414c88ef033a39ac4d484e703b5045e4cd8e390e1a18143818d4f0e121aac12080918212268a000c42909fa170c10081a9020e000479b8e991fe614c42ba80910e4e05044cd89ab134a26844d48e390e121c0c38687790d56353c302847b0482269c4d18115099e1164197844b022e29320a0c091085206a4045814111a20a440cf88d90e0633cc3694141812200041008553022a022c11080910e4e041c0c781410536415a0c7c727169a22cc0cf8284822b10a479b809f03f601dc58440918852000474c85311fe63cdc17981070352022c4d689cf1422288c4fd8a1f0122242404f827d05e90246469819f039e0a6c273816708d2063c50c84cf08b2016c6248b9f0376064a000c2f3020e10a40d4878105e60aa4214810700020a640d4808b06961c9c5a68141133626ac45f8205040606dc71c87090d7a1c2c32a8703169a22fc0ce857d0f3a1e642dc8c0d021a182c2b788db1b02269c135811501220a520a0c4290352))) (q (ReplayFast.packedGroup 6 0x12c378879510560b846278bff0042097c1548c928013108c213872e800f023402780490016001c02c802701060cd40048f590f6a1b1407a80f907fe046420e811682331dfc3a8829b0f4903d662085410a32389c07a4009801200fe083872a8013012402787b720ea0024197813d007e1ebc3a584eb0e4624cc30e87a8807f012402787b720ea002401f829f0e9d020e00387b70dc21eca013c08d0016009c3da8f5900c6019c1f08c9a804f001c0468027007f012402781c3101d009e005808d17d6009c118800b011a325c0278c93009201cc057804d1896012c5fe803501e2034c3178b59193d009e005808d192e013c6498305009201cc0578059000e00fc7bb8beb004e0df434c86e31e9e2e9a013c04f1926012c5fe8305009201cc0578331193a009c34d837f0e9a0fd441a89510ec9009e0258bfd01e200d40268c4b004e327a01fc02300ce2f7c61a803f05ae324201fc04d189605ec01b804f19260124039804b17fa00fc15a8beb060a02bc078814b00ba2a142ae86911ac20b9202cc00700160234027804d007e008c024804b00ce01cc3f184d11c6604d467d8bdf05ae2a6402c8bfd192e312c6498beb186a32440578305018603c409c817b056a183c02e8609150a17f4348833705960cec04182e519aa213202cc04f0092016407cc00920ea1eda02cc7e3026a1f9c3a782a10eed001e02c800708fe1f8a003c059000e1f8a02cc00b011a0504395804f009201cc07c805911e60d2c031806502ce3e0c3da842104f6046412c818e82cf012402788f30696050e084842a82831cac7ac8059009201cc02780f903b223cc20d874f15d6002444884b70fce1f2c2e487450df504ae2658d3081f3325c1a88c9281eb018403281ad0256086200ec43d087e211a005c08d009e012400583ff06d623cc00e81a9101e200c202840902850076027804907fe23cc1b583ff00c6013c025806707c60f2c6018cb307561ff2005c0f90f6e03d407c801d02d6023400580070e7a3e0c378882b02821e52005c08d00b203d407c801d02d63e0c0058aeb08fe0086428875502ce1e52005c08d01ea03e400e816b09e20184032800b07f6134c28b821905521cf2005c08d01ea03e400e816b09e22c6c005847f0fed002e031806100ce019401182d50042056c046805901ea03e400e816b1f06013c0058caf187232a40ce8b7b1096211c2688e3307f2119440c876b10622fb411c85d2833b0b2c3a3806100ca28f410c82a90e61002e0248073009e0d441bb8767001632920b5c859101e11fc003401d8e56013c00e852d01f202340b582a90f6e01643eb877702ce1d3a0b5c0f50fcd01660248073009e0134627835118a5007607a87e701f2023400e87b70db63e0c031804f0092019c479842107c21ccc2368738803b023400e86f10e55007607c87b7011a03e403280670a32007419a804900c60184027804b02d60aa41f08c1504f6086452981b500b22eb20c7c18f0f2505ae0278049085a23ca0a0c04900e6018c027804d0096019413d81190ffe0b843eb401d80ca3e0c28c84f10b8616e4030801d00460ccc0a088290ffa270c4138553063a13246db870b1f6e066c22584d504320aa439941419f0605043fa87e90fd61fc42bd87068283007401183331f06013c0a08801106a0b846578377105d05062788f830b8636d46d98dab1012213c28f855b0d6a139427d854b1091045e21481410f8903e6046819c81eb02340ce80f901ea1edc003c08d09a238cc67d806700c60124039804f000e0d441f18cb2800f045c011806705ae2f7c65480071871045e031806709de0a941ef8cbc800f013c657804900e6013466181dd000d03d607c808d009201cc14c804d00961edc6a687190e2a045c0dd81b901ea05ac1a88c0118a609743ca416b809e013402587ff0f2903d6367808d053206f427485bb009e013402585c508ea1f4c423843d0986114c07a8c011376314a07ac04900e6013c026803f009602bc1a8834d17fe313c3ff827901ea075c0b541bd9aea16ec046804900e6013c026803f0096299407a81db0e4206f40ee8caf015e262c30b8623011a0124039804f195e02bc21f8339175107761a8846318a506f60de86d683b711ec37981bd86a2330a0ddc2991a9a1c5c35e84e90fb6013c02681bb0aa6166c23a8b248377013c026884b1bb611d44284117811a3ddc3eb80f9022e1f6a0dcc0f90fb5045e267808d022e0184027804d00ca14642db84a903c2086208bca9f022d046663c835118ed045e14c81bb1a9903e6046804f009a012429680f906d623cc531880681f3175c07c83fb0232175c08b41b79002202c6e387fa833b012402781c281f3175c07c847f023103e62eb85c901f20ff208bc0f90dc23baa07cc3f70532013c29683ff00c60184011804900ca019c1698da701f2045c1f990750e7e1ef42ae87b31ac236b4403411787fe107c20d819d022e201c413881b0fe237dc423419d901e20b440f87f91bee213208bcd6b08e61c6c3f7880515a6209207cc843107e2794515855d1a89023604680f9022e1cac02785c90bf214b408487d707fe1f2c4db87e6822f023408b84210e55045e2fa808d1f06045c3958427033a213c41b882910121614383419d811a03e408b872b084e036e01f87cd0e3e1f2c3e280db0f6d063e51b87870efe) (q (ReplayFast.packedGroup 6 0x14e05d8033162a02dc5a080ff087e0f0c5a7834706a6403c16d85a516922b7c69d87d300a502ee5a080ff062a3d12020c0cb169d00ce01980378a1e2d3a019cb41159e02ec5908b3b062e2d2407f80b9001a110c220818d061a00dc57781950bfe2a54540804100663aa404080530bf603040744037831a00dc02989568177066405d806b062e2d0205dcb3b01762b3c54a8a811682020400683411e562d12034c0b914e9014e1e08b37008e003402983071e91014e220843f07520f0459b830705cd003656780f71551002e443810714261134005800d00d21094029406980160fec0348931144e26bc48584c309123dea034c44d001600341c1832507ca3d5c31b4053870613cc19284d306de09a400281ed0b4e01a2006c00b07f627bc0068e1f144d00364ef87031a9e0f943f9846a801704fc3508053001a113c005856313de0e4c1d1413f93de27446a783ee801b33a44e8800d13dd014e4f789d10726014a005c93f126a252c33489370726113444f83e51b9e002c02984b906ea1d6c735895309a213cc4a785f70a2104f6202887c8063155c2c185bb0d9a094c4c44029872210fc2c28940804b00a401280308273158422a83a2821f101452d851c82170fec4e640a1814202f623f826c814340b41fd813f021602842eb82b309ba170409e83f9034e04e467a80bd1dea14e408784ff0396085c28282150a160ae454e413d8216028423f813c827f042c05085d7056611fc6b6813d8bae077a050c10b08fe13746b885f30d1213c44a483f91de610541fd83ff04ee3e24155845f19fa1b440878147042a0574017833319f20f645f78c7b1916028458b823d161e36c448f4139834e08dc159820f0da1042e083847f021604e41fc8aa0827311fc085811b16aa35c470081a50272205c1fd858882730a6458c86028237257c4cf864d13d5046644e899e822f095c4e8410b88fe041c1fc85f30d1204544a48ef3082a1bc41fd85e90baa22a42c481ef0b7a278453486e90d66042c3648ebf142d042e4f3835512bd03e6296858d021a192c2d683b906e22c8c13987ba81eb13ac69e40db8aa60bea06bc43d0986223a003c0070399033e003813e819b001c30d40bd800e070204fc00705250236003844680fb001c03e4083800e2bf2039c00704e1019e003821080cb001c5464063800e28e2030c00708ad0166003816c809f001c3d8404d800e053a025c00702ad01260038228807f001c3c44031800e1e12015c0070ef9008e003839c8043001c018401f803e00842f385e3092e0fc40158107046e10b41c180228057001c3804021803e17d426984f10b8600846a58e5700561d0c74d8dfd0916307c01f804b00924032025ce3f1b15012600f85f50e8600842e1810d1cae0a0c27884d31a9617c40248e9b0916307c2f98150807f13c401085f10b8600fa024c289078d00fe1448497021a033c26983c7057e112a015c02109e2125c6a580cd1bbe1d0a013c2871931008600f85e5046e007c01085e50047001c0d781b11c3a041c089810b023610ec0188069032e0b3c0ad4021803e179470e85910b2614fc2e1838307120bfc003810d068e0d1429e82c11e7e06c40d7802b0061007e112810d0b86008400f8ec1045a0ecc2d58023004313c4331401f844a3fec08684d300420a9c011858b0352006424b832902ea0fc400f4023800e13c41128ffb029e001c2698fa31f3a029c0ca8ab50a210086362810702262ce4216401f8b86162c0d485f50cde10b41c382bd03c50076202800994f210d2003c00907fe001c3958109020e1e7c3e5801f0d6e1c6c00e401f8dd60fb43e284250f6d00766bd877680131cac7ca82990212001c031804f0096019c004847f07c609b41e587cb12fe21141cb88108013001c3e58299001221044bf881c80131f3440a840507b9001e3f3803f0012001c2f985f5003a1cac00f80230042009c14c82a90fc61e7c3af84930e9d009e03180491611008639580070bea007c01180210be60132011c4270fc1007e0318022803b1cac00380590042007c00e859301ad00762f985f5003a0084000802680b317d40318f2d11d2109c39540239e5a109c474401d800e143c39585f500c6008c2f98f2903920072026c429004d0076010826d003a2a7c7c1800700c2019c026838d0116027c3f187d70e9e1b1c3e8404d800e0e0c013c7e301b61f6a011c06500c6064a00fc04f003e008c025802707960e7a010c00700c2013c02480670041009e00f802308424022010c5cd07ee0e3200ec04d009207e2005c4c501790026003837500c2019c3f385c300420e3427884d307ee0d141fd83470896066c0138da700161bc439a8f831b4e00742de8009103a206c3fd88191c3e139419184c31a6900266d384f11b7e0ffc02c837500161bc40048da70e6d016642080731005002e2788dbf07fe1ed47c18995085a2d9c3db800b00b201ce417883d072a279202cc05914e6204440d88190f4e1e0c1cb85850c49009e030800700ce00841c683fb07ee3e0c1ba806304da0f8c013805900e6204435787fa80e701840038067071a0cd4024807306ea29cc7458bac80b3013c41a882108da2002013c06300ce0f8c027804b0b261bc476083cf07fe0e3c39a8edd036e1b0421a40219f0633e40168995009e013462a873880173e0c428804f009a) (ReplayFast.packedGroup 6 0x16f472b85f11c92218c2e3885d053222142be821d1eda375c44084031c2a21d201ec87710fa21e443d8043018221d4216803d0352159c44380471101030657d88850aba1efc44385f51671010e43e887b10f221dc05b88830aae030443a832509e6117c42d8043167217cc44280531b95030643c857b10fa21ec2008fed0e0e1acc35b88810e36150c443859120a502de43b886d016e03042fa80c881830fdc43b80b701820fec442887910fa21ec2008dc70d8210d41ba84f881830fec1fb80b710da21f443b80c101930a8c44140c18352013c2118670816f21b443e8877110e0fec442855d016d010e43c888710fa21ec21780431cf20b741348874816f0fdc05b887a81770fec44240b79cde218a057c88310ee044c16240a98e121c5c70440a38d421a8c66587091c11027e2c68cfe8127134c1a4408592f22662013c027182101fe0328f8680d3286c50489ef1b9e274202fc489165d017614e854e80a70fac386404d853a08842c18484808b16041cb8e070e06174424684911be5010e2c0840519ee1e3435484991ca50106606800e807b0d2c1d48407085a06a40208043072200f429682dd1bf2369c02288a5114e22842c083ad1bd239ea022cfed01661adc2c0870d008a22c2023c4e905c21e32022ce1f1155010e2c282e1080e010422880b30d56411445340419126278c5588894807b22bc4518ab1115900ee2df8af280730b6415d403784fe2c1201ac04d019d00ce03e85b2802316f4366400f991600e4643801117f62fa4007807900f60c0418b8313190600dc37c83a907b200cc01c8c0f191e320c6408c8700222fec5f480f1006a010c01d8c4510e230cc0c3804502e100ee01a80430302226201bcc8f190e00445fd8be901e200d431a86390c5600cc5ac80d1012631146198c710276034c1188084806702e4607400f8072321c60780b9174a00ec01b8039190e00445fd8be9018603c401a804302022cd4019807f0752323c64180dd0c72343c007817903162f042ff8c5a807700e4643801117f62fa40788c8d086601a443e81770c7a2f0431981230df219ec63f83a904b62cd4638403980720ea40088bfb17d2030c07880dd0c6618f46078bc7174900e6607803d06322cd401bcc7100222fec5f480c30a4e14ec02f80370c7a18cc33d825d00b63112008c01112ae322a008cc8b0782320c1d48c0f007232340298041014610cc643803d0022323c18c804701fe303c01d8c71013e2fa400a818b113100ee0c680470076303c02e8a4f0d22316c17480bf0d76118c62240a390fa00ec607811d17822b9c5f44053806a2fa2020cc0f01ee2fa201dc03b00820d2c01c811f02121b142584041807603ac645403b991600ec1a58039191a2d4c1e08c83069e0d5c6438bc10632028a01dcc8b007604745e0403d81622e9201dc039191a0d2c1ab82f9190500e67958c8a806f31c407d823100be00dc63f803b0c6618f41dd8ba4806f073c07d8037188a09740bf81690c8214ec05b80ab18b6074c5e04037839e3bdc0f281b5026e0052019c10107b60ee46418011860e323a006cb41007200440068a9500662ccc1a382d0802300e40068a9500a62cdc0088abd1552110421f834b06c62d141d582eb0d2218ec37c400d8882110c0088abd1552030c0208043150202042fe86350c4217ec0298b370072003401b86f90cf6376416f81cf048e059457f805b15de00f40c28b15013e2c8201bc011157a2aa40618041008600dc540405380662ccc5768038806f02a40408036807300e4020c035155100e659d8acf017200cc5998011157a00342208039168a10cc55480c3026618f4321868b0c661a743a08f07166e0ea40294039807204945a08b4f07ea2aa402083d90bea10ba020cb411676004455e83a90772010459b40539bf23cf41a5833506f62d2201ccb3b00222af454a8aa9018602ec01c4041888210fc1c04039815e00cc5998011157a010c0068443088217f401b863506960d4406e8b37075237e201bc443088221aa019cb41159e014c59d831900662c8408083e30b522d3a019c441087a01045408037066a00cc16640378162014c59d8011157a2aa40618039006e0c0c59b8311152a0354253403780222af4021800d149e00dc58a40538082110421e8309059a0cf4540404180662aa401c867f0d0618cc0088abd0086110c22080c30bf6014c0208a95017702045404053959e02c4540404180222af4021800d00ba00f458a804103a62cc2020c011157a19ec12f8aff03ce016c5a4818715dd00f60c58b4880670c2c5a44011806600440908b448023004401e8acf14da10cc59d8b41169e0c6407f8471019603a2008caa9007a00cc5678011166610fc1d480e300822d142198b3b16822d3c3b48b37008e0c0c14b868b0a1e2c545a4818b0fc901061de8b40807b2d0407f84db07520f0459b801116660c0c21f82970d1a00cc567800d023a07f454a4033959e21f45a08033167629b407f831916262d3c06583e28023010459d803d00222b3c019c43316823c6c5a2401180662c540068acf00a6190c0084053807a010459d84410d1e2d040758f1b07520f045a28f4d166d00f65a08041167600cc58a84411e5603243368957023a2d143b48b3107522a5459b81d51e9a189c01e4041959e2d0407f831514da014c074804108e1)))) (q (q (ReplayFast.packedGroup 6 0x102028c00113f5011e66685b0806327f44b0829d134100260698a3b080228d2000c00100620024491889b13dd00c600485d7014e00041d0892280130fec0188009015e0fe42ea4031801213442fb8e3307f2000449340098062226c02380bb017a00c40048d70808f0e8401840098bae205c1d0804700122a9a023c2991d02041c06587c88063000405e8051017600c423f892c8063101440b80311b9e011c48d4051817601a4000892500a2164c3648ef3125502ee05d80010742247a05dc589020e02ea050c6a90d5634b438b86e909321962034c06904da01a41d080c880d30fec1fc800100d2249c2008923123e2b146e786b31256135c2b6847f145e24b2034c3a907f204341fd80a1080213445ae8ee90bee045c6de86b3014e03740348a2f144903760868b5d0b02032c40b8d29053213ac483801f1d020022053cda90235028605083f911920fec4e284cd13c60e440868b5d1dd217dc5048a050b76160406e8a011b8a1f0c16581390d4e086c0a386fd014e099446d40dd87f204345ae8a090b020ea402184d113c628bc38b85dd0cb20a6427589011d021862069c4070806295a064c001125102de51089fc80a300044984029882e2f9a008c6191411000623f80a1002208c42e08a0f11a200041ff83fb07f227ac4e68a0514821ad43678051142e135c2b68029144a02dc40b819b01a60a645ad844b03a210c477a832d1f2100a600f801113d60fec4e683f9140a00041ff8a411a9e1afc5078429084e276c72f89f8800300440508a0f003e0fe4502802901a623444f583fb139a133452086b50d7235dc05b8a250002041c4ed89ab10ca3aec7dd8a1c816f00444f589cd014223443678051142e15b426b84cd046202dc50e87ad1f263f6a05bc43f09c61f3a014c4050806289400089da8023007c00885f30de2032405b80290d5a268205bc1150be61ab44ce40298b2e007c13680b7046200442f982770de203242ac840701ba2cfc4aa821d133e0f64596802881bb17cc35640b7802217cc00f86ad0b2e08c4008801f0be609dc37884f109a2032459f89a9014216443d688bf07b2269c05b8149185503260088231003e165c13f821f019206d40cf828d0002038c2f980d103de15ec07482950b2225643d685eb0532108414080dd0ce60e5c355885681d3165c136821f0b7e1564074859707f22c32074c3970af610fc60b823e81c7004400f84271dd9032606480a11189032607680a11171004605789b907f2165c5558aa1080a046c2bb85591312004411a80c90932084a06ec0dd140a03a45048a01029210f407189a304ee2c3c4b18629140603ac4f8859509de39ac72387f304a23d4c6168607185503ae10e85770b76156459486f70dda0e446d440e9940206d45028b0f12c615f4074847b01d6164450140e98292131c2aa40e381ba038c58780e881d72804502847b140611f437281351b2e02fc13040e994020bcc0df40e384fe2a8206ec0a11191002e0058a1a81ab0e6c01040d3814223440cf898c81a306944e940cf855216ba065c5570aee00444c4821b0b3d03262ac85770b7610141c985d9163a14a42958182816f058428940af820e007a021c65f13e210144fe403d83321f7a01ac04b13cd00265aa8d71023604245508e03041a0e4c2028035135625543ce87990aae0dcc0188e070f82002440b824e806b00d44b5829d102e042a01ac393080a381c37a86a10aae03b44c48d8100220e940c6821f044618c200fc877003e21cc01e888510fa010c0578881016e00d443c80bb10f603244438df1081218b2064c58b0bea344a05dc87710fa00d443c8043007a22142ae801f10e61efc20088871b9e013c43f4035816e02bc440804310fa21dc01e88850aba02ec43d8393018200d444340c18afe0d7a05dc0af1102010c00f8873007a221443b855d0832221c0898aa71ac102de021887d003e21cc43b8875016e013c43f86691bee21ec20c8878816f02bc440887d007a221400f887310ee221c17b862d1be102be021887d007a221400f887310ee14b479e8da710fe0b2c05780fd10e902be021801f0a5a3cf46d3887f10ee00f444288731cd615ac43c4043803e21cc43e803d110a220c71c870b0d2a21dc264804310ea0d0c386860506ee10e405880b7058e1c2435e855d0e521c940578d810b3a093481e40af910615f443140439106010c43c80af0af239ac4404043803e21cc43e803d110a220c71c87031a9e36f402140af910600f400f8873110a38e43848877016e0b2c43f82c30b7239ac44080af1e7e10fc43d810d07261a1443040b7803e21cc01e8885110638e438486a310ee15741d18393008702bc43d403d90fa00f44438ef3008500f623f8877003e21cc0218883007a011e1c9845b1bfd010e00f887310ee21fc1fc887b0086221c09e8dce8087010c44d8860808721fc050885b003e21cc43b814902be00f61fc887a803f0fdc43b803d0086011c00f8875006b108c0d4401f90ee02dc023887d10f63fb435b870d07f62214278801f10c2338401a885a808f21ec443887d07f62214701858310c5010e01e887710f60e4c43e80b7066a1ca439288830aae010c443813d0aee15c40048e071c02093a021c87d09e2007c4308043084621d47f680350d6e216c3868ce10175010e441801f10c213c42c985570726) (q (ReplayFast.packedGroup 6 0x13a004c0551356021402a800913f227ac051855d18e61acc351839707461bfc35b870d0d6a1a5c1918e550a36398c70f8cf114e61234147835917560de4293863f002637d2051c085140901560628553010a16e40818dad009e134c02a832313c234541f480a3091e130c26586b304363dc409d4055821a08c44f189f100aa28040258a2f02a604c2051c5531b4a34543598d4f0986132c35586bd0d7e04ec05181630f7104ee4fa804b118d03162a980850206031409d857b015204c435e800d0b3904ee08180c5027602a473e87031a9e27846d2413b810a27c2081c0850806101c1ae40c5810a268c0ae89a081070dc427983830db2055c6d3806d059e2c6c2d08083018a3c8409d8021820a0082041c3250706307c1e8809d0206020a0abc3250706134c279815704d222240bc4157864a0e0c06285a7012503161928383024a41d2061cb0b020203141ec815b0202146425481990256024c0ab8b2301f6013c3dd8171018504ae09587b482b7040479d41538ee6032a095c02d03520214093842c82530cd4074411b81962c9c493410f967203a2061ccab175e0cf466040a58726043a04fc58312c901a66ce896480b3387c50d8059153e0544721893080b301a474288d4808b101402287151a3e05846e3804f1aa602ea022c405102a35ac13788150bea027c02289550b0638644cf4045853a01644b087bf008a156c148824512cd016614e8059004a2a1c09588b8813f205404f80a90df601145438c470061027e4aa891d0b06157c74187bf133a311c4d0408b8bea007c026c0cb020e01340618926809b27fc06589a3009a354c464808b0e2a180481889e28117268c504861912c6350c8308d7b1406275c1ff8e15008501364ff89a31412013c0458a01153e0132045c9a31412191c3818ccb011601363b9804d12c5022e4d18a0912c600940218d7a80e7033c0858eb90195014e0288dbd0195013e08d809f123e157c039801f009e26fc083808b014a266c0ad81f311f1013e0398085138a027c00f80530b162cf402785f50bda266c0ad89c90d6223e2029c073010a27144e3840309e2027c48f801f139a02bc4cd815b043e014c0b589c31aee26c414c8fe9116a23e204fc01f00e6027c4e18427020e06a42c4409f80e604a42ad809e8253271c04289c507d61c3470f8dcb13922a7c460407380e6274204fc9c90aa6013c4e64073803e041c4ad899b023601cc260891e80e7256c4cd8711053a08842c1811b0bae27344e08fa10aba1a4c4e288c1138e0ac454f83911392270c23984c30212272c7278c4705ed00960d184d5041e07140a98e1b004a05a42c7807d00e605cc0fb905b055e04b4094853680e70434177866f00e6027a0bac489055a326a04fc5b1013e2aea0a7c4ef135100b6016801e81530a3c05441318d661c247318174806b050401a88c481f70424074408f8322023a073c955135e268c4ce899f0b06381206dc3991f563b52023c2b71e4e011a061ca09134613044b1400d8b8e04240a7823b161e036c2e381070186173c3818cf31496003459f81890b263fa421383bf0f8e409a006cb17029e292c0068b3e81b7036c08485c681b735c458b814f161e2d547018a3e8187053c073828f167d02e66b5890511f502a6079813080a70a3c02940a38aa60e5c2bd80db0b463e641d88437086a0c1c07d903e803710241c885810146157405486ab075e030c3a48e0b086a02e4691801b0a4d05ee726870282f3169c6868348829b3a3c074408f810237640a6808e8017002c50441779326380a0bac8ed13c505c644b8413065e0da20b6cf9d0a3104f609e80fe82d71ae438788ec82d3085c81b413181ce249a04bc0b9026218fc3718081012e0ddc7a7405380a639f20b3c43d0ab600ea022c40f0089028e2ae80a30749023603c807107ae02320b2c4eb1d99058e2cf8fb0822b1014204811482c334b430088ec82b3056408b415f87b233120aec397015a1acc35585a3047e2caa007c123001d056e324811a82b3237c4ae89630a4222e2042c109003d0006000808482af0004524415180023482079c00101e5039e00080e6829f000454d414b80020b220a4c0010f45051e0008a82828300042a2413f8002184a09ec0010cf100de0008036827300043c041378002243a09ac00117b104ce0008680824700042fc411f8002286208ec00111a5046e00089ce822f00044b6411580022962085c001143d03fe00089ac81fb00044ee40f7800226f2078c001144d03ae000892e81d300041fe40e3800227b206ec001148d034e03280670365033e0008a108197000450340c9819e007a00dc21f0b721c5c38a86ef0c02058a006c26d14960a3c1c885651cc61c24064801b001a00ea00dc28f1cc61c243818d4f0b72087c0ac85650752263c065857512fa265c2e184f70036034c24884c90dd235cc4b8401b851e398c38686050e0633cc6a7821f0502006c7d0849f11d622e4374898507ee25c472f856b12e6259c197850081a70a642f88869085210844b9851b1309032e1478e630e121c34302821f0b720e442b286670dde2614247849507ee19744b889971cbe21a404589728193292c1478e630e120e442dc857b001a1a1205ec0010d022662011c023064e008608180208177000430540a789ea019c289406980021c7451340418002) (ReplayFast.packedGroup 6 0x15600a80010192008c025846b0d6e1c34057800880a702c42cb8013003e02bc029840504cd014e00f80af000204242bb85530b2e335c2ea4001803e00a40008085005b019400980cb01d6045c3ec80e28053041c01b400d80ca16040098409072e36f435986ab075a0b7435b871b00e614b408380bc800302bc01b8013010a007c014800d000202bc05f8065005a04544be85dd0e2a34b438b86ab07b204fc0348dbd075a326c00e804f05ba04b404f837514a900b6014800d003e02bc0428013084a02f4000c0af00ca02fc202851d00be1adc80b804f14820002014c029015e00da014c01300ca0214065851d0d6e00a407e8fed01c500a60098065010a032c20280af01fe13cc0148c47011a163c085802d00c2045c21f857f0bb6047408f822100ba1c544ba80ba8053032c032851d0d6e014c59c804e804f023c001400f942a29c44f3400b810a03a413482ed183e003c2c786d9122217fc03685470015003e03c807700e2003c2c780270732105c014810902260f24088806b05e2018c0638055018631f2013c00f002604a40278027008f109400f40278706134c2c784f304d2307c00280df03da021c06681af0356027c05a8026801f003c1fb804700de0084192838309a601e4279817904d204941b64021870601c403b84f31b4e08241678219157e0082037c38309a6004c27980931ede307c00285350411011e00783f7001e0c941c184d300f202ac0bc80791b4e0f14023822b04e601ba01cce2b0045005e27a84d3002e00e203ac095000501a61f2813507260372033c1611b8e02ea02cc5df1cca081a02bca9f140100de099803700fd00ce47280c8803302d4022813280070034009801f0006090c02c805701c200cc0348067003101a6001801f020e035a019c58f00ea01ec13a803280b301a40018cc48013002402c404d80120132012c0090049035e0048174806b002401a40d18012039a067c0090279002e004800a8193002450440bd801202f2008c0090021031e0048aa68003002400040438012010a061c00902a102fe0048148816f00240a04037801200da05ac009091102ce00480e4816300244dc40ab801218da053c0090245028e004896e813f002415640978012289204ac0090855024e004842e811f00242184089801226ba040c00913f901fe00480f680cb002407840318012286a011c00913dd006627a801f0cc603ea001c009010a003401180af01ca0f9c07480c300be13d400c80650006068c018406589a60f9c0f08345095100c65718040803300240098023010a039400680af01d200640048c9d002200c4583806502662ac454380e680cb00244ef80b70165008e042800d07aa0f5c074803900ca008a01cc4d3014d008e004800d00fe02bc086808501d2134c2c7801f07ce004c15684891d920204224822700720be40828023068e2a2a01cc3d3007204ba040c3b7202214bc1c5851880ff007c083800d07aa0f5c04280e90082019603284a30cc5015e02b83cd0c9616d2006c00d001f03ec00f400d80120204007800d003e048c044815f0012048c66080b50752023c03f80ef01c2306c60280c717e101fe807807e811f00240918cc481130024040800f001a007c0918389198a002409183d907c60ea45f88c1b01de038405880c71809017e004805e810300246b880130816002400f8107168d01a600489d50025005600487f2801f0024091800d003e04243f98bae801b00240068015024601a400783a917de05f4118823d04ee31ea034c0090286007a006c009002a007c091806908560ea40408bd502fa08c4786800d181502060048123003e01a42158089010203a419a8015001a036453083a9046205f45cb80b109bd02260808f2902d90206004801f00d203a419a8015024610ac1d48be50df218d43718ba31e9e04945df407f8952024a00ac009003e048c00a8121024a2eca00ac009003e048c009812702422fcc5fe8a6101562e640408855002a0eec04b80950c7a18fc60081d90c3e1b8c05f808f17e901a620d83d880ab0024157404b8012277a009c26d0012012c4658013010a007c08389a513fe284c0678965098224a454f80251416120c4f9404b8012021400f8107134a012c02a89ff1426033c29180990e2a13a427185dd13b228342078c4713e5015600480af1459012e004809f1425004e00f810904da00240098fa704fe222c4ff89030012284c06786451196012c38a8ee51a8627646238a0c8097033c30082e312522a7c70f8a0a805b1354279838700fd004e7d38013001209fc44580cf13e627fc4818581072e103c27585e10e2e1c546968cdd1b5618440278929005a051c0258a0b02ce2592016ccdd00d1004e5098009803e004c00481070271004e0d4842702550026004801304d900260168009002717d409586f1003d002605780d1003e02142ea80091fd2109c02a8403002623bc29080a3011203164cf8395134d028e13b8a4b001a31b432b81e9133d022654f88be80270c8c00484f113620a6402a85530026088407680c90112231427681a10926292c0518a9f13cd028e2dc80d68027100c00484f113620a647f480850192257c0ac8493072a38ac525801312cd0156004808509e226ac00f89b1140a100c0428a05053203240d084930a4227ac3ab892d11a238ac50b80138096))) (q (ReplayFast.packedGroup 5 0x294071400b803e002c0148085005a002e00f8109001a02a400080a7000e003c10f80170016046a00bc005000600040538013080a058437d81c70e2a02e2007c0030026249c46e840502c21c5407a400d801a007c0488005000600040538013080a058437d8715133a35ac547400d8006004c07989a3001a26a42bf8e03133d003600180f3000e268c00080a7000a163c623899d1a62130c4d385690505002e0458032800b02140018001014e004c002804f0016010c00789e11a3e00342928e0f1ad615442ad89e913ce1634230400f80260214021800b000a013c0018001014e278c4f8808b120237c42c08eb0801b004c2028e2a801702140018013000a013c02880cb155a003400f4005810a000c00980050016045402880e3019604d42c080a119ee380400e82dd01fa0dd419280aa801700140578085000f000c00080a70026022c022801e800b02bc04280030026001408c80cf0aba00cc3df8467134100160428005016602bc0018007010a000c00980090016278c4eb801b13e1002e04280130166000c28e881513c21adc38a80ad1b8e274a004c9a3133a11144cf4007826e177c38a8d2d0006052c0654005810a004c1c186d9000e024c00284a4800f0c9400080a70db20e0c2698007042e3a3c004907502aa00842d34009800e000405386d9042a020c05780030012027c301816f16ae12b2004c001014e19bc0928b00800f000405380830db202bc7d18007013a026c7cf82190a6601ec0ca84ad01a601b401782d70d95001e00080a7010a1b64192838309a641d4003866f078a0532003c4d300b6402c03685a71de1000e001804f015e01940098023000e012c1fb80c902f60022003c065004615740098003009e02bc04483f7019200241c987090e06353c00380810dd2127401d80a2800f00040538003009e007c26984f30706145405780130b1e10941c29017183e09a453e800b000a01f404e81ed076a16942248215000e08ba001c0af00ca000405380850192002438486a3004615741c9875b006220cc6d34001803e042402980010026000c502809702ee27aa001c001021e0054007804f000600e40644003801e013c0878027002a000400180b71c560132007c10f004e01d41f380550006041c00b808d008212d41a28aea8007043c0138003120223f408388fb016a1112001c0130002043c03a858f002a02bc0018b03001e00cc08c829f0726267406280c1029e0182007cb031cca1c5430085cf0b9602a424889a3014a267a001c10f09d6000400a80af00ba000c07c8a9f016a016438a86011c3e003c500405d8026000400a80b501a2056404c85831185) (q (ReplayFast.packedGroup 3 0x3c0038405102a019c38a4007801a1dcc00180071346258c480816511910026006800b003e042400489e30aba004400180151346258c24d8e871192130c02b40098016007c084800d002600440018405102a002438a85230c02371c70f80348023000405381090006004c00c8010801b00340058005001e006c36c801f084a007453e8c1f007a0274024401d87060c9421283d1183d006e0068001014e001400580e9002f04342c783a7082e0424113803f05e2036a007c00b0002029c0028025028a003c00f8a9f0b1e041401585a905b61c1406a400f953e1b2c2d3804704d1003604280030026032c07e8323006e) (ReplayFast.packedGroup 1 0x1f020e001400080a70016002400380170005001e00880c68007004c00680090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22771 : (runProg 6 (evenMask 217) (s22771,get4 s22771 0) p22771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h64 h77 h78 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u74 := (R u110 (R u78 (R u77 Z685 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4524,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1182,(R (R Z5626 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2402,(R Z7282 u64 64),Z2402,Z2402⟩,Z3331⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1469,(R (R Z5989 u70 70) u94 94),Z1469,Z1469⟩,⟨Z2674,(R (R Z7747 u64 64) u94 94),Z2674,Z2674⟩,Z3620⟩,⟨⟨(R u68 Z592 68),(R (R Z5239 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,(R Z6410 u94 94),Z1818,Z1818⟩,(R u117 Z2848 117),Z3868⟩,⟨⟨(R u4 Z980 4),(R Z5482 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2056 u56 56),(R Z6678 u44 44),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3011 57),(R (R Z4329 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4592,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),(R (R Z5646 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2443,(R Z7500 u64 64),Z2443,Z2443⟩,Z3384⟩,⟨⟨Z328,(R Z5030 u15 15),Z328,Z328⟩,⟨Z1571,(R (R Z6112 u74 74) u80 80),Z1571,Z1571⟩,⟨(R u53 Z2736 53),Z7797,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3707⟩,⟨⟨(R u77 Z744 77),(R (R Z5341 u32 32) u96 96),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u53 Z1881 53),(R Z6493 u94 94),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u57 Z2917 57),Z3950⟩,⟨⟨(R u53 Z1038 53),(R (R Z5512 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2145,(R (R Z6828 u64 64) u70 70),Z2145,Z2145⟩,Z3084,Z4376⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4668 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1305,(R Z5737 u112 112),Z1305,Z1305⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7580,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3471⟩,⟨⟨Z387,(R (R Z5115 u32 32) u96 96),Z387,Z387⟩,⟨Z1706,Z6212,Z1706,Z1706⟩,⟨Z2753,(R Z7841 u64 64),Z2753,Z2753⟩,Z3759⟩,⟨⟨(R u65 Z849 65),Z5382,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),(R (R Z6549 u44 44) u94 94),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2938 121),(R Z4120 u15 15)⟩,⟨⟨Z1103,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1103,Z1103⟩,⟨Z2224,(R (R Z7000 u64 64) u94 94),Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1363,(R Z5822 u112 112),Z1363,Z1363⟩,⟨Z2613,(R Z7672 u64 64),Z2613,Z2613⟩,Z3572⟩,⟨⟨Z526,(R Z5211 u91 91),Z526,Z526⟩,⟨Z1782,(R (R Z6342 u80 80) u116 116),Z1782,Z1782⟩,Z2806,Z3803⟩,⟨⟨Z916,(R (R (R Z5434 u32 32) u91 91) u96 96),Z916,Z916⟩,⟨Z2010,(R Z6622 u116 116),Z2010,Z2010⟩,(R u57 Z2954 57),Z4272⟩,⟨⟨Z1157,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1157,Z1157⟩,⟨(R Z2293 u112 112),(R (R Z7117 u64 64) u74 74),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3237,(R (R Z4463 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4544,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1205 u56 56),(R (R Z5631 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2407,(R (R Z7433 u64 64) u80 80),Z2407,Z2407⟩,Z3351⟩,⟨⟨(R u65 Z214 65),(R Z4997 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u77 Z1487 77),(R Z6006 u70 70),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2691 u56 56),(R (R Z7760 u44 44) u94 94),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3641⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R Z5245 u32 32) u96 96),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u4 Z1831 4),Z6422,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 Z2899 120),Z3876⟩,⟨⟨(R u4 Z987 4),(R (R Z5493 u91 91) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u120 Z2068 120),(R (R Z6686 u44 44) u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3015 57),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4612,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1271 121),(R (R Z5665 u106 106) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2447,Z7514,Z2447,Z2447⟩,Z3412⟩,⟨⟨(R u4 Z335 4),(R (R Z5041 u15 15) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1599,(R (R Z6129 u74 74) u94 94),Z1599,Z1599⟩,⟨(R u117 Z2740 117),(R Z7807 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3718⟩,⟨⟨Z748,(R (R (R Z5345 u32 32) u96 96) u112 112),Z748,Z748⟩,⟨(R u117 Z1905 117),(R Z6513 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2926 57),(R (R (R Z4071 u15 15) u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2189,(R (R Z6868 u64 64) u70 70),Z2189,Z2189⟩,Z3097,Z4388⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4684,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1336 u94 94),(R (R Z5768 u106 106) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5119 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1726,(R Z6294 u80 80),Z1726,Z1726⟩,⟨(R u53 Z2761 53),(R (R Z7852 u64 64) u116 116),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3775⟩,⟨⟨Z882,Z5396,Z882,Z882⟩,⟨(R Z1973 u70 70),(R (R Z6561 u94 94) u116 116),(R Z1973 u70 70),(R Z1973 u70 70)⟩,(R u121 Z2942 121),Z4166⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R (R Z5592 u32 32) u96 96),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,⟨Z2236,(R Z7028 u44 44),Z2236,Z2236⟩,Z3158,(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4963 u15 15) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1403,Z5868,Z1403,Z1403⟩,⟨Z2635,(R (R Z7687 u64 64) u116 116),Z2635,Z2635⟩,Z3583⟩,⟨⟨(R Z543 u91 91),(R Z5217 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1790,Z6350,Z1790,Z1790⟩,(R u53 Z2820 53),Z3830⟩,⟨⟨Z938,(R (R (R Z5438 u32 32) u91 91) u96 96),Z938,Z938⟩,⟨Z2024,(R Z6634 u44 44),Z2024,Z2024⟩,(R u121 Z2974 121),Z4291⟩,⟨⟨Z1163,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1163,Z1163⟩,⟨(R Z2316 u46 46),(R (R (R Z7136 u64 64) u74 74) u94 94),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3256,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4556 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1215 120),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2415,(R (R Z7456 u44 44) u80 80),Z2415,Z2415⟩,Z3357⟩,⟨⟨(R Z250 u14 14),(R Z5011 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1509,(R (R Z6022 u70 70) u116 116),Z1509,Z1509⟩,⟨(R u53 Z2724 53),(R Z7775 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z5297 u112 112),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u68 Z1851 68),(R Z6446 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R Z2906 u116 116) 120),Z3880⟩,⟨⟨(R u68 Z1002 68),(R Z5501 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2086 57),(R (R Z6712 u64 64) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3036 121),(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4626,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1288,Z5717,Z1288,Z1288⟩,⟨(R Z2451 u112 112),(R (R Z7526 u44 44) u94 94),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3418⟩,⟨⟨(R u4 Z345 4),(R Z5056 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1603 u96 96),(R Z6148 u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2744 117),(R Z7824 u44 44),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3735⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5351 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u117 Z1913 117),(R Z6533 u94 94),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2930 121),(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R u117 Z1069 117),Z5530,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2213 u44 44),(R (R Z6900 u64 64) u74 74),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3102 u116 116),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4704,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5786 u106 106),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2581,Z7620,Z2581,Z2581⟩,Z3531⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5124 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1750,(R (R Z6310 u80 80) u94 94),Z1750,Z1750⟩,(R u120 (R u117 Z2781 117) 120),Z3782⟩,⟨⟨Z897,Z5416,Z897,Z897⟩,⟨Z1984,(R (R Z6566 u64 64) u94 94),Z1984,Z1984⟩,Z2946,Z4212⟩,⟨⟨Z1134,(R (R Z5597 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2240,(R (R Z7036 u64 64) u116 116),Z2240,Z2240⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4976 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1435,(R Z5954 u70 70),Z1435,Z1435⟩,⟨(R Z2660 u116 116),(R (R Z7696 u64 64) u94 94),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3591⟩,⟨⟨(R u4 Z548 4),Z5224,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1802,(R Z6362 u94 94),Z1802,Z1802⟩,(R u120 (R u117 Z2834 117) 120),Z3840⟩,⟨⟨Z966,(R Z5451 u91 91),Z966,Z966⟩,⟨Z2028,(R Z6654 u44 44),Z2028,Z2028⟩,(R u121 Z2981 121),(R (R (R Z4317 u32 32) u91 91) u96 96)⟩,⟨⟨Z1167,(R (R Z5617 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u110 Z2322 110),(R (R Z7171 u64 64) u74 74),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3263,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4568 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1229 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2439,(R (R (R Z7482 u44 44) u64 64) u80 80),Z2439,Z2439⟩,Z3376⟩,⟨⟨(R Z306 u15 15),(R (R Z5022 u15 15) u112 112),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1553,(R Z6082 u44 44),Z1553,Z1553⟩,⟨(R u53 Z2728 53),(R Z7788 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3690⟩,⟨⟨(R u77 Z641 77),(R Z5319 u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u68 Z1862 68),Z6462,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R Z2910 u116 116) 120),Z3884⟩,⟨⟨(R u68 Z1013 68),(R Z5508 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),(R (R Z6763 u64 64) u70 70),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3073 u44 44) u64 64),(R (R Z4369 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4644,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1296,(R Z5725 u112 112),Z1296,Z1296⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7556 u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3427⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1692 65),(R (R Z6166 u64 64) u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2749 117),(R (R Z7832 u64 64) u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3741⟩,⟨⟨(R u1 Z814 1),(R Z5374 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z6544 u94 94),Z1928,Z1928⟩,(R u121 Z2934 121),(R Z4104 u15 15)⟩,⟨⟨Z1088,Z5564,Z1088,Z1088⟩,⟨Z2220,Z6968,Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4732,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1346,Z5794,Z1346,Z1346⟩,⟨(R Z2608 u116 116),(R Z7642 u64 64),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3548⟩,⟨⟨Z493,Z5135,Z493,Z493⟩,⟨(R Z1763 u106 106),(R Z6328 u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2785 117),Z3789⟩,⟨⟨Z911,(R (R Z5424 u91 91) u112 112),Z911,Z911⟩,⟨Z2001,(R Z6597 u64 64),Z2001,Z2001⟩,(R u57 Z2950 57),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z1146,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1146,Z1146⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7087 u74 74),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R Z3232 u64 64),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5972 u70 70) u80 80),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2665,(R Z7722 u64 64),Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u4 Z560 4),(R (R Z5235 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1813,(R Z6398 u64 64),Z1813,Z1813⟩,(R u117 Z2844 117),Z3860⟩,⟨⟨Z970,(R (R Z5471 u91 91) u106 106),Z970,Z970⟩,⟨Z2035,(R Z6668 u116 116),Z2035,Z2035⟩,(R u57 Z3001 57),(R Z4322 u91 91)⟩,⟨⟨Z1178,(R (R Z5622 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7247 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,(R (R Z3313 u96 96) u112 112),Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4528 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1183,(R (R Z5627 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2403,(R (R Z7286 u44 44) u64 64),Z2403,Z2403⟩,Z3335⟩,⟨⟨(R u1 Z187 1),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1471 u13 13),(R (R Z5990 u70 70) u94 94),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2680,(R (R Z7753 u64 64) u94 94),Z2680,Z2680⟩,Z3632⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u4 Z1822 4),(R Z6412 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2893 120),Z3873⟩,⟨⟨(R u4 Z982 4),(R Z5483 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u120 Z2059 120),(R Z6680 u44 44),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3012 57),(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4596 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1254 57),(R (R Z5650 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2444,Z7501,Z2444,Z2444⟩,Z3385⟩,⟨⟨Z329,(R Z5031 u15 15),Z329,Z329⟩,⟨Z1593,(R Z6114 u74 74),Z1593,Z1593⟩,⟨(R u117 Z2737 117),(R Z7801 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3710⟩,⟨⟨(R u77 Z745 77),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u53 Z1885 53),(R Z6494 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2918 57),(R Z4068 u15 15)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6838 u64 64) u70 70),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3085,Z4379⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4672 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1310,Z5752,Z1310,Z1310⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7586 u116 116),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3472⟩,⟨⟨(R u1 Z389 1),(R (R Z5116 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R Z6213 u44 44),Z1712,Z1712⟩,⟨(R u53 Z2758 53),(R (R Z7842 u64 64) u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3760⟩,⟨⟨(R u65 Z854 65),(R Z5383 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1948 u46 46),(R (R Z6550 u44 44) u94 94),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2939 121),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R (R Z1123 u70 70) u94 94),(R (R Z5589 u32 32) u96 96),(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,⟨Z2225,(R Z7015 u64 64),Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1367,Z5835,Z1367,Z1367⟩,⟨Z2623,(R Z7677 u64 64),Z2623,Z2623⟩,Z3574⟩,⟨⟨Z532,(R (R Z5212 u91 91) u106 106),Z532,Z532⟩,⟨Z1787,(R (R Z6344 u80 80) u116 116),Z1787,Z1787⟩,(R u53 Z2817 53),Z3806⟩,⟨⟨Z917,(R (R (R Z5435 u32 32) u91 91) u96 96),Z917,Z917⟩,⟨Z2012,(R Z6626 u64 64),Z2012,Z2012⟩,(R u57 Z2955 57),(R Z4276 u106 106)⟩,⟨⟨Z1158,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1158,Z1158⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z7123 u44 44) u74 74),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3243,(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5632 u32 32) u96 96) u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2409,(R (R Z7443 u64 64) u80 80),Z2409,Z2409⟩,Z3352⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z5003 u15 15),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1495 u94 94),(R Z6008 u70 70),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2692 u56 56),(R (R (R Z7762 u44 44) u64 64) u94 94),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3642⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z5246 u32 32) u96 96),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u4 Z1834 4),Z6426,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2900 120),Z3877⟩,⟨⟨(R u4 Z989 4),(R Z5496 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u120 Z2072 120),(R Z6704 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3026 121),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1279 121),(R Z5687 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2448 u112 112),(R Z7517 u44 44),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3413⟩,⟨⟨(R u4 Z339 4),(R Z5046 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6130 u74 74) u94 94),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2741 117),(R Z7816 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩,⟨⟨Z750,(R (R Z5346 u32 32) u96 96),Z750,Z750⟩,⟨(R u117 Z1907 117),(R Z6514 u44 44),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2927 57),(R (R (R Z4072 u15 15) u32 32) u96 96)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5518 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2207,(R (R Z6873 u64 64) u70 70),Z2207,Z2207⟩,(R Z3099 u116 116),Z4392⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4688,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5769 u106 106) u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,(R Z6302 u80 80),Z1729,Z1729⟩,(R u53 Z2762 53),Z3776⟩,⟨⟨Z885,(R Z5402 u112 112),Z885,Z885⟩,⟨Z1977,(R (R Z6562 u94 94) u116 116),Z1977,Z1977⟩,(R u121 Z2943 121),Z4200⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R (R Z5593 u32 32) u96 96),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2237,(R (R Z7030 u44 44) u64 64),Z2237,Z2237⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4964 u15 15) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1404,Z5872,Z1404,Z1404⟩,⟨Z2639,(R (R Z7692 u44 44) u94 94),Z2639,Z2639⟩,Z3585⟩,⟨⟨(R Z544 u91 91),(R Z5219 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1791,Z6354,Z1791,Z1791⟩,(R u53 Z2821 53),Z3833⟩,⟨⟨Z942,(R (R (R Z5440 u32 32) u91 91) u96 96),Z942,Z942⟩,⟨Z2025,Z6644,Z2025,Z2025⟩,(R u121 Z2976 121),Z4292⟩,⟨⟨Z1164,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨(R (R Z2318 u13 13) u46 46),(R (R Z7144 u64 64) u74 74),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,Z3258,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4560 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 Z1218 120),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2418,(R (R Z7460 u64 64) u80 80),Z2418,Z2418⟩,Z3359⟩,⟨⟨(R Z254 u14 14),(R (R Z5019 u15 15) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1518,(R (R Z6026 u64 64) u70 70),Z1518,Z1518⟩,⟨(R u53 Z2725 53),(R Z7781 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3671⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u68 Z1853 68),(R Z6448 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R Z2907 u116 116) 120),Z3881⟩,⟨⟨(R u68 Z1004 68),(R Z5502 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2089 57),(R (R Z6730 u64 64) u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3037 121),(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4628,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1289,(R Z5718 u112 112),Z1289,Z1289⟩,⟨Z2463,(R (R Z7530 u64 64) u94 94),Z2463,Z2463⟩,Z3422⟩,⟨⟨(R u4 Z346 4),(R (R Z5060 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z6150 u44 44) u74 74),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2745 117),(R (R Z7826 u44 44) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3737⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5353 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1919,(R Z6537 u94 94),Z1919,Z1919⟩,(R u121 Z2931 121),(R Z4088 u15 15)⟩,⟨⟨Z1070,(R Z5549 u106 106),Z1070,Z1070⟩,⟨Z2216,(R Z6916 u64 64),Z2216,Z2216⟩,(R Z3103 u116 116),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4724,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1342,(R Z5788 u106 106),Z1342,Z1342⟩,⟨Z2582,(R Z7622 u64 64),Z2582,Z2582⟩,Z3538⟩,⟨⟨(R Z461 u14 14),(R (R Z5125 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1760 u106 106),(R Z6318 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u120 (R u117 Z2782 117) 120),Z3784⟩,⟨⟨Z901,Z5417,Z901,Z901⟩,⟨Z1986,(R (R Z6568 u64 64) u94 94),Z1986,Z1986⟩,(R u57 Z2947 57),Z4224⟩,⟨⟨Z1135,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2241,(R (R Z7052 u64 64) u74 74),Z2241,Z2241⟩,(R Z3183 u46 46),(R (R Z4449 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1436,(R (R Z5958 u70 70) u74 74),Z1436,Z1436⟩,⟨(R Z2661 u116 116),(R Z7704 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3593⟩,⟨⟨(R u4 Z551 4),Z5226,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1803,Z6370,Z1803,Z1803⟩,(R u120 (R u117 Z2835 117) 120),Z3854⟩,⟨⟨(R Z967 u91 91),(R Z5461 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2029,(R Z6656 u44 44),Z2029,Z2029⟩,(R Z2998 u106 106),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z1172,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1172,Z1172⟩,⟨(R u110 Z2323 110),(R (R Z7201 u64 64) u80 80),(R u110 Z2323 110),(R u110 Z2323 110)⟩,(R u120 Z3292 120),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4572 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,(R (R Z5642 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2440,(R (R Z7487 u64 64) u80 80),Z2440,Z2440⟩,Z3378⟩,⟨⟨Z316,(R Z5023 u15 15),Z316,Z316⟩,⟨Z1564,Z6092,Z1564,Z1564⟩,⟨(R u53 Z2729 53),(R (R Z7790 u44 44) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩,⟨⟨(R u77 Z651 77),(R Z5321 u91 91),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1871,(R Z6486 u116 116),Z1871,Z1871⟩,(R u120 (R Z2911 u116 116) 120),Z3885⟩,⟨⟨Z1023,(R (R Z5509 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z6795 u70 70),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3074 u64 64),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4648,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1299,Z5729,Z1299,Z1299⟩,⟨Z2507,(R Z7577 u64 64),Z2507,Z2507⟩,Z3430⟩,⟨⟨(R u68 Z366 68),(R Z5090 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1698 65),(R Z6176 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2750 117),(R Z7834 u44 44),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3750⟩,⟨⟨(R u65 Z840 65),(R (R Z5375 u106 106) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1936,(R Z6545 u94 94),Z1936,Z1936⟩,(R u121 Z2935 121),(R Z4112 u15 15)⟩,⟨⟨Z1090,(R Z5571 u112 112),Z1090,Z1090⟩,⟨Z2221,(R Z6970 u64 64),Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1347,Z5795,Z1347,Z1347⟩,⟨(R Z2609 u116 116),(R (R Z7651 u64 64) u94 94),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3550⟩,⟨⟨(R Z514 u15 15),(R Z5155 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1764 u106 106),(R (R Z6330 u44 44) u80 80),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2786 117),Z3794⟩,⟨⟨Z913,(R (R (R Z5431 u32 32) u91 91) u96 96),Z913,Z913⟩,⟨Z2004,Z6602,Z2004,Z2004⟩,(R u57 Z2951 57),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z1151,(R (R Z5605 u32 32) u96 96),Z1151,Z1151⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7090 u44 44) u74 74),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R Z3233 u64 64),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5974 u70 70),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2668,(R (R Z7726 u44 44) u64 64),Z2668,Z2668⟩,Z3601⟩,⟨⟨(R u4 Z563 4),(R (R Z5236 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1814,(R Z6400 u64 64),Z1814,Z1814⟩,(R u117 Z2845 117),Z3861⟩,⟨⟨(R u4 Z973 4),(R Z5473 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2052,(R Z6669 u64 64),Z2052,Z2052⟩,(R u57 Z3002 57),(R Z4324 u91 91)⟩,⟨⟨Z1179,(R (R Z5623 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u110 (R u78 Z2394 78) 110),(R (R Z7256 u64 64) u94 94),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3317,(R Z4516 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4532,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1185,(R (R Z5629 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2404,(R Z7291 u64 64),Z2404,Z2404⟩,Z3337⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1472 u13 13),(R Z5998 u70 70),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2681,(R (R Z7754 u44 44) u94 94),Z2681,Z2681⟩,Z3633⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z5242 u32 32) u96 96),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u4 Z1825 4),Z6416,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2894 120),Z3874⟩,⟨⟨(R u4 Z984 4),(R Z5485 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2060,(R (R Z6682 u44 44) u116 116),Z2060,Z2060⟩,(R u57 Z3013 57),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4600,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1268 121),(R (R Z5651 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2445,(R Z7502 u94 94),Z2445,Z2445⟩,Z3386⟩,⟨⟨Z330,(R Z5034 u15 15),Z330,Z330⟩,⟨Z1594,(R Z6118 u74 74),Z1594,Z1594⟩,⟨(R u117 Z2738 117),(R Z7802 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3712⟩,⟨⟨(R u77 Z746 77),(R (R Z5343 u32 32) u96 96),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u117 Z1900 117),Z6502,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2921 57),(R (R (R Z4069 u15 15) u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z6847 u64 64) u70 70) u94 94),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3090,Z4380⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4674,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1313,(R Z5753 u106 106),Z1313,Z1313⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7596 u64 64) u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3473⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1720,(R Z6214 u44 44),Z1720,Z1720⟩,⟨(R u53 Z2759 53),(R (R Z7847 u44 44) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3762⟩,⟨⟨Z859,Z5389,Z859,Z859⟩,⟨(R u110 Z1952 110),(R Z6557 u94 94),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u121 Z2940 121),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5590 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2226,(R Z7021 u64 64),Z2226,Z2226⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4955 u15 15) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1394,Z5837,Z1394,Z1394⟩,⟨Z2633,(R (R Z7681 u44 44) u64 64),Z2633,Z2633⟩,Z3575⟩,⟨⟨(R Z540 u91 91),(R Z5214 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1788,(R (R Z6346 u64 64) u80 80),Z1788,Z1788⟩,(R u53 Z2818 53),Z3808⟩,⟨⟨Z922,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z922,Z922⟩,⟨Z2016,(R Z6628 u64 64),Z2016,Z2016⟩,(R u57 Z2956 57),Z4284⟩,⟨⟨Z1160,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1160,Z1160⟩,⟨Z2295,(R (R Z7127 u64 64) u74 74),Z2295,Z2295⟩,Z3244,(R (R Z4466 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4549,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2412,(R (R (R Z7448 u44 44) u80 80) u94 94),Z2412,Z2412⟩,Z3353⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z5005 u15 15) u112 112),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1505,(R (R Z6010 u44 44) u70 70),Z1505,Z1505⟩,⟨(R u53 Z2721 53),(R (R Z7767 u64 64) u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3645⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z5263,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u4 Z1837 4),(R Z6430 u44 44),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2901 120),Z3878⟩,⟨⟨(R u4 Z990 4),(R Z5498 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2078 u112 112),(R Z6708 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3027 121),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1280 121),Z5699,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2449 u112 112),Z7519,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3415⟩,⟨⟨(R u4 Z340 4),(R Z5049 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6138 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2742 117),(R Z7821 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3722⟩,⟨⟨Z751,(R (R Z5349 u32 32) u96 96),Z751,Z751⟩,⟨(R u117 Z1909 117),(R Z6515 u44 44),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2928 57),(R Z4076 u15 15)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2210 u44 44),(R (R (R Z6877 u44 44) u64 64) u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3100 u116 116),Z4398⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4692,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1338 u74 74),(R (R Z5772 u106 106) u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2560,Z7615,Z2560,Z2560⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R Z5121 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,(R Z6308 u80 80),Z1735,Z1735⟩,(R u53 Z2763 53),Z3778⟩,⟨⟨Z888,Z5407,Z888,Z888⟩,⟨Z1981,(R (R Z6564 u94 94) u116 116),Z1981,Z1981⟩,(R u121 Z2944 121),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R Z5595 u32 32) u96 96),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2238,(R Z7034 u116 116),Z2238,Z2238⟩,(R Z3180 u64 64),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1415 u32 32),(R Z5914 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2658,(R Z7694 u94 94),Z2658,Z2658⟩,Z3586⟩,⟨⟨(R Z545 u91 91),(R Z5220 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1796,Z6358,Z1796,Z1796⟩,(R u53 Z2822 53),Z3835⟩,⟨⟨Z956,(R (R (R Z5441 u32 32) u91 91) u96 96),Z956,Z956⟩,⟨Z2026,(R Z6650 u64 64),Z2026,Z2026⟩,(R u121 Z2977 121),Z4312⟩,⟨⟨Z1165,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1165,Z1165⟩,⟨(R (R Z2319 u13 13) u46 46),(R (R Z7162 u64 64) u74 74),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3259,(R Z4488 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4562 u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1221 120),(R (R Z5638 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2427 u15 15),(R (R Z7473 u64 64) u80 80),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3373⟩,⟨⟨(R Z302 u15 15),(R (R Z5020 u15 15) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6061 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u53 Z2726 53),(R Z7782 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3675⟩,⟨⟨(R u77 Z638 77),(R Z5315 u91 91),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u68 Z1857 68),(R Z6453 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R Z2908 u116 116) 120),Z3882⟩,⟨⟨(R u68 Z1008 68),(R Z5506 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2093 57),(R (R Z6734 u70 70) u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3039 121),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4632,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1291,Z5722,Z1291,Z1291⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7538 u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3424⟩,⟨⟨(R u4 Z347 4),Z5071,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1663 1),(R Z6160 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2747 117),(R Z7830 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3738⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5362,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1924,(R Z6538 u94 94),Z1924,Z1924⟩,(R u121 Z2932 121),(R Z4092 u15 15)⟩,⟨⟨Z1076,Z5551,Z1076,Z1076⟩,⟨Z2217,(R (R Z6945 u64 64) u80 80),Z2217,Z2217⟩,(R Z3104 u116 116),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4729,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1343,(R Z5789 u112 112),Z1343,Z1343⟩,⟨Z2585,(R (R Z7626 u44 44) u64 64),Z2585,Z2585⟩,Z3540⟩,⟨⟨(R Z462 u14 14),(R (R Z5126 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1761,(R Z6324 u80 80),Z1761,Z1761⟩,(R u120 (R u117 Z2783 117) 120),Z3786⟩,⟨⟨Z903,(R (R (R Z5418 u32 32) u91 91) u96 96),Z903,Z903⟩,⟨Z1990,Z6570,Z1990,Z1990⟩,(R u57 Z2948 57),Z4248⟩,⟨⟨Z1137,(R (R Z5599 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2276,(R (R (R Z7081 u64 64) u74 74) u80 80),Z2276,Z2276⟩,(R Z3206 u94 94),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5962 u70 70),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2662 u116 116),Z7715,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3594⟩,⟨⟨(R u4 Z554 4),Z5227,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1805,(R Z6382 u44 44),Z1805,Z1805⟩,(R u120 (R u117 Z2836 117) 120),Z3858⟩,⟨⟨(R Z968 u91 91),(R Z5462 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2030,Z6664,Z2030,Z2030⟩,Z2999,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩,⟨⟨Z1176,(R (R Z5619 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u110 (R u77 Z2325 77) 110),(R Z7226 u64 64),(R u110 (R u77 Z2325 77) 110),(R u110 (R u77 Z2325 77) 110)⟩,(R u120 Z3295 120),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4584 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1239 57),(R (R Z5644 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2441,Z7490,Z2441,Z2441⟩,Z3380⟩,⟨⟨Z322,(R Z5028 u15 15),Z322,Z322⟩,⟨Z1566,(R Z6098 u64 64),Z1566,Z1566⟩,⟨(R u53 Z2731 53),(R Z7795 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3692⟩,⟨⟨(R u77 Z742 77),(R (R Z5327 u32 32) u96 96),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u53 Z1874 53),(R Z6490 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2914 57),Z3886⟩,⟨⟨(R u53 Z1027 53),(R (R Z5510 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2125 121),(R (R Z6805 u64 64) u70 70),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3075 u44 44) u64 64),(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4652 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1300,Z5730,Z1300,Z1300⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7578 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨(R u68 Z367 68),(R Z5094 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1700 65),(R Z6193 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2751 117),(R (R Z7836 u44 44) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5379 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z6546 u94 94),Z1937,Z1937⟩,(R u121 Z2936 121),(R Z4116 u15 15)⟩,⟨⟨Z1093,Z5586,Z1093,Z1093⟩,⟨Z2222,(R Z6981 u64 64),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1349,(R Z5801 u112 112),Z1349,Z1349⟩,⟨(R Z2610 u116 116),(R Z7659 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3566⟩,⟨⟨(R Z515 u15 15),(R (R Z5195 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1765,(R (R Z6332 u44 44) u80 80),Z1765,Z1765⟩,(R u117 Z2788 117),Z3799⟩,⟨⟨Z914,(R (R (R Z5432 u32 32) u91 91) u96 96),Z914,Z914⟩,⟨Z2005,Z6606,Z2005,Z2005⟩,(R u57 Z2952 57),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z1155,(R (R Z5606 u32 32) u96 96),Z1155,Z1155⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z7094 u64 64) u74 74),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R Z3234 u64 64),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1446 u96 96),(R Z5978 u70 70),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2669,(R (R Z7736 u44 44) u94 94),Z2669,Z2669⟩,Z3603⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1815,Z6406,Z1815,Z1815⟩,(R u117 Z2846 117),Z3863⟩,⟨⟨(R u4 Z976 4),(R Z5478 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2053 u56 56),(R Z6672 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3003 57),(R Z4326 u91 91)⟩,⟨⟨Z1180,(R (R Z5624 u32 32) u96 96),Z1180,Z1180⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z7264 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3319,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4536,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1203 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2406,(R (R Z7292 u64 64) u116 116),Z2406,Z2406⟩,Z3341⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1473 u13 13),(R Z6002 u70 70),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2689 u56 56),(R (R Z7758 u64 64) u94 94),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3635⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z5244 u32 32) u96 96),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u4 Z1828 4),Z6418,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2895 120),Z3875⟩,⟨⟨(R u4 Z986 4),(R Z5486 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u120 Z2062 120),(R (R Z6685 u44 44) u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3014 57),(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4604,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1270 121),(R (R Z5652 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2446,(R Z7511 u64 64),Z2446,Z2446⟩,Z3390⟩,⟨⟨Z332,(R Z5035 u15 15),Z332,Z332⟩,⟨Z1595,(R Z6126 u74 74),Z1595,Z1595⟩,⟨(R u117 Z2739 117),(R Z7806 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3713⟩,⟨⟨(R u77 Z747 77),(R (R Z5344 u32 32) u96 96),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u117 Z1903 117),Z6512,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57),(R (R (R Z4070 u15 15) u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6855 u64 64) u70 70),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3094,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4676,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5759 u106 106),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7597,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u1 Z396 1),(R (R Z5118 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1723,Z6224,Z1723,Z1723⟩,⟨(R u53 Z2760 53),(R (R (R Z7848 u44 44) u64 64) u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3763⟩,⟨⟨Z864,(R Z5390 u112 112),Z864,Z864⟩,⟨(R u110 Z1961 110),(R Z6560 u94 94),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z2941 121),(R Z4152 u106 106)⟩,⟨⟨(R Z1125 u70 70),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z2232,(R Z7026 u64 64),Z2232,Z2232⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4961 u15 15) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1398,Z5862,Z1398,Z1398⟩,⟨Z2634,(R Z7686 u64 64),Z2634,Z2634⟩,Z3577⟩,⟨⟨Z541,(R (R Z5215 u91 91) u112 112),Z541,Z541⟩,⟨Z1789,(R (R Z6348 u64 64) u80 80),Z1789,Z1789⟩,(R u53 Z2819 53),Z3823⟩,⟨⟨Z935,(R (R (R Z5437 u32 32) u91 91) u96 96),Z935,Z935⟩,⟨Z2022,Z6632,Z2022,Z2022⟩,(R u121 Z2973 121),Z4290⟩,⟨⟨Z1161,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1161,Z1161⟩,⟨Z2306,(R (R (R Z7132 u44 44) u74 74) u94 94),Z2306,Z2306⟩,Z3247,(R (R Z4468 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4552,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2413,(R (R (R Z7452 u64 64) u80 80) u94 94),Z2413,Z2413⟩,Z3355⟩,⟨⟨(R Z249 u14 14),(R Z5006 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1507,(R Z6018 u70 70),Z1507,Z1507⟩,⟨(R u53 Z2722 53),(R (R (R Z7768 u64 64) u94 94) u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3647⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z5266,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u68 Z1848 68),Z6440,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2905 120),Z3879⟩,⟨⟨(R u68 Z999 68),(R Z5500 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,(R (R Z6710 u64 64) u116 116),Z2083,Z2083⟩,(R u121 Z3028 121),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4624 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1282 u91 91),(R Z5715 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2450 u112 112),(R Z7521 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3417⟩,⟨⟨(R u4 Z341 4),(R Z5050 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6146 u74 74),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2743 117),(R Z7822 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3733⟩,⟨⟨(R Z756 u80 80),(R (R Z5350 u32 32) u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u117 Z1911 117),Z6524,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2929 57),(R Z4080 u15 15)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5520 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2212 u44 44),(R (R Z6882 u64 64) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3101,Z4420⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4700,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5781 u106 106),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2576,(R Z7617 u64 64),Z2576,Z2576⟩,Z3501⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5122 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1744,(R (R Z6309 u80 80) u94 94),Z1744,Z1744⟩,(R u120 (R u117 Z2780 117) 120),Z3780⟩,⟨⟨Z895,Z5411,Z895,Z895⟩,⟨Z1982,(R (R Z6565 u64 64) u94 94),Z1982,Z1982⟩,(R u121 Z2945 121),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z1129,(R (R Z5596 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2239,(R Z7035 u64 64),Z2239,Z2239⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4968 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1420 u32 32),Z5923,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2659,(R (R Z7695 u94 94) u116 116),Z2659,Z2659⟩,Z3589⟩,⟨⟨Z546,(R (R Z5222 u32 32) u96 96),Z546,Z546⟩,⟨Z1799,(R Z6361 u94 94),Z1799,Z1799⟩,(R u120 (R u117 Z2833 117) 120),Z3837⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2027,(R Z6652 u64 64),Z2027,Z2027⟩,(R u121 Z2979 121),(R Z4314 u91 91)⟩,⟨⟨Z1166,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1166,Z1166⟩,⟨(R (R Z2320 u13 13) u46 46),(R (R (R Z7166 u44 44) u64 64) u74 74),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3261,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4566 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1224 120),(R (R Z5640 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2438,(R (R Z7478 u64 64) u80 80),Z2438,Z2438⟩,Z3375⟩,⟨⟨(R Z303 u15 15),(R Z5021 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6070,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u53 Z2727 53),(R Z7786 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3684⟩,⟨⟨(R u77 Z640 77),(R Z5318 u91 91),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u68 Z1859 68),(R Z6454 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2909 120),Z3883⟩,⟨⟨(R u68 Z1010 68),(R Z5507 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2095 57),(R (R (R Z6747 u64 64) u70 70) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3052,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4640,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1294,Z5724,Z1294,Z1294⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7545 u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3425⟩,⟨⟨(R u4 Z351 4),(R (R Z5075 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1689 65),(R (R Z6162 u74 74) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2748 117),(R Z7831 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3739⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5372,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1925,(R Z6541 u94 94),Z1925,Z1925⟩,(R u121 Z2933 121),(R Z4100 u15 15)⟩,⟨⟨Z1087,Z5557,Z1087,Z1087⟩,⟨Z2219,(R Z6958 u64 64),Z2219,Z2219⟩,Z3105,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4731,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1344,Z5793,Z1344,Z1344⟩,⟨(R Z2607 u116 116),(R Z7631 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3546⟩,⟨⟨(R Z466 u14 14),Z5130,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1762 u106 106),(R Z6326 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2784 117),Z3787⟩,⟨⟨Z908,(R Z5423 u91 91),Z908,Z908⟩,⟨Z1995,(R Z6584 u44 44),Z1995,Z1995⟩,(R u57 Z2949 57),(R Z4254 u91 91)⟩,⟨⟨Z1141,(R (R Z5600 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2278,(R Z7083 u74 74),Z2278,Z2278⟩,Z3211,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5970 u70 70) u80 80),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2663 u116 116),(R Z7717 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3595⟩,⟨⟨(R u4 Z557 4),(R Z5228 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1808,(R Z6394 u116 116),Z1808,Z1808⟩,(R u117 Z2843 117),Z3859⟩,⟨⟨(R Z969 u91 91),(R (R Z5470 u91 91) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2032,(R Z6666 u116 116),Z2032,Z2032⟩,(R u57 Z3000 57),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨Z1177,(R (R Z5620 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z7237 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,(R u120 Z3301 120),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4588 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1242 57),(R (R Z5645 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2442,Z7492,Z2442,Z2442⟩,Z3382⟩,⟨⟨Z327,(R (R Z5029 u15 15) u112 112),Z327,Z327⟩,⟨Z1568,(R Z6100 u64 64),Z1568,Z1568⟩,⟨(R u53 Z2735 53),(R (R Z7796 u64 64) u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3696⟩,⟨⟨(R u77 Z743 77),(R (R Z5340 u32 32) u96 96),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u53 Z1879 53),(R Z6492 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2916 57),(R (R Z3922 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2131 u106 106),(R Z6809 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3076 u44 44),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4656 u112 112),Z88,Z88⟩,⟨Z1302,Z5731,Z1302,Z1302⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7579,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R u68 Z379 68),(R (R Z5102 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1703 65),Z6202,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2752 117),(R Z7840 u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3758⟩,⟨⟨(R u65 Z845 65),(R Z5381 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1940,(R Z6548 u94 94),Z1940,Z1940⟩,(R u121 Z2937 121),(R Z4118 u15 15)⟩,⟨⟨Z1098,(R (R Z5587 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2223,(R Z6991 u64 64),Z2223,Z2223⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4934 u15 15),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1358,Z5814,Z1358,Z1358⟩,⟨Z2611,(R Z7666 u64 64),Z2611,Z2611⟩,Z3568⟩,⟨⟨Z523,(R (R (R Z5209 u32 32) u91 91) u96 96),Z523,Z523⟩,⟨Z1770,(R Z6340 u80 80),Z1770,Z1770⟩,(R u117 Z2789 117),Z3801⟩,⟨⟨Z915,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z915,Z915⟩,⟨Z2007,(R Z6610 u44 44),Z2007,Z2007⟩,(R u57 Z2953 57),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z1156,(R (R Z5607 u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z2292 u106 106),(R Z7098 u74 74),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3235 u64 64),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4985 u15 15) u32 32) u96 96),Z175,Z175⟩,⟨Z1447,(R Z5982 u70 70),Z1447,Z1447⟩,⟨Z2670,(R (R Z7740 u64 64) u94 94),Z2670,Z2670⟩,Z3613⟩,⟨⟨(R u68 Z581 68),(R (R Z5238 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1816,(R Z6409 u94 94),Z1816,Z1816⟩,(R u117 Z2847 117),Z3866⟩,⟨⟨(R u4 Z978 4),(R Z5479 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u56 56),(R Z6677 u44 44),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3010 57),(R Z4328 u91 91)⟩,⟨⟨Z1181,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1181,Z1181⟩,⟨Z2401,(R Z7277 u64 64),Z2401,Z2401⟩,Z3321,Z4521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22771 ok22771)
