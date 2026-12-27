import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s16813 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918821192918990878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 114358739402766) (lf 34637770743823) (lf 34637770743823)) (lf 53332689936415) (lf 3416479)) (node (node (lf 81000834017446539126980612) (lf 95665028628526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 68723570860085) (lf 7674728330355460833316) (lf 68723570860085) (lf 68723570860085)) (lf 7584194637) (lf 94566926385196)) (node (node (lf 12416393365) (lf 963882476886474828) (lf 12416393365) (lf 12416393365)) (node (lf 118211393151171) (lf 17181409340) (lf 118211393151171) (lf 118211393151171)) (lf 14093884496544902529118) (lf 86865042718748)) (node (node (lf 1368103) (lf 126452159610982) (lf 1368103) (lf 1368103)) (lf 8191291231262545068174) (lf 3359035) (lf 963872580610506780))) (node (node (node (lf 172037) (lf 9371981904228622581790) (lf 172037) (lf 172037)) (node (lf 7583703087) (lf 96766955749396) (lf 7583703087) (lf 7583703087)) (lf 139652943691934) (lf 86870478536732)) (node (node (lf 7600842271574581174406) (lf 7516930100) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1564735) (lf 1153035864956862502) (lf 1564735) (lf 1564735)) (lf 8523735119) (lf 8926167092)) (node (node (lf 1946378261) (lf 1144027563506221134) (lf 1946378261) (lf 1946378261)) (node (lf 14027399365) (lf 8560226106682844512324) (lf 14027399365) (lf 14027399365)) (lf 3514795) (lf 837764092583575580)) (node (node (lf 11879653543) (lf 82472767504396) (lf 11879653543) (lf 11879653543)) (lf 114912656949392) (lf 3440975) (lf 113256140750876))) (node (node (node (lf 1253511) (lf 95663954493486) (lf 1253511) (lf 1253511)) (node (lf 11363464596172608782372) (lf 84672461881366) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 108203214782563297027211302) (lf 117656670355484)) (node (node (lf 1543675923) (lf 8322187318) (lf 1543675923) (lf 1543675923)) (node (lf 34638307647519) (lf 7969849220534656024624) (lf 34638307647519) (lf 34638307647519)) (lf 974947) (lf 102263507779642)) (node (node (lf 6375596047) (lf 126451354222676) (lf 6375596047) (lf 6375596047)) (node (lf 44535388872717) (lf 17181687902) (lf 44535388872717) (lf 44535388872717)) (lf 3195157) (lf 95663954444316)) (node (node (lf 11745468587) (lf 17181016076) (lf 11745468587) (lf 11745468587)) (lf 103367511432038389123694614) (lf 3490145) (lf 117655261069340))) (node (node (node (lf 1812045835) (lf 95664223191086) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550600218) (lf 7010555466210603302938) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 909411) (lf 86870344515614)) (node (node (lf 118207768879251) (lf 102262903570490) (lf 118207768879251) (lf 118207768879251)) (node (lf 466993) (lf 127555160834096) (lf 466993) (lf 466993)) (lf 1908921) (lf 8926396506)) (node (node (lf 253981) (lf 8322318426) (lf 253981) (lf 253981)) (lf 52232104534031) (lf 3375405) (lf 8321925148)) (node (node (lf 103915728511117) (lf 1153006176531857422) (lf 103915728511117) (lf 103915728511117)) (lf 14564384921) (lf 3408241) (lf 126451354222620)))) (node (node (node (node (lf 1597573) (lf 9371873817837565493278) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 17181032462) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 69825364451407) (lf 3539325)) (node (node (lf 918813498284261508) (lf 1144009971320356910) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094074909) (lf 17181212708) (lf 4094074909) (lf 4094074909)) (lf 7315693613) (lf 918829990421299246)) (node (node (lf 32437673631771) (lf 112158508351564) (lf 32437673631771) (lf 32437673631771)) (node (lf 8486466157489772093574) (lf 8191291221909447508030) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 115457101795695841518534718) (lf 86867055984668)) (node (node (lf 127004935774371) (lf 936838890701586468) (lf 127004935774371) (lf 127004935774371)) (lf 1712209) (lf 3506491) (lf 1035930175722176540))) (node (node (node (lf 1351813) (lf 783720900679024684) (lf 1351813) (lf 1351813)) (node (lf 97318524526761) (lf 1153024868632461332) (lf 97318524526761) (lf 97318524526761)) (lf 6510288977) (lf 3489890311)) (node (node (lf 139279) (lf 8322318388) (lf 139279) (lf 139279)) (node (lf 8523341883) (lf 1153049059096592422) (lf 8523341883) (lf 8523341883)) (lf 16040911055) (lf 6442876935)) (node (node (lf 4093878293) (lf 1035941171509903438) (lf 4093878293) (lf 4093878293)) (node (lf 15638077641) (lf 1153035867104346182) (lf 15638077641) (lf 15638077641)) (lf 3211529) (lf 94564442800156)) (node (node (lf 12416524453) (lf 6936768482219049484300) (lf 12416524453) (lf 12416524453)) (lf 6107586627) (lf 3424599) (lf 113258019799068))) (node (node (node (lf 1253509) (lf 95665833558062) (lf 1253509) (lf 1253509)) (node (lf 31339772698647) (lf 1153012774138593302) (lf 31339772698647) (lf 31339772698647)) (lf 1908841) (lf 8926265372)) (node (node (lf 10403094675) (lf 7516930102) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866543) (lf 7674728336952530599984) (lf 140200551866543) (lf 140200551866543)) (lf 811059) (lf 112159112429644)) (node (node (lf 122606218076311) (lf 117654187360342) (lf 122606218076311) (lf 122606218076311)) (lf 130306155323533) (lf 3227927) (lf 1144009971319816220)) (node (node (lf 12550791339) (lf 81373390077966) (lf 12550791339) (lf 12550791339)) (lf 122060287959238) (lf 3506533) (lf 6711623708))) (node (node (node (lf 5033385995) (lf 963865983809404974) (lf 5033385995) (lf 5033385995)) (node (lf 103916399583387) (lf 1153025968546758682) (lf 103916399583387) (lf 103916399583387)) (lf 811051) (lf 86870344810526)) (node (node (lf 7895918115861830975622) (lf 102261024571450) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 1153024871048380472) (lf 13624713411) (lf 13624713411)) (lf 17248755897) (lf 8926396512)) (node (node (lf 794649) (lf 139646433362010) (lf 794649) (lf 794649)) (lf 100949364644900102929465358) (lf 3359023) (lf 113254932594716)) (node (node (lf 8707709976289488486564) (lf 1153012773601722382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12765696389844703002650) (lf 3539313) (lf 139646433460252)))) (node (node (node (node (lf 1335435) (lf 86867861782558) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 8191029990041315360788) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 69825364418591) (lf 3441023)) (node (node (lf 81604190059559036492267526) (lf 102261024309300) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8389107741) (lf 7674674288259443916838) (lf 8389107741) (lf 8389107741)) (lf 1957999) (lf 95666437881902)) (node (node (lf 85231410240267290920763402) (lf 113256140800078) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047028807) (lf 122058542137406) (lf 7047028807) (lf 7047028807)) (lf 140754603065566) (lf 86868129726492)) (node (node (lf 1035920284480454790) (lf 5460875833932270125068) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 62127843434513) (lf 3473729) (lf 927853678659469340))) (node (node (node (lf 319495) (lf 94566321930284) (lf 319495) (lf 319495)) (node (lf 97318457376912) (lf 107762072190996) (lf 97318457376912) (lf 97318457376912)) (lf 57731139018789) (lf 102263641554972)) (node (node (lf 401425) (lf 102262098051126) (lf 401425) (lf 401425)) (node (lf 4228243487) (lf 101166881374256) (lf 4228243487) (lf 4228243487)) (lf 16040714415) (lf 102263507337270)) (node (node (lf 2080595991) (lf 6443188308) (lf 2080595991) (lf 2080595991)) (node (lf 6107553867) (lf 118761215164496) (lf 6107553867) (lf 6107553867)) (lf 3178765) (lf 94566321848348)) (node (node (lf 8560118009301034123428) (lf 8191201122429109239820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933972254741) (lf 3391835) (lf 6443139100))) (node (node (node (lf 1384593) (lf 918829989817319470) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407855638) (lf 8191147084731138834454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13282160193960348811304) (lf 8926396444)) (node (node (lf 83418980732527781374738436) (lf 8322285622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139650796044446) (lf 108863462883376) (lf 139650796044446) (lf 139650796044446)) (lf 8523800663) (lf 113258624057422)) (node (node (lf 105014031999119) (lf 117656066457686) (lf 105014031999119) (lf 105014031999119)) (lf 1062963875027697804) (lf 3490077) (lf 113254932578332)) (node (node (lf 90673421238059478307651596) (lf 7010438366023221690382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 122060220711062) (lf 3457383) (lf 139646433181724))) (node (node (node (lf 13624254603) (lf 95663954804782) (lf 13624254603) (lf 13624254603)) (node (lf 103366643761306) (lf 7674593222366639472676) (lf 103366643761306) (lf 103366643761306)) (lf 1941707) (lf 86870345089054)) (node (node (lf 1677910037) (lf 102262098362426) (lf 1677910037) (lf 1677910037)) (node (lf 109964384813188) (lf 107764488110136) (lf 109964384813188) (lf 109964384813188)) (lf 1007707) (lf 8926396516)) (node (node (lf 11208532131) (lf 126451354222688) (lf 11208532131) (lf 11208532131)) (lf 114912858267791) (lf 3522863) (lf 6442893340)) (node (node (lf 8707709976289488437388) (lf 1153018271159943182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1826911) (lf 3506547) (lf 783713204097630238)))) (node (node (node (node (lf 1597603) (lf 86868935573534) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 91269397528596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 140202699579551) (lf 86870344318983)) (node (node (lf 113811198828687) (lf 113257214492724) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685099180) (lf 1153025969352065062) (lf 12685099180) (lf 12685099180)) (lf 7584210991) (lf 95666438111278)) (node (node (lf 86871821664394) (lf 963883577471844430) (lf 86871821664394) (lf 86871821664394)) (node (lf 7047159881) (lf 7674737355146901635140) (lf 7047159881) (lf 7047159881)) (lf 140203706269886) (lf 1144001175226662940)) (node (node (lf 7046766631) (lf 6493920523659648335884) (lf 7046766631) (lf 7046766631)) (lf 114912791199944) (lf 3457357) (lf 112158508154908))) (node (node (node (lf 1368199) (lf 1144008871808598060) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 122055723565076) (lf 3959873587) (lf 3959873587)) (lf 1892455) (lf 113258623778844)) (node (node (lf 14026940559) (lf 113256140750902) (lf 14026940559) (lf 14026940559)) (node (lf 69823216705591) (lf 7969840213335401267248) (lf 69823216705591) (lf 69823216705591)) (lf 13577312605488510992432) (lf 8926298166)) (node (node (lf 2080563215) (lf 7516979284) (lf 2080563215) (lf 2080563215)) (node (lf 13893198019) (lf 1153043564356943952) (lf 13893198019) (lf 13893198019)) (lf 3211535) (lf 927837185984806940)) (node (node (lf 3154468899) (lf 114358605185036) (lf 3154468899) (lf 3154468899)) (lf 65427317923927) (lf 3539291) (lf 117653784674332))) (node (node (node (lf 1646761) (lf 8486430111093989425198) (lf 1646761) (lf 1646761)) (node (lf 12416516248) (lf 1153035863883120662) (lf 12416516248) (lf 12416516248)) (lf 909421) (lf 139646903238684)) (node (node (lf 10201768068) (lf 918836586081779770) (lf 10201768068) (lf 10201768068)) (node (lf 516145) (lf 1153035865627951152) (lf 516145) (lf 516145)) (lf 7986667575) (lf 8926396500)) (node (node (lf 999886538786652302) (lf 1144031961552912470) (lf 999886538786652302) (lf 999886538786652302)) (lf 44535523139599) (lf 3227941) (lf 6442876956)) (node (node (lf 95119232770189) (lf 6493947546356924235790) (lf 95119232770189) (lf 95119232770189)) (lf 53332287348761) (lf 3391851) (lf 8322285596))) (node (node (node (lf 13624369291) (lf 1035923578652721198) (lf 13624369291) (lf 13624369291)) (node (lf 4094124077) (lf 1153018272636338212) (lf 4094124077) (lf 4094124077)) (lf 1663147) (lf 94566925910060)) (node (node (lf 466969) (lf 102262903799866) (lf 466969) (lf 466969)) (node (lf 56630687948871) (lf 104466221613116) (lf 56630687948871) (lf 56630687948871)) (lf 208915598884924) (lf 8926494832)) (node (node (lf 55528894341157) (lf 139646433362016) (lf 55528894341157) (lf 55528894341157)) (lf 122609439694991) (lf 3359031) (lf 8321941532)) (node (node (lf 34637904994343) (lf 1153025967741452302) (lf 34637904994343) (lf 34637904994343)) (lf 53332690034719) (lf 3187075) (lf 86869740535838))))) (node (node (node (node (node (lf 1138821) (lf 927828390697353246) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 1153035863346249742) (lf 34637770711055) (lf 34637770711055)) (lf 69825498701855) (lf 3441021)) (node (node (lf 81000834017453136398098436) (lf 95665833934894) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 68723570860077) (lf 7674737337554715590692) (lf 68723570860077) (lf 68723570860077)) (lf 7584194605) (lf 94566926483500)) (node (node (lf 14563877013) (lf 112158508269644) (lf 14563877013) (lf 14563877013)) (node (lf 127008023109831) (lf 1153043563014766652) (lf 127008023109831) (lf 127008023109831)) (lf 14093884496544902529086) (lf 837756396002066460)) (node (node (lf 56628540203047) (lf 139646433460336) (lf 56628540203047) (lf 56628540203047)) (lf 8781650092566125297806) (lf 3391803) (lf 102260621656092))) (node (node (node (lf 303109) (lf 86869741010974) (lf 303109) (lf 303109)) (node (lf 7583703085) (lf 1153018271562596372) (lf 7583703085) (lf 7583703085)) (lf 53332690018385) (lf 95666571690012)) (node (node (lf 7600842271574514024582) (lf 7516979252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228341815) (lf 1153040263003439142) (lf 4228341815) (lf 4228341815)) (lf 8523735087) (lf 8926216244)) (node (node (lf 1946378253) (lf 113257214640206) (lf 1946378253) (lf 1946378253)) (node (lf 14564270277) (lf 1153035866970128452) (lf 14564270277) (lf 14564270277)) (lf 3547567) (lf 927836086473162780)) (node (node (lf 12416524455) (lf 6936669403027247153164) (lf 12416524455) (lf 12416524455)) (lf 5839167571) (lf 3457359) (lf 113256409186332))) (node (node (node (lf 1384583) (lf 95665833541678) (lf 1384583) (lf 1384583)) (node (lf 11363464596172608782356) (lf 8191048005539336503318) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 130857454854342) (lf 117653515763719)) (node (node (lf 1812111379) (lf 117654187327542) (lf 1812111379) (lf 1812111379)) (node (lf 69823216672815) (lf 104465416306736) (lf 69823216672815) (lf 69823216672815)) (lf 974931) (lf 102263507877946)) (node (node (lf 52231030431771) (lf 126452159529044) (lf 52231030431771) (lf 52231030431771)) (node (lf 12249124497688531386436) (lf 17181769832) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3277077) (lf 1035923578652311580)) (node (node (lf 11611234467) (lf 1153043559793541132) (lf 11611234467) (lf 11611234467)) (lf 122610110881991) (lf 3514795) (lf 117656066375708))) (node (node (node (lf 1812062219) (lf 1035923578652622894) (lf 1812062219) (lf 1812062219)) (node (lf 94905178115550791936065562) (lf 96767358402586) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 909387) (lf 837756401035460638)) (node (node (lf 118208171548823) (lf 963872580879171642) (lf 118208171548823) (lf 118208171548823)) (node (lf 1441185969646010416) (lf 17181311024) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1777849) (lf 8926494810)) (node (node (lf 253977) (lf 126451354222682) (lf 253977) (lf 253977)) (lf 52232104501263) (lf 3440941) (lf 139646432870428)) (node (node (lf 130304812916909) (lf 7674584203072756809742) (lf 130304812916909) (lf 130304812916909)) (lf 119311374549144) (lf 3441009) (lf 126452159528988)))) (node (node (node (node (lf 1138823) (lf 86867861733406) (lf 1138823) (lf 1138823)) (node (lf 105015240155303) (lf 1153043559927758862) (lf 105015240155303) (lf 105015240155303)) (lf 52232909873183) (lf 3359103)) (node (node (lf 918828891648401540) (lf 6442893364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389107765) (lf 6936768496512700645414) (lf 8389107765) (lf 8389107765)) (lf 8389501005) (lf 927837189676056622)) (node (node (lf 50029859676187) (lf 1035940072803582028) (lf 50029859676187) (lf 50029859676187)) (node (lf 8486466157489704943750) (lf 1153035866567475262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141304358887647) (lf 963857187447488540)) (node (node (lf 127005338427555) (lf 936839988602601510) (lf 127005338427555) (lf 127005338427555)) (lf 53331750412365) (lf 3522875) (lf 102262098051100))) (node (node (node (lf 1613957) (lf 783720901484331052) (lf 1613957) (lf 1613957)) (node (lf 97318524526737) (lf 7674701299961603538964) (lf 97318524526737) (lf 97318524526737)) (lf 1585320401457315920) (lf 9060122652)) (node (node (lf 3288473615) (lf 126452159529012) (lf 3288473615) (lf 3288473615)) (node (lf 4228309039) (lf 6936804530807277813808) (lf 4228309039) (lf 4228309039)) (lf 16040911023) (lf 8926298164)) (node (node (lf 4093878285) (lf 113258020077646) (lf 4093878285) (lf 4093878285)) (node (lf 1663051) (lf 1153040265150922822) (lf 1663051) (lf 1663051)) (lf 3227913) (lf 94564711235612)) (node (node (lf 12416589993) (lf 1153018271025725452) (lf 12416589993) (lf 12416589993)) (lf 6107586579) (lf 3277145) (lf 1144027563506122780))) (node (node (node (lf 1384581) (lf 837765194645454894) (lf 1384581) (lf 1384581)) (node (lf 34638307581975) (lf 6936768487716607623190) (lf 34638307581975) (lf 34638307581975)) (lf 62129454243941) (lf 9060483100)) (node (node (lf 10403111059) (lf 8322236470) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866527) (lf 107763951239216) (lf 140200551866527) (lf 140200551866527)) (lf 679987) (lf 112159112527948)) (node (node (lf 105014032031887) (lf 117655261102166) (lf 105014032031887) (lf 105014032031887)) (lf 1062963875027697860) (lf 3162395) (lf 3624304668)) (node (node (lf 12550758563) (lf 5682272792713718054926) (lf 12550758563) (lf 12550758563)) (lf 122060287959190) (lf 3359079) (lf 126450683035676))) (node (node (node (lf 9597722763) (lf 963865984212058158) (lf 9597722763) (lf 9597722763)) (node (lf 105015911211163) (lf 114359544709146) (lf 105015911211163) (lf 105015911211163)) (lf 614443) (lf 86870344859678)) (node (node (lf 963853893275631750) (lf 102262098313274) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1613893) (lf 104465953177656) (lf 1613893) (lf 1613893)) (lf 140753059381432) (lf 8322285573)) (node (node (lf 794641) (lf 7517012064) (lf 794641) (lf 794641)) (lf 100949364644899552838074382) (lf 3408175) (lf 5637586972)) (node (node (lf 8707655931444491223180) (lf 7010555459613533536270) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12765696389844702937114) (lf 3359091) (lf 6420241643651337650206)))) (node (node (node (node (lf 1597579) (lf 86868935524382) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 6936669407425293664276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69825364353055) (lf 3473791)) (node (node (lf 81605370651179753903570950) (lf 102262098051124) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 68723570810925) (lf 101166210285606) (lf 68723570810925) (lf 68723570810925)) (lf 7584211047) (lf 95666437914670)) (node (node (lf 85232590831888008332066826) (lf 113257214541902) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436416069) (lf 17181425726) (lf 5436416069) (lf 5436416069)) (lf 140754603065534) (lf 1035914782559158300)) (node (node (lf 1035923583082487942) (lf 7674485122781442850828) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 62128917192781) (lf 3522881) (lf 963882476215304220))) (node (node (node (lf 581639) (lf 837764097012875308) (lf 581639) (lf 581639)) (node (lf 97318323159184) (lf 7674737328758622568468) (lf 97318323159184) (lf 97318323159184)) (lf 13134568226422340206660) (lf 112155286536197)) (node (node (lf 663569) (lf 102262903357494) (lf 663569) (lf 663569)) (node (lf 8523341871) (lf 8191183127821809025072) (lf 8523341871) (lf 8523341871)) (lf 62129722695761) (lf 112159112134710)) (node (node (lf 2080595983) (lf 7516930132) (lf 2080595983) (lf 2080595983)) (node (lf 13893214411) (lf 1153040265822011472) (lf 13893214411) (lf 13893214411)) (lf 3195149) (lf 95661001654300)) (node (node (lf 1400875) (lf 1153024868095590412) (lf 1400875) (lf 1400875)) (lf 1531272257522516036) (lf 3440987) (lf 7516880924))) (node (node (node (lf 1646737) (lf 7896134300734210031662) (lf 1646737) (lf 1646737)) (node (lf 93696104703966975552176150) (lf 101165136543766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15638257865) (lf 9060614172)) (node (node (lf 83572884127876) (lf 139646433230902) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650795946142) (lf 1153030368069730352) (lf 139650795946142) (lf 139650795946142)) (lf 8523800631) (lf 113258624155726)) (node (node (lf 122606218043535) (lf 1144031961552781398) (lf 122606218043535) (lf 122606218043535)) (lf 1062962225558880396) (lf 3244321) (lf 5637570588)) (node (node (lf 97318390292645) (lf 82472901722126) (lf 97318390292645) (lf 97318390292645)) (lf 1777753) (lf 3539303) (lf 6711672860))) (node (node (node (lf 10403045515) (lf 95665028546606) (lf 10403045515) (lf 10403045515)) (node (lf 104466155389082) (lf 6936768495413189017636) (lf 104466155389082) (lf 104466155389082)) (lf 1941675) (lf 86870479306782)) (node (node (lf 204823) (lf 102262903668794) (lf 204823) (lf 204823)) (node (lf 112163408068740) (lf 1153035866164822072) (lf 112163408068740) (lf 112163408068740)) (lf 1007675) (lf 8926494820)) (node (node (lf 11476967587) (lf 126452159529056) (lf 11476967587) (lf 11476967587)) (lf 122609573945487) (lf 3424565) (lf 6711328796)) (node (node (lf 1433647) (lf 7674674275065304383502) (lf 1433647) (lf 1433647)) (lf 53332690034775) (lf 3539315) (lf 86867861471262)))) (node (node (node (node (lf 7158066364012550996100) (lf 86869740879902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1153012774004375572) (lf 1450033) (lf 1450033)) (lf 140202699514015) (lf 86863432089605)) (node (node (lf 6420178585566483398790) (lf 6443139124) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548474) (lf 7674728331454972461094) (lf 1548474) (lf 1548474)) (lf 8523735143) (lf 8925921332)) (node (node (lf 102265185853586) (lf 9371909873022863589454) (lf 102265185853586) (lf 102265185853586)) (node (lf 13490512069) (lf 8191246189211708604484) (lf 13490512069) (lf 13490512069)) (lf 2105598) (lf 783720896249823260)) (node (node (lf 3825541157) (lf 6936642381429482881036) (lf 3825541157) (lf 3825541157)) (lf 941365585509941392) (lf 3490125) (lf 1144026463994478620))) (node (node (node (lf 1630343) (lf 1035922480617537580) (lf 1630343) (lf 1630343)) (node (lf 33538930286613) (lf 17181081620) (lf 33538930286613) (lf 33538930286613)) (lf 57731273252903) (lf 113258757996572)) (node (node (lf 11879456909) (lf 113257214492726) (lf 11879456909) (lf 11879456909)) (node (lf 34638576082975) (lf 103365904662576) (lf 34638576082975) (lf 34638576082975)) (lf 13577312605488510795824) (lf 126452763508790)) (node (node (lf 4228112407) (lf 8322285652) (lf 4228112407) (lf 4228112407)) (node (lf 13893197963) (lf 1153049061915164752) (lf 13893197963) (lf 13893197963)) (lf 3244303) (lf 95663149137948)) (node (node (lf 3959808043) (lf 1153035863212032012) (lf 3959808043) (lf 3959808043)) (lf 48934106488855) (lf 3318163) (lf 117654187327516))) (node (node (node (lf 7379454317793767374980) (lf 927837188266770478) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1531963) (lf 122055857782806) (lf 1531963) (lf 1531963)) (lf 893027) (lf 139647037456412)) (node (node (lf 1237015) (lf 927843785336537146) (lf 1237015) (lf 1237015)) (node (lf 4094107697) (lf 118759067680816) (lf 4094107697) (lf 4094107697)) (lf 2105561) (lf 8926494804)) (node (node (lf 999903581552459926) (lf 7516979290) (lf 999903581552459926) (lf 999903581552459926)) (lf 52232238784583) (lf 3162407) (lf 6711312412)) (node (node (lf 103915460059277) (lf 7010456380421731205134) (lf 103915460059277) (lf 103915460059277)) (lf 12691760790363645214744) (lf 3457387) (lf 139646433230876))) (node (node (node (lf 1155085) (lf 95665028595758) (lf 1155085) (lf 1155085)) (node (lf 4094124061) (lf 7231952429390097743908) (lf 4094124061) (lf 4094124061)) (lf 130857723052202) (lf 927836090164428844)) (node (node (lf 729113) (lf 1144016568390123578) (lf 729113) (lf 729113)) (node (lf 98530627489893313900199942) (lf 1153025970828460092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1711436586065690684) (lf 774706000279355420)) (node (node (lf 88253503491431971867082756) (lf 139646433460320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 131405532684431) (lf 3408183) (lf 139646432886812)) (node (node (lf 26941189316623) (lf 7305793436785970806798) (lf 26941189316623) (lf 26941189316623)) (lf 53332690001999) (lf 3219847) (lf 837756399626174494))))) (node (node (node (node (node (lf 1204357) (lf 927828391100006430) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 1153040261392826382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232909938767) (lf 3473789)) (node (node (lf 112711552835723) (lf 1035923580129165358) (lf 112711552835723) (lf 112711552835723)) (node (lf 68723570860061) (lf 8191291207615796346916) (lf 68723570860061) (lf 68723570860061)) (lf 8389501029) (lf 95666437537838)) (node (node (lf 14564139161) (lf 112158508318796) (lf 14564139161) (lf 14564139161)) (node (lf 8486430125394151096454) (lf 1153030369009254462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 14093884496544902398014) (lf 918821190502694940)) (node (node (lf 88859811084653856798556166) (lf 936826794463068174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8781650092566125265038) (lf 3440955) (lf 102261024309276))) (node (node (node (lf 1155205) (lf 1144001175227334686) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 103364025614356) (lf 7583703081) (lf 7583703081)) (lf 6510338137) (lf 3489890309)) (node (node (lf 1187857) (lf 8322285620) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 17181229094) (lf 4228341807) (lf 4228341807)) (lf 7449731119) (lf 6442876933)) (node (node (lf 4093878299) (lf 113258019946574) (lf 4093878299) (lf 4093878299)) (node (lf 15638012101) (lf 122058944790596) (lf 15638012101) (lf 15638012101)) (lf 3383707) (lf 94563637493788)) (node (node (lf 15637749927) (lf 84671790792716) (lf 15637749927) (lf 15637749927)) (lf 6107603027) (lf 3424597) (lf 1035941170838618140))) (node (node (node (lf 1646727) (lf 95663954509870) (lf 1646727) (lf 1646727)) (node (lf 34638441930791) (lf 1153006177068728342) (lf 34638441930791) (lf 34638441930791)) (lf 130857454854310) (lf 117656804573212)) (node (node (lf 1812127763) (lf 117655261069366) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672799) (lf 8191210149419573297200) (lf 69823216672799) (lf 69823216672799)) (lf 974899) (lf 927853682350473292)) (node (node (lf 87421577519247) (lf 8322416724) (lf 87421577519247) (lf 87421577519247)) (node (lf 12249124497688531386380) (lf 1153049062854688862) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3326229) (lf 95665028186140)) (node (node (lf 12550774955) (lf 5682263785514463297550) (lf 12550774955) (lf 12550774955)) (lf 122610110881943) (lf 3391845) (lf 1144031961552699420))) (node (node (node (lf 2885804043) (lf 95665028497454) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124557991190806554) (lf 8191147086930162090010) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 909355) (lf 918821194328277022)) (node (node (lf 118208171532435) (lf 963872581281824826) (lf 118208171532435) (lf 118208171532435)) (node (lf 4765294659) (lf 1153043562209460272) (lf 4765294659) (lf 4765294659)) (lf 17248887001) (lf 8926298208)) (node (node (lf 794655) (lf 126452159529050) (lf 794655) (lf 794655)) (lf 100949364644900102929465414) (lf 3457325) (lf 102258474139676)) (node (node (lf 130304007577741) (lf 7674593210272011567118) (lf 130304007577741) (lf 130304007577741)) (lf 52232909905947) (lf 3457393) (lf 8322416668)))) (node (node (node (node (lf 1204359) (lf 86868935475230) (lf 1204359) (lf 1204359)) (node (lf 105015240155279) (lf 5682272796012252938260) (lf 105015240155279) (lf 105015240155279)) (lf 69825364451359) (lf 3383707)) (node (node (lf 1171471) (lf 7516635188) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 96768163708966) (lf 4094009373) (lf 4094009373)) (lf 8389500973) (lf 963865983540641797)) (node (node (lf 50031738724379) (lf 112158508449868) (lf 50031738724379) (lf 50031738724379)) (node (lf 4899528773) (lf 118760007204926) (lf 4899528773) (lf 4899528773)) (lf 141304358887615) (lf 86867458637852)) (node (node (lf 783718705347707014) (lf 936845486160740400) (lf 783718705347707014) (lf 783718705347707014)) (lf 62127843434573) (lf 3350935) (lf 102262903357468))) (node (node (node (lf 122887) (lf 94564442865708) (lf 122887) (lf 122887)) (node (lf 97318457409704) (lf 104463537258516) (lf 97318457409704) (lf 97318457409704)) (lf 827491) (lf 8925921308)) (node (node (lf 5435957263) (lf 8322416692) (lf 5435957263) (lf 5435957263)) (node (lf 4228309023) (lf 7010591507102250238000) (lf 4228309023) (lf 4228309023)) (lf 17114718415) (lf 8926396468)) (node (node (lf 10478020865789331144716) (lf 1144027563506401358) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5302231115) (lf 17181491270) (lf 5302231115) (lf 5302231115)) (lf 3260681) (lf 1035922479140667420)) (node (node (lf 15637815465) (lf 1153022669072302092) (lf 15637815465) (lf 15637815465)) (lf 48933972369429) (lf 3342681) (lf 117653516222492))) (node (node (node (lf 1646725) (lf 837765195719196718) (lf 1646725) (lf 1646725)) (node (lf 93694038668630720082395158) (lf 7010555464011580047382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62129454243913) (lf 126450682527749)) (node (node (lf 46732801187861) (lf 6711672886) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551768223) (lf 1153029268558086192) (lf 140200551768223) (lf 140200551768223)) (lf 13651140118577370775602) (lf 113258623926350)) (node (node (lf 122606218076303) (lf 1144031961552732246) (lf 122606218076303) (lf 122606218076303)) (lf 936861435992506508) (lf 3244315) (lf 102258474123292)) (node (node (lf 1417261) (lf 6493929531958414721038) (lf 1417261) (lf 1417261)) (lf 118761685827734) (lf 3408231) (lf 7516930076))) (node (node (node (lf 10403029131) (lf 963865985285799982) (lf 10403029131) (lf 10403029131)) (node (lf 104466222637226) (lf 1153035864151556122) (lf 104466222637226) (lf 104466222637226)) (lf 109412288176133264657432618) (lf 86870479077406)) (node (node (lf 963857191877664902) (lf 102262903619642) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 55531042086981) (lf 8191210153817619808312) (lf 55531042086981) (lf 55531042086981)) (lf 1024123) (lf 8926494816)) (node (node (lf 10625756948515482959888) (lf 8322318432) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 114912858300559) (lf 3440943) (lf 117653515976732)) (node (node (lf 8707709976289488486540) (lf 96766553096206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12765696388194831515674) (lf 3391859) (lf 774706004842872862)))) (node (node (node (node (lf 1335443) (lf 86869740830750) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 84672327663636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 140202699579599) (lf 3506559)) (node (node (lf 113810124972175) (lf 102262903357492) (lf 113810124972175) (lf 113810124972175)) (node (lf 68723570810909) (lf 104464745218086) (lf 68723570810909) (lf 68723570810909)) (lf 8523751535) (lf 1035923580733145134)) (node (node (lf 102815008776339) (lf 963883575995449422) (lf 102815008776339) (lf 102815008776339)) (node (lf 5973286981) (lf 1153043563148984382) (lf 5973286981) (lf 5973286981)) (lf 140754602934462) (lf 86868935032860)) (node (node (lf 1035923583015338118) (lf 78074720927756) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 62128917192777) (lf 3547567) (lf 112156226453532))) (node (node (node (lf 1171591) (lf 94564711661612) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 114359142055956) (lf 3691421747) (lf 3691421747)) (lf 13134568226422340206628) (lf 112155286536199)) (node (node (lf 9731956877) (lf 112158508154934) (lf 9731956877) (lf 9731956877)) (node (lf 8523341855) (lf 1153022671488221232) (lf 8523341855) (lf 8523341855)) (lf 62129454063665) (lf 8926167094)) (node (node (lf 4228112411) (lf 8322236500) (lf 4228112411) (lf 4228112411)) (node (lf 13758980291) (lf 122059750096976) (lf 13758980291) (lf 13758980291)) (lf 3244301) (lf 95661135872028)) (node (node (lf 3154485291) (lf 7674701295563557027852) (lf 3154485291) (lf 3154485291)) (lf 1531270608053633044) (lf 3473755) (lf 8322187292))) (node (node (node (lf 1384601) (lf 927837186790375470) (lf 1384601) (lf 1384601)) (node (lf 1515577) (lf 104463671476246) (lf 1515577) (lf 1515577)) (lf 15638257833) (lf 8321728519)) (node (node (lf 83572884127876) (lf 8322416694) (lf 83572884127876) (lf 83572884127876)) (node (lf 516157) (lf 114361021104176) (lf 516157) (lf 516157)) (lf 7986798679) (lf 8926265428)) (node (node (lf 122608365592727) (lf 117655261184086) (lf 122608365592727) (lf 122608365592727)) (lf 1062963875027648652) (lf 3178789) (lf 117653515960348)) (node (node (lf 103915728511147) (lf 8191029986742780477454) (lf 103915728511147) (lf 103915728511147)) (lf 53332287348821) (lf 3309929) (lf 126450683084828))) (node (node (node (lf 11476787339) (lf 95665833852974) (lf 11476787339) (lf 11476787339)) (node (lf 1548349) (lf 7674638258362913259556) (lf 1548349) (lf 1548349)) (lf 1958091) (lf 783720902088310828)) (node (node (lf 5972893719) (lf 1144016568389992506) (lf 5972893719) (lf 5972893719)) (node (lf 112163609419908) (lf 17181376568) (lf 112163609419908) (lf 112163609419908)) (lf 208915598884972) (lf 126451354222599)) (node (node (lf 11476983971) (lf 1144040757645852768) (lf 11476983971) (lf 11476983971)) (lf 131405666967695) (lf 3506485) (lf 126450682740764)) (node (node (lf 26941189349415) (lf 8191201123528620867598) (lf 26941189349415) (lf 26941189349415)) (lf 53332690034767) (lf 3252619) (lf 86867861487646)))) (node (node (node (node (lf 1089541) (lf 1144001175227203614) (lf 1089541) (lf 1089541)) (node (lf 3288719405) (lf 6936768486617095995412) (lf 3288719405) (lf 3288719405)) (lf 139652943757518) (lf 86870344319004)) (node (node (lf 7600770206283894702214) (lf 117654187327540) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685099180) (lf 1153030367398641702) (lf 12685099180) (lf 12685099180)) (lf 7449927759) (lf 112159112134708)) (node (node (lf 102265185853578) (lf 113256140849230) (lf 102265185853578) (lf 102265185853578)) (node (lf 14027399367) (lf 114362363281476) (lf 14027399367) (lf 14027399367)) (lf 3260675) (lf 94561490010140)) (node (node (lf 7046766629) (lf 81373255860236) (lf 7046766629) (lf 7046766629)) (lf 114912791199888) (lf 3359055) (lf 963883575726948380))) (node (node (node (lf 79791760605869320014184452) (lf 94566322405420) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638464533) (lf 6493947550754970746902) (lf 31339638464533) (lf 31339638464533)) (lf 108203214782563847118798918) (lf 8926167068)) (node (node (lf 14026940557) (lf 113258019799094) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705583) (lf 8191201142220318539824) (lf 69823216705583) (lf 69823216705583)) (lf 13577312605488242360368) (lf 8926396470)) (node (node (lf 6375596055) (lf 139646433230932) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 122060286967896) (lf 1679437) (lf 1679437)) (lf 3326223) (lf 963865983540641820)) (node (node (lf 3154468875) (lf 1153040261258608652) (lf 3154468875) (lf 3154468875)) (lf 103367511432038939215151174) (lf 3375457) (lf 117654455762972))) (node (node (node (lf 1138699) (lf 927837189072076846) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665770) (lf 17181098006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 893003) (lf 774706006252159006)) (node (node (lf 47832447049751) (lf 102261024522298) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 1153040263674527792) (lf 499769) (lf 499769)) (lf 2105529) (lf 117656670437462)) (node (node (lf 999903581552459918) (lf 8322285658) (lf 999903581552459918) (lf 999903581552459918)) (lf 44535523106831) (lf 3227943) (lf 126450682724380)) (node (node (lf 103915728511141) (lf 84671925010446) (lf 103915728511141) (lf 103915728511141)) (lf 12691792317210438467608) (lf 3285391) (lf 8322318364))) (node (node (node (lf 80999653353768227677749252) (lf 95665833902126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8389107771) (lf 103365099356196) (lf 8389107771) (lf 8389107771)) (lf 7584194661) (lf 94566926254124)) (node (node (lf 10268893333) (lf 927853679867445324) (lf 10268893333) (lf 10268893333)) (node (lf 118211393167559) (lf 114361826410556) (lf 118211393167559) (lf 118211393167559)) (lf 1711436586065690684) (lf 783713199668314140)) (node (node (lf 88255274378863047984037892) (lf 126452159529060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 131406606491791) (lf 3424567) (lf 927843783054671900)) (node (node (lf 34637904994319) (lf 7674728318260832927758) (lf 34637904994319) (lf 34637904994319)) (lf 69825498701911) (lf 3375485) (lf 7600977379558972555294))))) (node (node (node (node (node (lf 1335429) (lf 927828392173748254) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 122055320911886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 69825364451415) (lf 3506557)) (node (node (lf 774698310208405636) (lf 95665834033198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094074925) (lf 1153035864822644772) (lf 4094074925) (lf 4094074925)) (lf 7315693645) (lf 837765197128482862)) (node (node (lf 1269787) (lf 1144026463994642508) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 114361960628286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 14093884496544365527102) (lf 927828389891653660)) (node (node (lf 88859811120682653817520134) (lf 936838889090973732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8781650092016033906830) (lf 3473723) (lf 102261292744732))) (node (node (node (lf 1220741) (lf 1144001175227432990) (lf 1220741) (lf 1220741)) (node (lf 7583703057) (lf 8191201126827155750932) (lf 7583703057) (lf 7583703057)) (lf 6510338129) (lf 8925904924)) (node (node (lf 1140973581) (lf 139646433230900) (lf 1140973581) (lf 1140973581)) (node (lf 4228341791) (lf 1153043561538371622) (lf 4228341791) (lf 4228341791)) (lf 17114718439) (lf 8926265396)) (node (node (lf 1946329101) (lf 1144027563506270286) (lf 1946329101) (lf 1946329101)) (node (lf 14564335817) (lf 17181474884) (lf 14564335817) (lf 14564335817)) (lf 3178761) (lf 963864884028997660)) (node (node (lf 11879653541) (lf 91268860657676) (lf 11879653541) (lf 11879653541)) (lf 6107619411) (lf 3490133) (lf 113257214492700))) (node (node (node (lf 1187973) (lf 95665028251694) (lf 1187973) (lf 1187973)) (node (lf 34638441930775) (lf 91269531746326) (lf 34638441930775) (lf 34638441930775)) (lf 130857387475110) (lf 8926216220)) (node (node (lf 10134659219) (lf 6443188278) (lf 10134659219) (lf 10134659219)) (node (lf 105015911243935) (lf 1153025970023153712) (lf 105015911243935) (lf 105015911243935)) (lf 811091) (lf 112159112298572)) (node (node (lf 105014032031895) (lf 139646433362004) (lf 105014032031895) (lf 105014032031895)) (lf 114912724082829) (lf 3211543) (lf 95665833492508)) (node (node (lf 11611234443) (lf 7674512145478718750734) (lf 11611234443) (lf 11611234443)) (lf 119311441649815) (lf 3424613) (lf 6443188252))) (node (node (node (lf 2885902347) (lf 95665833803822) (lf 2885902347) (lf 2885902347)) (node (lf 105016045559963) (lf 103364428267546) (lf 105016045559963) (lf 105016045559963)) (lf 811083) (lf 963857190602063902)) (node (node (lf 711652314142883974) (lf 963872582355566650) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13356277955) (lf 7010609525898806263864) (lf 13356277955) (lf 13356277955)) (lf 17248886969) (lf 126450683084805)) (node (node (lf 794653) (lf 8322416730) (lf 794653) (lf 794653)) (lf 100949364581849158054887438) (lf 3522861) (lf 112155286749212)) (node (node (lf 6936768500368374268044) (lf 91268994875406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12765696389844703002698) (lf 3482023) (lf 139646433361948)))) (node (node (node (node (lf 1204363) (lf 963857189192777758) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 82473304375316) (lf 131403384938639) (lf 131403384938639)) (lf 69825364418639) (lf 3408255)) (node (node (lf 43433863667727) (lf 8321941556) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 1153018272770555942) (lf 8389107757) (lf 8389107757)) (lf 15906480301) (lf 963865983540641799)) (node (node (lf 50031738740763) (lf 1144026463994773580) (lf 50031738740763) (lf 50031738740763)) (node (lf 5436416071) (lf 1153040264614051902) (lf 5436416071) (lf 5436416071)) (lf 141304358756543) (lf 86867861291036)) (node (node (lf 8486285992611741450374) (lf 2097251) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62128917192783) (lf 3375425) (lf 1144016568389681180))) (node (node (node (lf 188423) (lf 94566321913900) (lf 188423) (lf 188423)) (node (lf 97318457409680) (lf 7674728321559367811092) (lf 97318457409680) (lf 97318457409680)) (lf 843875) (lf 9060139036)) (node (node (lf 139277) (lf 102261024309302) (lf 139277) (lf 139277)) (node (lf 8523341879) (lf 7674674293757002055728) (lf 8523341879) (lf 8523341879)) (lf 17114718383) (lf 8926494772)) (node (node (lf 1302559) (lf 117654187327572) (lf 1302559) (lf 1302559)) (node (lf 6107537483) (lf 1153049061244076102) (lf 6107537483) (lf 6107537483)) (lf 3293449) (lf 94565516541980)) (node (node (lf 15637881001) (lf 103363488743436) (lf 15637881001) (lf 15637881001)) (lf 46734814781461) (lf 3359067) (lf 6040485916))) (node (node (node (lf 1253521) (lf 918829989012013102) (lf 1253521) (lf 1253521)) (node (lf 93696104730989123407855654) (lf 96767089967126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 62129454227529) (lf 126452897726492)) (node (node (lf 83417800140907063963435012) (lf 7516979254) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015844126878) (lf 7674737344151785357360) (lf 105015844126878) (lf 105015844126878)) (lf 8523800679) (lf 113258623959118)) (node (node (lf 122608365592731) (lf 117655261151318) (lf 122608365592731) (lf 122608365592731)) (lf 8707800064226900869260) (lf 3277083) (lf 112155286732828)) (node (node (lf 90673421238059478307651620) (lf 6936651389728249266190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 999917878962077846) (lf 3424615) (lf 8322236444))) (node (node (node (lf 11476770955) (lf 963865986091106350) (lf 11476770955) (lf 11476770955)) (node (lf 104466222637210) (lf 17181130778) (lf 104466222637210) (lf 104466222637210)) (lf 1958125) (lf 86870344990750)) (node (node (lf 963857191810515078) (lf 1035930175722487866) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 918844288368394372) (lf 7674728341350577111096) (lf 918844288368394372) (lf 918844288368394372)) (lf 1040507) (lf 139646903238752)) (node (node (lf 2617548835) (lf 139646433263712) (lf 2617548835) (lf 2617548835)) (lf 122609573945543) (lf 3457327) (lf 6040240156)) (node (node (lf 8707709974640019669132) (lf 8191147080333092323342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 104576584825607806998102042) (lf 3424627) (lf 783713200205316126)))) (node (node (node (node (lf 1597587) (lf 1144001175227154462) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 6789140490831622602772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122609976598687) (lf 3539327)) (node (node (lf 96217938911371) (lf 113256140750900) (lf 96217938911371) (lf 96217938911371)) (node (lf 68723570745373) (lf 8191210143922015158310) (lf 68723570745373) (lf 68723570745373)) (lf 7584211023) (lf 95666438012974)) (node (node (lf 837756402512576650) (lf 963883576398102606) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7047094345) (lf 1153049060707205182) (lf 7047094345) (lf 7047094345)) (lf 1153061708313116862) (lf 86869740339228)) (node (node (lf 1384489) (lf 5682263784414951669772) (lf 1384489) (lf 1384489)) (lf 114912858316945) (lf 3342663) (lf 112156629106716))) (node (node (node (lf 1237127) (lf 94566322274348) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 8191291198819703324692) (lf 3959857203) (lf 3959857203)) (lf 13134568224772871192612) (lf 113254932381701)) (node (node (lf 11879456911) (lf 113255335444534) (lf 11879456911) (lf 11879456911)) (node (lf 34638576148527) (lf 7010609521500759752752) (lf 34638576148527) (lf 34638576148527)) (lf 13577312605488510992464) (lf 8926265398)) (node (node (lf 6375596059) (lf 6711672916) (lf 6375596059) (lf 6375596059)) (node (lf 13758980235) (lf 17181573200) (lf 13758980235) (lf 13758980235)) (lf 3162383) (lf 837765192095219740)) (node (node (lf 3959791659) (lf 104463000387596) (lf 3959791659) (lf 3959791659)) (lf 1761367) (lf 3490139) (lf 139646433132572))) (node (node (node (lf 1646745) (lf 927837187193028654) (lf 1646745) (lf 1646745)) (node (lf 3825655861) (lf 1153025968278323222) (lf 3825655861) (lf 3825655861)) (lf 128108541313192) (lf 9060712476)) (node (node (lf 10000416900) (lf 139646433361974) (lf 10000416900) (lf 10000416900)) (node (lf 516153) (lf 8560226095687728234544) (lf 516153) (lf 516153)) (lf 7986798647) (lf 8926298196)) (node (node (lf 855771350710796430) (lf 117656066588758) (lf 855771350710796430) (lf 855771350710796430)) (lf 1695823) (lf 3195173) (lf 6040223772)) (node (node (lf 97318390292621) (lf 1153003977508569102) (lf 97318390292621) (lf 97318390292621)) (lf 48934106603593) (lf 3359083) (lf 7516979228))) (node (node (node (lf 13624270987) (lf 95664223289390) (lf 13624270987) (lf 13624270987)) (node (lf 4094124085) (lf 96768029491236) (lf 4094124085) (lf 4094124085)) (lf 1958059) (lf 94566925893676)) (node (node (lf 5972893717) (lf 102262098395194) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 1153043562746331192) (lf 1630279) (lf 1630279)) (lf 1711436586065690684) (lf 126452763689062)) (node (node (lf 1351717) (lf 8322416736) (lf 1351717) (lf 1351717)) (lf 113813078204559) (lf 3522869) (lf 7516635164)) (node (node (lf 26941189349391) (lf 104463134605326) (lf 26941189349391) (lf 26941189349391)) (lf 69825498701915) (lf 3449251) (lf 86868935229470)))) (node (node (node (node (lf 106501) (lf 1035914783230836766) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 7674638249566820237332) (lf 62125695688749) (lf 62125695688749)) (lf 122609909481630) (lf 86863432089607)) (node (node (lf 7600842263877932630150) (lf 6443188276) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548460) (lf 8191291208715307974694) (lf 1548460) (lf 1548460)) (lf 7449927727) (lf 113258623778868)) (node (node (lf 102264984453258) (lf 113257214591054) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564270279) (lf 8191291225207982391364) (lf 14564270279) (lf 14564270279)) (lf 3416479) (lf 94561624227868)) (node (node (lf 7046832169) (lf 1153002877862707212) (lf 7046832169) (lf 7046832169)) (lf 114912791167120) (lf 3408207) (lf 113255738097692))) (node (node (node (lf 1187975) (lf 927837185984856110) (lf 1187975) (lf 1187975)) (node (lf 33538661720085) (lf 7010456384819777716246) (lf 33538661720085) (lf 33538661720085)) (lf 108203214782563847118798886) (lf 117653515763717)) (node (node (lf 14027202705) (lf 7516880950) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705567) (lf 1153024870511509552) (lf 69823216705567) (lf 69823216705567)) (lf 13577312604388730732592) (lf 8926494774)) (node (node (lf 4228112399) (lf 7517012052) (lf 4228112399) (lf 4228112399)) (node (lf 44535388921869) (lf 17181638744) (lf 44535388921869) (lf 44535388921869)) (lf 3178773) (lf 95663551791132)) (node (node (lf 3959775267) (lf 122055186694156) (lf 3959775267) (lf 3959775267)) (lf 103367511432038939215151126) (lf 3408225) (lf 1035945568885194780))) (node (node (node (lf 1006739467) (lf 95663954755630) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550665754) (lf 1153012774407028762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 892971) (lf 783713205506916382)) (node (node (lf 84023517438318590189256710) (lf 102262098264122) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499761) (lf 122057602613296) (lf 499761) (lf 499761)) (lf 1908953) (lf 8926265434)) (node (node (lf 999903581552427150) (lf 139646433230938) (lf 999903581552427150) (lf 999903581552427150)) (lf 52232238784527) (lf 3309863) (lf 7516618780)) (node (node (lf 130304007577765) (lf 8191048001141289992206) (lf 130304007577765) (lf 130304007577765)) (lf 14564384969) (lf 3375473) (lf 139646433263644))) (node (node (node (lf 81000833945388945089052676) (lf 1144009971320225838) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064504349) (lf 7674701308757696561188) (lf 33539064504349) (lf 33539064504349)) (lf 8389533805) (lf 94566926286892)) (node (node (lf 14563877015) (lf 112158508220492) (lf 14563877015) (lf 14563877015)) (node (lf 127007486189767) (lf 118759872987196) (lf 127007486189767) (lf 127007486189767)) (lf 2089087) (lf 86864908501020)) (node (node (lf 92370051022980) (lf 8322416740) (lf 92370051022980) (lf 92370051022980)) (lf 8781650092566125297862) (lf 3522871) (lf 102260219002908)) (node (node (lf 25841409253391) (lf 8191237152325639897102) (lf 25841409253391) (lf 25841409253391)) (lf 69825498701903) (lf 3391869) (lf 918821191845249054))))))
set_option maxRecDepth 524288 in
private def p16813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13bc5e5425d89e60972132c4f304c9097e279825e84c713cc13144f589da13d2284c4ef0a110fae27883ea87df13c41f743e789e20f9a1f4c4f107d10fb627883ec886f10b421b40878176021a5d3c4b1174d0cee01b833a970b009c5c240d3804e034a0c6c0390319063e01c818e832300e40c8419580720652183c03b060d0c2e01d830a860b00ec182430980760c220c9c03903250226012808881af009c06b409f806a027a051c03501452dde0138b7681d300dc07440eb806e03aa077c03701dd03b601b80ec814300d4050409b806a026a04ec0350139022e012808a81ab009c06a40e7806e039a0bfc02902fd0bbe01582ee85e700ac17942f180560bc217ac02b05e92d862768b6091db13b44764b4f80562d3a03bc09b00ea01dc23d4aa9955212d4550483d907a0884111882a907b221c10e883c982b2a2c555824914952ba657482e1157d23b627884f311d912262448179039d205660a840307ee205260ac95d081a206a4bec42d085e25f2609c2e115ed28b64fc81fb153126de4db81271459304609081271349303e0828258981b0ccc1c14a3987c20f3a4dfca39024e26fa604cc0902c2302e0b287d89813206c0b3871689fb13b427e4bdb885e127c26b8c088bff2f6c2ff4c09830610fa5c6c4ed1719301e5d18204980b121427bc4ed09ed300e15a85c68acb179c2b24c018afa180a5ffc33116a12ff626c8b788a97152c0884bfb83762df227cc4ed09f12d6e0dd8b5a97f3075423d4bf7874e101c1f44b8d89ee182e5c6860a8b47179c2d149a3880e14022c0c121024e268a27ec4fd0b012f26304859305c5171e2768bc909ed10d60bc84348ac706dc13c8b7c886b10b4244821d036a0a1c21a81cf0b8e17dc2b14bf5846a095c127494d8ade161a2b4c60d0ad1173e01e894d010516f65b8858e8b5f16bc30685bd085516862e785f70b4114ae2fa852b00792fce2e385f70c0517ee1e183c702bd17b62e885b48aa718042f684cc82db05b42a985488a8317ec2a0494d8a6614a248dc0c101bd245e48b83f307ea0fdc48d4917922e249c2028952922f101c2048916881f24742078948924325341fd8920922b0ff41ff891497e308dc11c888e8afb17dc2be4bef85120a3441745ef8bee17bc26645378bf214da2a9c5f50aa522ce15482af116514ce2fd85328aaf00f40be85570a5115662fa855896972d2c171411d820a016a08dc11d001e046a5b6c4a309a22db25f6c1b7050609825f5cb5108ba13d227dc48d051e13ea5e0c4af1781162e2c585950b712fa6253851297cf13cc15c85c08b5317dc2d44be5817e016a5f1c5950b1517462f385d0972b13cc15c8b948c17182c2c0850389de140c262825c97c32dc42fe4b7d89e60a8c5ca4b4d89e60a9c0878b4d04be11ac5be4bdf874e0fcc1f34bdd89e6043c1fc83ea969b0a9c5a64ba989062ea25edc6010b7d16762fe860d0b392e6e2178b9a97b3133c24d850097af0be421e4bd5889612e22a5c5f90a9514b6296803c877f0e9c1df4bd38a4a14022edc4950a0111b62ed846c8a3f147c2ff4b97871a12ea292c60b0a4a17f45cb4baf89e2122c5d74bd181320e0a5e7c2c9095e14625e6c60d0b5d141e27785069797128428345c189a61412290c5210b810cee06580ee845f0b2c28c422d845e01441164339894613bc26982c30a05006e19d833900352f262b88bc789de133c24d8502888310bc2204bc589520c0c2234bc386662e2a5e0c2c90a25175e29285d708d9176623682050bb218042b545b78a4216da5dfc48b081213bc27a85fd0a4a16bc3058b648b6318042d84337866e0cd400d439d873a16c25dec0170231082e10582309777088c25c4bb98c0a16662f38598976f12e45dac5ff0c0217825d9cb490bbd2ec62418b9d097215a430685de9717123c5c54baf8c1614942fe84f4975b12545d5c4ef0a052ea611184ba974f02640e482c704292e960e482148ae32e3430545238a4615c216dc2db049d2e8e2b68ba18bee173a5cfc1bb04092e760da821f04092d4e5a9846c97370be42204b99817608c25b6c4f103760af40868b6d0a112e5e27884f8972b08e412e4b9387460ef2280c4ef0a012e460dd822104092e3e2d78b8d8c1a17f22b7c5e70add14b62ee852c810f00940f0808681b3009c06c4b8b838a11ea5c4c4a9066611ea5c3c0390346016a069c0c901a50b3e16784af05a12e16064810101a52e0e01280868aaf17ec2ab4b81807206840c944fd8a4a17f427e4b7f89da16042c485250a4217f42db83eb08ba13f25bec4cb07d92dee194805a96f32de427e85fd0a4a16042f5825d08d213325bcc45b08be133412e85ef0bee16125bbc0c701ad2dd602783e296e712c41c34b718c1a16025b1cb6308550e7628f860e87330e64029839c96df0c0400d4b6d96be09823f0c1670fc12dae0ad820d02b12da61ea842a96cf15242fa853a96cb13bc25083310a02130c1f345938a46164a5b1cb490b792d86246829309ed2d7620184ef02122d7429285fd09f12d7e30785838c02160a5aec4ef0b02182c12f84c50a092d6e11b825c96b3098422f84f696af13bc2d785b10a4a147c2fe860f09ea11642804b55821e06ec1f484cb04c92d4e30085d896a313c41d283e6969f0b9c18d82f0969b13c408782609697163c5a4c60d0c152d1e02780550465) (ReplayFast.packedGroup 6 0x2cdc5ae839895bb014c02c823115b210941938adc960702fc1d04559810615642138425183e282e5058b0300a60164193823115b12c0e1f18055009e2aa61188ae294172b745058b32954f02f41cf4a0b817608b41188cbb03ae016425689c3868e0e822acc16b0ab2282a2aec055191d1566553816502ce109c212855d0a92280c2ac8a048abb26ec4de8559817e0c9c4e1417b8ab215740b7817a954f02dc28b823100aa01640418427084a2d7465d83e31665145e257820d0a2d282e4d5816502ce109c2128ad915ba0c9c2a489f10172270e5ae839e935b08c40d581ad09d5155e2568c0c8a7312bc16685168a6f11bc23a83508353123c63c4187830e0fcc1fd8854830f21a41fa88528107061c1118227044a088460f8c45010614e40b481670a6e068c0d781a91552155c59c84b51689155e018842716762a1c0b78743089b008c226844b0aad14e604181870442307c5ae81670a6e26b429c8b38935b109c2128c0f166514e61c787388a6f0b84579842718250e5602c8051073d020e0c382e102ce05945ae83990446089c110821b0a2211dc2378c1f01060e7c18e83270791020e02780bd072a020c02f89ad0e3614c62e281ea872b02e45044083817a0cf404885390a66020c4e04187983e2d740c3839919760cf4572842515ba0c9c1cf80a5017202f44f889ab02ca059c02f807f0a6214dc65e8090830f307c1ca417b82fa05ec2258257030d173e23f8bb6872b0e54572842715b10e560b58165045a07345058231032e06ac0d08cbf039a05ac0b3816916722bdc5538393072a0b7401885cf160607844e14a0b817602dc65f8b391386282c1c7839300be02040494cbf884e2cda65ec22115c632ee05f839f197301641184cb788fe32d614584f683d311c423c81e8868f0d1c1a4847a99670f1c07540818a8202022a6c06d0111152602f809300fe15062998538819f033c2a080de8227031408980df0a92153204ec06b016a0272281cb4916e2140a658c4f3196211b42c386130a0532c626084c916bf2eac5af825c96df0f2c1e480e516dd2ede5db84f4995f08d412b8240995b04e40798ca3018a14ec2a480de905f225413c882e99570a1c13b883299530e9c1d18934994f11645d54ca597e610ca262c4c504b9328e0318092994308341694c9f95b610a456a4c9d8376081a64dc277050e0a243904c99820603622a3c57109f115062a08546992f05843e64c9584ae08d4649c0cd0485037615680dc886f121c21b4c91846e09dc12f4c8f809e08c2646c52d19193226251887a81bb037426c8c88991b16ac1ed40e9819603a2645c13313f1322612b823504a117e608782a704fa17e2643c16512ed0afe2dc85b717c6185415f4c8589520c0c2214c8388d6099215fc2bf0a0e141423284c504c9320614085ea98ff128c2834c7d88be13da63dc1c1042931e60e0847a98ef043c1314c75874a0fa221bc2ed086d31ce0b281610fad31c623383e6912708e44494c6f8916309a636c183040931ae21784d70bdd31a6224844498cf14a42fe4c658a5614ea631c1831531224e11a889298c308e412f457781fe03b2266c5770999317e0d1819298bb12bc28947f78fee05944674c5b852213da62cc2670235311e2098c4698af306c5c78b5898ab117427a4c5384f206dc1304c5187460eca2fac2bf0be9313e0e2826c989b183c625c51f09e9028e24284f480eb01d40514c4980de2e0a621c3a51885311e15a8bca988b129c2884b5796ae0f9c22e846309ea15c42804c438c1a2d5c1f3860f08c61402620c2f7088530fe2b884f6987b12ac22143b5819a0a541da84f71877169c3034c3989ee2f8412f4c378262295a61ac1a5031930ce2d883e698630a5427b4c2f83920862039c073013530b60d58258877b0ef42d485b2985707241364c2980e6028a5bcc48716f1309e5c784f6984b123427b460d8b62147c3064c2380e60272610c32f0ba9307e2578510983b10cc1d985a70b91306e24584f49833122c5f68c17971e13d25fbc5a30b692fb61d38beb865e0f9a5efc13b13ad2f5e0d6845697630cc41f34b9d876616942d940e78196039a5bcc2ed08652d960dd826496bb12b428840a1816e02821c0c47507012d6e551843b16552d661978b508b9f007c2e74b5585762d5248dc4ed16f101de01a80768c1b13b45f54601843e2ec22fcc4ed16b117de26a8bd68beb0a145ae45f388122d922f8c1290b0117ae2798b5a8bcf00bc48d45e589de2fda2eec4f317d917562788bde89f713b427d45cb89322e722e0c4ef0b8117160d4825884c313cc1304433885a10ca067c021019d10f6217843c82fb008c0be417b804605ea040c01f010101f600f807c80ff007c03f4083803e020a06fc02f01bd02460168090812700b40494185806206120c3c031030d034601080d085f700cc17d450589de141221fc42f087d170e30085c48a53183429445958c1a172a2bcc60d0af100062ee80008abb17d42ae45498bea15222bfc5950afd15de2ca85768acf16542b345a78b86169a2cdc5c30b3515462e1855088db179c23645ad8bce17922b9c5f70ae516962fb85a48b1b16342d645978b1a165a2ddc5bb0ba9157e2dd855e8ab717e42ad44cd8be61332297c5f1099914a62f584cc807b14bc01e45278a5200f228ec5270079000628e80009797)) (q (ReplayFast.packedGroup 6 0x34de15281bb04c1169e1518c60887f060421f452f8766169c297458b8b16098269ac00f01a934ce1528ab6974708145d1843e9a6315bc2d68205097231a60c08c68888b129c2224d2f874a0cc41f641ef88e211e40f74575805200940f3438387060cac236433f867e12ea2a8c48108fa2422096c5750aa204b2696ca25024e26ba695c8d5044221224e7c141139d27d609e813913e934a619883ee972f125c5cb4d2782822732692c3a5065e0fb2573cae705be2ab229ec53d0971022e05d808a85e711bc23a834a85d30ba41794d2386460bc2690c49909712ef60098bbc8a5b0a1c29645958b2a177a68fc3a507d9347605f82329a37120c0e84d1989e20e942a94d1788ba0fb268acadb14420ec45654bd189622f42689c2af191d34460e482c704e5343e15a840d0a0d30ce2ac83a7080e30cc3074d0d8b3604662eb85de80f301e408c455b8956084c2ad84449a1702540bd4cb3893232ca0cbc011032d301e0c18c0719a9342646f87b3021a24ca683c495050e088c1bd4d0584fa06ec6028be116f933f613e84f70bfa2dc415484d316fa11946764cf18bfa119467e4bd584422f52008c011002a0462149c293036a087c5b084890ace1822676cc3f175511362268be1190133562258bda80e310bc03849c3817a270a5b7c41716dd313623f8c4c83e303dc0f845c387ea170a5aac4f316a92b762698adc8b2f09dc2cb4cd188fe33c2659c47f19d9037e13c8cd4818b031406f48e39966238a599c4011665180624c8600991f12546474549814e15222fbc49d0bed179e07885e68e6f145c39b4b95816a334256ec2b915ba2e52681c2770442165a680c28b04422f2465b4c4d989a323a49bc93908fa24da2cbc2a50b2e336a67fcbe30c1213e267ecb7104b92d7e22c845f16bd33ee20c816e8357235447c82b7110d04760d5811c8af7154c2bd824e86df0c741b7830881eb00bc07a852a984702e41b9814d184533e605d85aa99ef02dc0394997809e0e7a002c103000a03520d6c1ad132d0d0e245832f068533d625782cd0a2501de05b807699e70cb41a14cf1844613ec677cbb5097533b611084b8842f30c411a8c668423085c23b821094e7126410345458a8a0d2a2d5c06d1705163623f844c8a8b123c5c181ca8a5b05e4539447380b201541f143dd868e0222002c00d000a040c193805a87b714b42d583dc83e30f6c06841e783ce11cc0f843db8a8a16341ed4a8b832a2a2a675c32307c50186030807e82db105466e40df81e604c40b680de8347068c12c4ce988e20e1a049c05f014e024a673c005001a016a672c0030016016a671c2e905dd01c62a985cd088101be037807108f5150e19380ff078a0f8a192c32505e10086010854299c3078c116436d86da0dd423d4cdf864e0e8266ec4ad0a31336e13b82a50bd53366166818c99af10545e74cd5855206dc2814b4b882a2d721bdc4d3055e095c5a58baa86ef0ddc1bd847a96f70c2418580530026027a5bac05316e9265e05f8b7a8be317c44cb8125133532b60548cac96730e9459c45438a5a150c0684cd3816a01ac04d4cd180d6027a064c0c901ad333e0078088999b02541c14ccb82ca059c38a4c1d890e0bb460e4cc987e60e9c1f445bb8b7600f2313c6270c56016a080c10101b1103e27f8917081d23a608588e8835f06bc12c4cc7821a3242662c329198702fc1cf4cb3880e0fdc47248e391c60ff447440fd81fe32ca063c0c701fa03aa61ac447186a110a660c48f03dd32fe08180d2997b0e9c1f7443385da10ca647c4d3175531e61458c0498df13441d38b56982731bc5f64c0f987e140228bc5170e8930361d38bba8bef10bc2fb4bbb89ea2ede5c78bb0968b12b420d822e967316bc5d84af38a3e32da294c4fb176a166a28bc74708fe145c39e873f15e6119c1d384f109ea17f43998735046a13642944af38e8e11fc39f85170e7a0e9c3a083f309ea2e3c1f345178a2e1d2457984190df92cce1c78331092e11fc27a86050bfa168c5e6836902660faa579c5170e921cfc57982cb0dfb1bf40b2874095e7146457984ad0e721d043a3833107ea0e3c23f84f50c0a181c2d1852106ca10ac17b83d30791020e0ce808295e7124428c49a38c0a16b425b455989a2268a28bc7410a2e12542ac85010c1e147c227874695bb2f8c30b8baa95a70abc5d54abf874a31aa543c22d04462afa2e4c223039d166e2418bba899b32bc11a84cc886710cc1a1859b0b91282e24a82a91961170e6138bb08b7b01743a245978b7a0b8a2adc449043612e22acc3f70e7d155623f8c5a8a7b170c2f0451d96922eaa28bc4d30e69113e23f84f4889b0a0427b438584fa13da1c0c7e112e1038607083ca86ab01ac05a8b830112027404d834d866612c40d442fb85f6165c29e420f88de11d41a741cb86aa11c41a64197839609c20c3c20f035105f619483a082f70e041c2416f894e1462041c031004605bc22681850ab6155428e844f02f901765a0808300ba08845ae8c1f030d020602f8081012105ae02c805704b101762ac838f00ba307c56e405d8ab20d5c0418c45061201741cf80bf01722b4c1b189f080bb15641c7835701062b64594816702d610941b18a03016e145c04f8231045a282c02e8197035a069c0d081ab039a26ec03e8b3b150e2a84579817b0a6915662ac833d0726) (ReplayFast.packedGroup 6 0x1e0a293c4d30ec9121e2048dc08867121c219426584ca2c7c1ae8b1a84cb0d8c1af8b1881e3134c11c826480c3149c299812300c1033e07880ce8a830d5c1ff8810804303c4010440f922a103a03ec54100f92e0e69a8b829b9707841164dc984ce0a6a6e3c1b70a3937160a782189b8725e40b387e69b47053c13844fd866213f25e4cbc9180929f6225853c847708ec11e8a7c9b2b0c9c1cf4d5b966e109c5a04d4d967e10a459b4d2995c60b64589426f9a9a09ba686c21d04461a5a069c127024628ec0698a6e99d311bc6744c61895a0ccc1c34bd9807e01141d04b9f97b21e222e9c4a71a7915fe14a8cf08a47148c1fe840712b5148e4a783f712950b6e2528239054613640c18b9b0b9a174c2c185230afe2fec16d8b9e97ef06046ca45ed8bda2e6a2bdc23504ae15ea4a6c49f12992e362518b8c87df0cc40608bf706d5099620383a718c20fbc132860f08ca1422680c3a71a512e6e26a8b9a9237133c284420984120e1a27ec40b07d513262418d0c84c713f413144c7898e1304264891a97e702f40be443798362fcc21b4cf188fe13da666c5b70c2a16e45f183b385520eca4a6c2b717f6060c4a68204973712745cd4c69855634025afc4cb098609f42f2c2a916be179467884f6872f0e5c6664921922e24823f5c2230fd52f865f08da28b97126423f84f50c0a15bc10f85cb18d2173a63bc10f18ee132c1f445dd891e356a141c2830bba2f846024ca789e6329a6e0c4850bd531465f1825c959b2b342188a7898770bb460d8c3b18a10b0e1618d809b7f02c405781d08ff30abc3fc4c7f856a0abc3804c57855e1702262c2b318fd108e2b885068767141c282846509890d0e05186030b4a18142cc83a505da315c1a18423076536f66138bfe9b770e8c1ea83b296f311f41768b7918352f9e2698be69aff13446bf4bb9892a141a2ffc38f09ea17fc5b44bb5976a306a5bccbb916f136e611c8c6a9b6f0e3c6a84d7989a6077a5aacbcd16e22d52692cb8f1af1152e6928b8f183500ce0198031088114fe2a5853e9b6b0bdc0c084409967128420485008b7718142d68cb288a316ec2284db3895a0dfa208c495082213442804db18a3e306a60bc48b0986305c5f54bb5976a35426d7c41b16b936b61fe84d10bb5310e1c7847f085617fc27a4ad387ee310a2a9c2350aa523be2698ad28f131e244774cf984ae34023c4c1670f11153e0f08cf882230c8c0158035016e0472000c0010a9e0442060c3a7080a2ec2010c0c1004131f613e8c7c97fb0e9c5fe4c7d8b06147c63e8b7c98df0fdc6374441899e11022a8c47f0aa117660dd85d89b5716cc2dc85ef17c611a41314cc1838633026d4c511059e14526d3c09916e5369624b838f096d033e06080ce9b4706ec12e4b9789022e5a6d0c93307ee24e26cfc97707ee259a120c277048125d613d89749b3b09ec13b876085df0b9c17743ef8b0616c41f74d9b898e2faa641c38f09750e461c8836487df320c1f74d41891635025f3c23909e60fdc1d28be699fb0ffc5e54ced990a2602630cbe30c2e16242db83a7080e142423183ee92eb043463041df84720ae467e41d383a6077c23d452f885a0bb429745e596be33b222dc3a508b509fe066827f0485147627e825c88c310bc4ba445b8bca116c230851d09e90c86237853706a60c841cf4c67885a319c0514d99874a0e8c4a44c718c0617f42f78bcd18e1360624a8c4c994f06ec6c94be797ce360430884610bdd179627685530bde183c3018ca6873b17941ce85589b2f12542ac4d8189e214043088d810c1d0afe15f88189b2b023410c4d93894a0cb42eb4d918a261454256841e9b1f11dc0f64ca7994e13d2220c49b088131562d8851f18aa347a2f5cc1717fd0a0614085ea9b1b2414492838d12ed362e06f85609b130c841bf4c6d836a08746364c35860612a461a4d7d856635f2526ca4d027227aa2ecc42f093e060c2ec42bf821e103415f83e89b0f20dc448828b11e53616148827b11e50ec651d8b3f07622c9a6b6cd6d114a0a243ec4d8388122ffa6c0c5ef0b6231c267ecb5f19f935fe2038c429afb128c5d54d7b892a11fc676451d8a3a17f26bcc29109f108260468208902320446bbcd770826103448e4d7792be102c49345eb99fe17aa41bc27d04ee2292416c82d114a0a1c41b482d85160a3c416454789460acc14885471755204640e8811081220126bac48d051e33b265ccaf505c22b8a029c053197135ce43d81bb16fa233a6b8ca3b024e27026b7c4190a2935b6148828b0eb135366a6827284d309a423d4d6b837633fc5be4d69913e350c44b4d67883208ba6b2c3a317f9358e0ab850f02b135861668d5f883633726aec38f1661356e0f783529ab3129c2214d21844234825acc4af16b1355e20c85189aa308846ab4b59883235422d7c38b07ea16bc5ac4d57893212ea6aac3f517fd354e2578d51859a14620b8c17103d5353e217849d066211b25fec27d09da0a8c11c8bfc87b70c641ed4d4d838a0a7a6a5c1090b4d352623484c904b92ac66798ab09a8f112c26b843c9a8b095c1714d43880a2ffa6a0c32d08d9319665180f918c934fe5b88bcd04fa2d3269ec0390076111a23cc47903d5327611084991a6e04cc64e4d3b85562322679c2d71585319618b8c6496f30e34679453d890214f45bc4d39821a))) (q (q (ReplayFast.packedGroup 6 0x1fc0128697071a125c34c848b0d42011c026801d067a0e6c001809f004e00a44f189c713ca05e611f84f70876268a047c07f0d32122c013802914662a0c11f84f70c0a16b425b804988621a4a012c179004a0e2c374402582f21a84023804d003a0cf41cd800300fe027c0248027009607ac01289c7047a09644f9402582f21be424584ed008e013400e833d0736023c337802503fa08040fa8d930bfa306a0fac07f008e012c118898c804b1be42458047009a007419e839b00d21a840138025089a1b041658651136a049c51541eb8df2122c27684a5008e013400e833d073601a4001807f013e00a44c389e3011e19bc60d86050bfa350465382010d820b2c53f4179808e013400e833d073601a4001807f013e001c014804b071a05e40f589871312278c047867103ea29fc66c8a71046207ec53a41f5890207f41008b971b26177a0f5c1eb00fe011c013804b0462088450f41eb8d4201fc023804b047a07ac1188221155d07ae0f5807f008e012c118822115b21bcc273843115ad07ae03f80470056012c1188221159105e624084ed09ea0e3424084a5065a011c026801d067a0e6c034800300fe027c003804b0c0a17f42d185ad097612dc224817906ce261417b8d931ab207d40c789e482f30e34240807f000e012c0fb81fb1b2606344c5401d803a01a60bc8658803b01fc00e80690cbe0594348401d803a08842664069899a007403f806904421a62034c04b00fe001c0c6841b099a007410d84ad0d42012402380250052013423f822f0a320a8412c8069046a08843438691076a3434113828b196e095c63e86030bfa05a42f0857316e209045be81b308ca07ac247868907420e4c25b80831521133603f8697099a0a846af82b10cdd133637c807f0d2e1a843788485089a1b045a2852b0cdd0076350807f0092011c0258231003a1a6437c84cd04b21afc12b82ab155a0b2c68186c2899b007433881650dd90076350828b099a11fc65b86090b260074171825700d219840b286b680d312b403f841b045e1a1422686b0803b133425682a10a3205b46af83f1003a01fc34882b10cd500763508cb70bfa2dc45e686050b5a1594145807f02ca059c32f86670cd2126466d83a717da198c33285d507d210dc235806900391336350828b00fe1a5c2b88597099a1b041588b450cdd15c635082570d7913365e486f0890f0a6c2ba43ed874e0fb21dac07f1a1a088433a435b831a11121a9c1bb1299099613289fd13fe0d6c4fd420f88fa0acc2518bd517662f1a0bcc35300fe011c014804b02f208c41618a7882f305e437c8221041d0d4e0bc86f9041e088416181790df2083c03f8047004e00a4015804b04620acc51186af047e08f417185910de616b423e8acd09710b0e27f851a841f01fc0bc869883df123c23f8025005200ac0f381ef04360d3c1c48cef089d05e6107817900fe0b0c343868505723602161c353041f0ed421b8487041e0b0c33c420f82f2121c10f81b5076a11fc24a802500560b0c15984fb051e33442e3860507121aec1078d3085870b0c0bc448782f20ed421b849500fe1a1433a84d3055e35d221bc07f008e0094014804b091e071411881ea876b121c15984cd086e05e423f844f1b0217f435a8b49175a1ae426182ed076a18b2266c1791b021aca243c17900fe1a2460d85fd1692344c342435382f20d4c16186b086a705e423f82bd06a60a140bc8495189a18b221bc1791b021a6a1a9c2bd06a50ebe1c98b3682f305e436c435383762e3218dc5db0ae2113a0efc4d304fa077a0bcc6ad0d7a134c157823508b61b8203fc179075e01fc18d86770d0232dc2fe8b491a2619e218dc641075e12140bc807f004a00a401581c1086e0c6c266828b091e072c27b81eb06a60e24302821b066616b424384950975121e323807f0dc2121c36844378c82191c013802b05da28c421b86ad019a194221bc647075e306c2fe8b49004e00ac32082ed146210dc03f80490096344c12c869b047a2bc2266c07f06361b2465b85fd1692344c35944b9892a12e218dc64700fe009401586770d3a123c1a983330d460c6c6e0869e875f0124023804b009a189c32086f90d7e191c216807f09a60abc11a8bad0c1e346437141798d420a1c32081790d4e191c216807f09de012401380290056012c12c86bd09a6095c2668a17075e29ea353c1cd008e00a40258223046629da313c6270d4d1a863538049008e012c026862782ce189a320c6ab0de21bcc03f8641196d197624a859a8c93183c017c51f09f5008601780208c8f1b5c32386db18f21a82323c5fd169201fc35a84d30db20abc5d646418bfa2d2468986b88c7b0cbc619461d874e170a30ccbdd08d631da29ac27d1b3914ae0b281610c9101fe30e8658803b186423f801d0cba088c2e4859b1b7e334468d819d062e01fc29a81690a5518e623f85ea8c3b187431e81670da9187630e863902ce058433546398c8e18740238027004a00ac0268b59059a35846a9839f07e2072c4db81670dba1bb436382d5182517fe23f85fe8c3b0124023804d0c9218745ac8d6107c6190431c839f07aa3574328461d8c92059430e46478c8e059c36f46598dde059c32c499b9336048c50945ff87f617fa33fc485091a19fa48ac48d1b8d0c6e34f84090d450bbe18d82ee822b0454688453395a6) (ReplayFast.packedGroup 6 0x299233ac1e317f119c66088a1502462672337c47f084519b611e85748cd72e2c14d4669824a04ac4d246679342049c507465f8e961d6c399874d1a0a1d822d0c7170dfe33e438040939822024a024c049008d0e3638283930e1d02ce1c580b30cbe0e342d041e582c2059c33641d783ae079423d45458a8a0222332c46f1b1d198e696812b02522672266c2cb02bd0e2e266838b071e1e4218fc31f06110d4624783508cc3049c4ca447985c20b5c562447188e211e232fc0b30ffd19661ca8d1c8497091c1258a928c2b334c20d8b94816b0c9c553406b816a01ac30a809c8ca305044e5464d84421faa09bca3d026e294210cc1c9059208621cbc39713f204e452b45c78072016a2e0c5c10b8e04fc09d89ca861f0c3c59d831116510c3e18b830f165d191e4f88549135502ce1c9838f0ff902a605780b30152264a049c5bb012514a609c813d13dd12fe56f842715a912f62dd852888b312fc22c84bc8c833294602462d84360b7c574462794da04c452c4093938a04e4506407d80fa024a30acd53013d17c60a0813914210ff61fe83f30fa117960d0818c8b03160409585f08b93326c3a682790e3916062c0899a8b8f28fc09c89da8b8304d4099813113a116ee0998131026e27522d0c161100910de0dd84368b3b1c3c02e87148aeb15d43f981670dfd15d60b281610eb10d0659b89c106822c9a16dccf5025e1c9c2ba872d0e3e1c8416d871a8b23246411088528b1715741f145758df636bc391457187ee1ee208cc4f30376126408c8d508aa72ccc3c54541871e125c19883650b3a113a296c5e31b490ef61d383bd018114ae2788393065e12ec2f085b11b362d4a1bbc1d503c60dda0f7c23704ee07ba294c9d9027228f2284c13102722772282c7bb080e1f1a17ac86b080e21c2084c10911d21e12084c109021e1f1a177c2ef1b120bd2273cb6317710e2e1c9838b0f4d13363eb8797071a1e82263c9b1024e289a207c917081d0d6e1ad83f70806200a252cce519ce047a24dca430272277a207c40f1242257a1bdc28906f5121e51d8c99167d11b6395816710690f761ca839f04b3013c12c433f892a06dc11182a904f2037c21e8cb10bbe0cfa0ecc5fd070902f62458c27184101be05e81d900de0f72223c3f7088d119e0818cea88af134c22b85b707ee13bc1d283e708c6119c28485530c1d115e1fb8615088f2ee422383810a0e124469e83f7088e2ee41c08bcb0a0a141c2e084d10946211c45d88c500361fda223c49b123510f60db84950446362c68d44378b1634ba21ac1bb04fa1264110847f1a6218146784359854a09f405642bb84fa33fc69b420596ce024a056c4c7037613b423f8499044213dc30285fd0c1215bc2d6846d16e2164c53982051aa2348469b82bb05c602b41ac819918c910c628f84f8884713dc5c780c0823b19340b386e68007000c08e41ad800606b21f7c00316dd0cde0018336876b000c5c3405b8006016a0d2c19318be069427543a188be119421184f48737000c1938be4872f04fc5ef439187e630321b3c48b17690d8e20283ee84ff11f413f401b882e006a1adc4ff0a810cb6199839680130c7c00442bb8576327210bc4ed042d0c862768c66860f11d4190430589e231c2149c493180d09fe2498bd484cb125c1c84241846e09fa11fc4830b9108061708cf283ef0fdc5ab41f5854625d2047c291011d07be26885e483d704cc4e941cf826229720c7c2ed163905e61e2857681030d5c2a0881107ea205a030c231046607cc0e68080803f007c030408f85160a3c38e407f887a16841b2406980062d1c0d6404d813212c41638c2e8037000c2588303088e369c0c5801b01ca0f42025c3a7080a2eea024c1fd03f62a52023c9ed13ce07e44fb402b890606d410f81ce805328a409389b2804f004c00b811e804b117427b401d979a2dc45a64009878e03f400b8306800f309c68f400380fe001c02580690012112400186f90de6112c1ad86f68007000c012801d0d8a1b2403f868908fe1a8465b86050b5a35441c786c6804b01fc00e86a1004e19fc01286810cea19ec65b86050b5a36dc33e402580fe007401286970d16125c668838f0d21009635080250932007466882930d9e0e3c3724025804e01fc023804b04621a8401486f11a1a0a7c296400980061a8400480250d92009c34084350de1009600480030d42009436580270d0610d4379402780fe011c0258231086e121a012c5bb196d002603f8003003a1a6434b868b0d12125c2948675086e0a6c0f74003803a01fc001868b0da21264369848b0d4232dc11086050b5a12ec1c986cc800701fc0128697071a125c34c848b065a011c026801d067a0e6c03486a1000e00a4025800307e2002404786050b4616b41b284b705ee11240248d59031e1a5421d8a70801301a43508027005200ac025804d150228bc11e8aef02f200242738be908ad0026034807f00560074003804b16420d6c03f8007001200ac025804d031e0c1434a8a9b08762c620bcc02b0a1e2c8a001c069000601fc0128697071a125c34c848b0d42001c025808f0c0a16b425b844906b5023e2458cb4809301fc024400380fe009434b838d092e1a6424586a1008e013400e833d0736000c04f8027000e0024014802b0096063c182869504ca023c0f58363146e2a140bc8a9e83d7)) (q (ReplayFast.packedGroup 6 0x78c0ea81e106da04aa169c3c7078a0b6c1938b0319860ccc271822d0a0a0b4c16d832719862c0c19983c5078e138c11685050a36372c1ab833d025e0544095cb77025514165a5850d0ce9138e1068b7286e30dc41e8449b88fe13dc30286070b5a148425d842b092a20720fec495092620820fcca2d03f207f44f4413d8b76126c09e8650898f0fd459c44bd8bf605ea1b9c815104d0d6e1108352869f0d6c1a740b986e602e21adc35b0fb610343e3435b87f2100c3e84081810220441ad880884170684105447989e2353a23ac4850c810cfe240833e883f11fc6d240af8512325203fc49d00fd007e057801e87fb0fe430c4143968229bc0a18b1286a328240998a6e869f1c3438c83f70e1d0d2e526813f027627320a0c13d0282274a082c7070e1a1c3c1fa810485b7138c16d433582a20f420b9c17502e606c2191c4190a210bce20b817b078e0562178c4d30e95055e0ab83c502b90b9e6b88245168108164e08a3b1412081452e42db89b632e2102c2050bcd04ae6b8812a817302e46ca4247882e05ea122c245048e1eac1fb879e848f0fd41ff87d0848b1f6c3d084090f8d087e1238245148d07b629b82e683b715346b841cf8e762f9c39a414b9072087c43f412b8d362822092c47915660b645764123975a2ecc25c40eb818e056205ac0b50fb60ff43e240b58a0a0ff42b8409d813a02d40928a14816b04a404eca250242299a037c47d090611b200bc9c1024629ba009cc99002e004c09580bb016a027200bc09d01fe136c0378b5d0a2203ac00b8d230a860bca05ac0ff199e03aa04ec4db00de2d7400980b5013a01bc26d851108de11d45ae801300d6052c1a581cf177a348a0e7c57708aa167204ec06f09b62d74009814b16ea153404e86268297136c0378539002604ac05d8473046104ae009833500de136c5ae80b4823712d4310409388fe12043cc402788fe33bc678401389b601bc5ae801306a214440e78323183e162a009c06f09b6024c6d4809300de136c288802708ee11bc00981ed183e1454622814b0b020b6a049c02700de136c288847708de004c0f68b5d183e1454165809318521602049c06f09b61454150841e804f04ac1a8806f09b6144423b846f002607b45ae81cf098e0bac60f83d3004e024c08d81da804f131c0ac80271a4504ae1a8806f09b6144423b846f002607b428a8b5d039e131c1508c1f05961684049c2f102561932009c4db00de2d742888351039e024c5ba8b5d183e027c0098d22839f11d42378543069d024e26d806f16ba145460f83d305d6131c6e481cf0536024c34184bc8a872dd46ca41cf82b211540e744c781fe03ac00b8d22800f0cbc003412b898e04ac09485f11321131e4fa89cf098d14a60958129133d12d62948d2714a1107e16585a086a30d4403784db183e11cc5ba823086a3136c0378b5d09be0e6425a418d88da112c41d406f831a32fc037430787162c1c09f8a0084d72bd40fdc2d7162506360c6830709b601bc1938aa71b5e12b428989c304d6046a0c6c4db060e2dd40378d951b5e0d4426d830716ea36542568daf08e601bc118811b0a26308c13380110cc6063428b8a0915c607ec55243519782046a183c4df060d0d2629b8324860f2dd4239830700de136c25a811b178208c2183c4db19ea0c1c26d8350860f0c1c1a484db19ea0d462398b9909690d2626d841b064b270459b8681147508ee0f0867c83b715dc0e7c70d0e121c2c3838d43074a2e72082c7170e1a1c2431c870680df073c26d8b75064a0c9c6ca83e31b5e12b4082810306a20d244e18c4915ea28ec03781db047615d21a8c325064e0f8c26d8b751b2a36bc23981cf06a2107c2ae4351864a0c9c1f1810316ea36541b9854309b604140e78333095a0d5c335833d0b0207ac3168646864b11cc0e78b75064a0d4419a841f84660d3420f435196ea11cc118833589b61a62192c4e309b611cc67a8b750462073c1928615066a0b2c26d829b0d090cd6289815701fe0f8c19182f2864b073c183c41b09b633d45ba847304620c1c0e5851306460b2c1f18105064a0a74342432583960d4419a8325096919ae335829e8d3f18840b2864a8b93123c0f642db85b6172454346918d22172234ec2210b2f095c2cb469b8a92270234cc4df09691a5e10680a08d0b18b457482dd15690ebe38283af0e1d19ee33d8a690276291233dc135186d073e64c81ce896b2cdc57184b51685022e0f0808a8aef1a144f081391489073e34b8b7519be136c59b84db08aa15dc0e74677844229ca313c39909b615dc33d86270ced0276059838b0ce202740f5469789b636bc1cc845507162cda342c1330262275a0e7c1cf071919f61168bc10539073e0e78a6e8a130b8457a41eb8cfa14240f5445594760484537404988aa016a023c049008e1a145614667946a049c4dc437f936e04ec33342f18d2e26640958a1c85cf072c199832305e20b9c1bf4697824e04a44d446958396004c17846938926125c3d246698cd226bc0918a668d2309ec148828d1065168614f8bcf0a2e15dc2d082210d121a2e55e813d1495198633089c88d13023c39882870ec11a1e133829c8d0b080c54646838442145a340c127071519fe1918ce28cfb1424520467b946a0484535467985b22baa33bc7070e121c2c38785ff0e2d04de09b813d0262) (ReplayFast.packedGroup 6 0x2862082c8f1055225e207fc2010cf22ac2050c0a1027604e44fb40a194aa04fc4e940878806021a040c4d3055e08d422d4077810204140508076811700d401d817a81030414001895b127223c413a8977024a146c4bc80ff01160202082c105053601dc26d811080ef01dc1f0800307a6146c14f81e103ba3264616848715ea2a246b8823d0ebd034e432893f1a0a22fa03bc14301a601dc050c0031272256c27883a501422d6420c82cb10f605bc46789710556135c0c1842f0af6228a0a1c0d3000623c403b827512ee256c092c4f90bfa2dc469f881916b235ca082c0031995034e08280770006034c0a1893316b210645a282cb10ca244c45f83f505562c42069c10500ee000c0d384e919962d6420c8b45059605bc09281d512ce21cc464896301a60aac0c184d70c0615f45fa88a083ab13c41d283f510b606ae45d89290556060c21784d70af622620d3c10500ee000c5a5811102ca057c4118813100e2ffc5c780d282bf057c1fc8401123d057e40983f5100d04461658d6e820b000c088810502870594406410591da044403b800304ea057c27c86030bfa2dc408287f70286204c6a587cc82bf000c0b28822828708e45e683a51a7e35546358807103e2d2c2728c84822301dc0018111128a237c5ac88651a120aea088c0770006044426d8b4a82232d6413a811109f217f45e68b71025635543d388db03ea22ea095c8eb10e62fec46441118fca23e44438967125606ac086843681a709d427c40b982ce1eba059c15f04ce0562012cb5f05520fdc2238ccd0c1e0f9c28f802480ef146c0018077199602863eb8161103101de13a8003017201dc4a28da1126622fc04fc52518ad01de13a80030172027c03b87d712ee233c15784d31626151c163887a80ef09d400180b9013e01dc0a1409f813e034c0958111127220342fa87b2813f027c0508417011636845a0408b882e2d0404582a903be02ca05cc0031b8502ce05988c880ef13e42fe8bcd169201dc20b8ba70172055e464833910e502e61fb80b905b22b9203bc15700ee315c4644157874a07dc6aa84d31175050e4c18977128a259c45688d5055e115a095c0d301fe325c40940ff874a03fc08882bf055202e2088c8f1020b05943fd40ff92f2059441240d3990e208a059c0b30172077c46740b987ee02e2059c8f1011602e2054cdb911ad028604089471226368446f893306622d7c66683e6810302cc069808101420aa41d280a911b5034e05980d311d6247c03b84f909420e8430540d38142034c05c88f0816702cc4b440d3874a028405980b9124633345d840b98c1a183c22340b381420e9449680a9976e13e2050c0a107ee102449140a192f20fd4496407792d201dc4ad408b91e2022c47d409f9306251447c89671b3e0e9466683e708d6118c56e88d4812f245428e848508d9022e1fb88ea810f0fdc409408191d60ae4464407787fe247a030c2451669000e03082db010e000c1be8379013d000e043806100ee05b428d82db0102000c045854f197e33dc2588097013f19d414f4097866619fc1a08d5b1ae21e5a045cd5b02861c3c1aa8016810f018403b816d0a360b6c00183b7010e0f141e1829f072e078464c80b8810f018403b816d0a360b6c0408003053e07840f680d280ef136c16d808100c22d2c650806105b602041ab8003076e01dc1e2829f18b2078464c8577040901de1ab83b700ee05ec1e38a0914ba32b4537408180c2000c16d8417010212f404c822d03aa105c043829b028a09ca040c2db0102018404c822d02a2105c043c37707a1020603080031b920bca03bc267059e1444168406189b60b6c030800300ee0f14210823b1932020428984af0a6e028405940818d2e316433881eb020901de16d8061000601dc288823b19320d2203bc51b01022d046ad8d7680c3136c16d80610116000c64c832480c3000c16d806100ee083404b8b59010e072c088851b04d501de05b8053172a1a5404f406180060b6c030851b16b208b40f085371ace0a6a030c12f00060b6c1db8061015217ec64c8077078a02e203bcd6f00ed02a62a7815680ef01dc0af406185b6000c19e812f01fe0b1c14e81e1045208ac4e08a090152018207fc2db00060cf4097855d1b9614dc19180d9166e270450482e71ae215241ae83c31659034e5048b13138204fc1d78d710206034a059cc9901660dfc18340b38166199c1d740b994122cb459b835d040902060408b4080ef2ddc173400381fe0b6c1938cc3071209d403b816d0a36069c00183f101720e5c0954003834e0b6c1938cc300ee03fc13a8371064e330c0b6851b072e2c0c199820b017e0e24001412b84360f4c24d882710361fe4273400383fa146c10d83d30256009c339837300060b5c57b420b860612a41c341a785b60c9c661807701fe105c1b8815e80ef0b6c1938b0319860ccc03b851b082a14141168bcf053901de16d8327198602fc1058bc50712086c1e981a700ee2d2c150827518b20d4409541a785b60c9c661841701fe2c0c1998dc902b22dac1ba8675045905060a08a5b0272281a03bc20d06ea338403b412b83fa009c1b9882709ce206a07fc2db01fe00dc1cd81a7017e0c9c0018cc305a605b428d812b16ee28ec57a866d151104ae16d832719860b4c0b6851b078e0f14581833306ae0cf40978da7045a)))) (q (q (q (ReplayFast.packedGroup 6 0x7f6093853082bb01ac064804b02b603940a3815d0832146423b826c82bb0a6c08f806d0cc5056e025841902b3136c1e5406b809610640ac8b77013a19c414d806b059605720acc04b0832056c0ac82cb00d60a6c33441f780a209620f7c27b05222252025c167009507ae5d0845d0a59077e10d8458835b2a841b78a9c83430e9c1f9830481d708b45a380ea833319c413389b68297023453941258556127c6364105893a0be42d185d106d62fdc5cd40f589560852078c1b7037620a2056c55d0359027e25482ff08a6110a048c1bb054a19da044c2e905dd021613d8d38800b00140258089083612b4042822f0f0902163eb8771010a1f546af82cd0e82088441b8352810b12b46b080848113012c3dd87a10f8e10143ec87d708fe17ac3d840858e821f6415284348103178c69040659a4a0434078845d07d5012e0028081168a02240028081168a04bc04f804b12a21bac4ae893b195202144928973092e2ffc19884d505f216d42d983bd06c6168c2e885a907ae0d941328b9b0bee0f04259819901ea11e429d806503fe0242025c08108fe00145a28d6d09ee180c2fe8573179a052c056847f034202bc461804b117102b649880af118d027e0028b45059605bc1f880ad12ba24ec4928bff0b6615cc04f40ad800a0b2c0b783f1168a11fc6b684f5015a068430185fd0ae62f3405788c717fe22e2081c25718d103c627b85fd179a04341f583e908d6132c1314081800a361c078895111e625dc452895d074e08dc08688d109b20494082841b1ac23374150808081e3361c27c86030ae603c444888af015e2372078c0051b0e03c425782cd09f217f45e685191ac20a6c1f88af903de077a078c4f90bfa2dc45e6810301e204340f58d1683df117423f893716a2256a0efc4f90bfa2f340a586030ae6068416b8240834324bc49884231221052e44e8d691135041604281a081e30414081810d01e2098c435846b07d9040e4388bfb118d03c60dd8bfb04c6043446340ad913a227c0258896810302b444886a90d4a22940408840815b02b4479887d0d3a2342056c47f0afe17f45b880ad109633e445740ad889a331c438408582062542040c2a50159001600287d903fa0016040897b000a20e4246895301e2229c4af83a7186217f45e680c1124e052c0428978829711a446984d9042d02164bd8839091a30c43028565052e0214244896e800b02044538005091e03c40e2808112a6257c46984d9074e25ec14a897908fe052c10b8b8908c10016040800512be241c4a9897b074e25e4240851b131e2cfc62d85fd179a229c5f683b9042e234a0d0c95112ba3404492409f914a2344057893a8103027c4a8889d125e252404088c2813f027c416851b053e2c020bec1a11a39027e6b6809f03be146c07881ef058e05f204fc9770a46256c04f88ce82fb077c6b6849502fa0d34207841d0a022c5430782af0a3e33c4468417d82fa2c4c15788c683df08a40f7840717a625dc46888a5047a21f20f7c22904be256a0bec40717a607da03fc2f900fd04962798daa820b08dc11c888a81e30414078897b12f211fc47a82850542234c11c817d045503c608282a101e223c447288f3092a13440928baa81e3041415080f10402253c0f788a284030a1408282a1041a08ea092c60f0a3e15fc44841059b0a146c14d8afb020a0494459897a824b04944a988f5127a234c4b783a309b208e41904125824a23946bc88c2824b12540ef847f181e101c0928d79118d052e4bd866f124d040e4ae8405124903ae08a80d4800b03ac002841b00261f5c044c94f1246256c4bb80c1052216dc3038c0512d500160028200810b086c5d3814a800b03ac20e847316ea082c044851b0666115400b8467020600145c180850a89022628d801708aa02240818d3484bf21c444f88c7047b08841bd4229892a3222105c229041508ce083839c845303ac65f814f0a3635c409482058a9e34a20edc5b70c0e33c2075c0eb0026253c3eb8d5316ea11cc118895b03b623c4165851509d203fa0edc9770522354c43d82a50376043413081db16fe101449141db9aa621ec5a282bb11e103ae07581db0f7602d43e3820507a61f6c268821b0fae12542ac86130c2215bc2d483bf01b6056c0ac8b6b054202343a08a7308d630ca102c20b03b703ac28d81db16ea11cc118845516ee2daa0edc0eb040a103c5ba847303b608c41a68232840b146c5a041db8a36153465f8d7081d7080407582010a362d045ba8cbf0a36076c20781291a522b8c13a868704ce08a2075c51b168208142078455013203aa105c7db0f76041c3eb8495073a1f1a102cb4115c60814105412982522c02114c34d04520816110820484772eb464784d1118508ae27b85fd16922dc412f88f511e2323c45742298fae253c4bc820b11e2256c5b6887a841b11fc61f417d92be043447a405780ae265a05fc429137501f605f817c80bf017c03e420b8a4625e2102c2f510fd08063ec81fd8fb61eec3e38d7f0f6107de31e890481e325744a888f311a2043407841f595be109456d4129825228ea0f6cb0d08522c1a0f5c3a71b3224ba0efc4d109a6230a0eec1670f25075624a839c834f2bfc2148afc8287050c21284271661050e59a8429167904e659f84251681049e2ae8c2c824b238c47a4111936e198410189a7024e) (ReplayFast.packedGroup 6 0x354c004820b168a00140b387470ef208842cb865e801305b4150841b095a2d64105808b00920ccc196808901220bdc18080150012123c23d81c707de000c6918bf1005609dc42188ab111e097c454402b891e11ec0d9825d0b0e17440158d2b0442221444184931a8d00ae55d81d303ae1772004cb59083612b42888049065a022400a8195012209044be808b02da0a8410584f3168a08b441e806f00d606dc13c8009053a020404f84e900b606c460a81771196212412c802a813f09e406b408189ca035a004c41b16b212b41968089168a002414c80d680d720ac41d8831031a020200ac09116b2106c2568049065a02241208333168a005405280cf107a027c07e829900d6035e55e84251571027e5ac84ad00920ccc067883d08360cb4045809f00b60f2a067c48f038611ea04fc4ad16b2012419980a504162d6420d84ad065a0224120809f097d029611681d30cea075c660409f8a2209040fa800309ca13a455d817315c209e41a385c90319024620d804902da0cd46304089986a2f14181809f0312171c0718a388093106c04584ad0a2205b41508b59076e082c5a28357025e02240678091186a2f1464284e5079e05440a380e319d2091c024820317e602940ae883d14c62b2c56889ed061a0b9410b4091811215444be80910482035c0a58119110a2144441849314f9052e1c4839303f2240a08cc1bb0932046425d832b0bbe0e1c2b4814a819f106c256808902da0a845ac820b168a0c0c17e809101ae033c5818241031e07e40dd896511960a4c4b0424191a221f44b9825f12d907e64be8551031e06ec13088b512120a4c485418f848221440c7888281af07e4110887d110a09044288883065e112c21940cf968a2d6420d84ad06060244044820b025e035c1db8d151442000c1e38abb149e09ec13b80ce8123024449a408b806a00ec0458c6117b109861c9832f0231096624c85610ace15a42eb85e914e60cbc6a8808d116a0e242ab4255891e11ea105c25502ce0962040c4d704422f6c1058ba108be020212ccb4504b21e3212fccd50b2a09fa12ccd5f059a2d143a681cf02061d9212acb45002e1e345a2841b115e22446a981031095092e1f988ea848321441c98886847f043c1fc8b7f07fa16dc30385f8847b16b46a881ce8477322c534413393d604cc530422f845a2b8a115c161015f1fcc38787f51032206c2aa86030ae602bc075422997c213da00fc4950552007c2cd40078916001a10fc0050e1d085e17d8ca2842b005c3f34211969e0f22106c28d050e023c3b0420b893e060c5d1420584720fe40878b5516ca17f42c484f50b6e11745ee420396060ca418e8d588403106400240eb81d6202c0b087b0803f0cfc00f419b88fe0e1207cc27d17fe36f42dc845f17c62df2075c0170f61007e24a848304f206dc075822318a608fc17184bb03360c5c07c801e83ff147c67841dd83ba24020e7c73f0e6e03fc3a481cf0e8107f61ea84c681ff07f437e81ff1abe1ce43a084190e8a0e3c67d87430e6a1cdc151873f07ea2c241ca8193152e1d1c63e80ff0bc210ec20f41ff8e7e1d0437e820103fe0fd439c82a108321cdc39a823909e61d143a38c7d04fa11fc2f08cf11872147430183e508ca31ac3a18c850892139425b83890285080620c85bd0e8107fe39f82a10e6e1cd411c87450e8e09f423f8cf10a3a17f42358bcd16a21cea078c78f05461dea04bc0f10472025a04ec2f90139024646088e1054613c447f88c110ce23844a1832f090208842ec402d86b200b404841fd8e8e1cf439b873517fa1cfa0fcc8750442259a03fc4d500fd07be0f784110ed9042e08584fc803b09f400e41f7855e1de20f7c2c5191d05d660080dc803b00740ec417198ae1dda0a2cbc10a2d04a61548764823f1bfc145871682032eac5e384d30ee9029e1558c6c80bf029c02f402584fa0092036c49900d903ae13c843c819b2ebc60b85da81671204295409d880a0ef2036c2a5172101ae655882e809703ec6464047961610a45874029827e04d44f040038006004a00bc017005201ac02580d700ee04a200bc06b009600a406b8d710052012c04e8017028a0f2a00bc04b00d6027400b802903ee041c03d8255027235b403680eb1b92153c05980e3023e084402380cd108103ae0358101025100a604e80eb002e07dc2d58b8500d60a7c01441018202005a075c0eb013a005c5c2806b1ae103ae04e814f00d605c410281c501d505c604e8017170a01ac14d8128813b005c035810108a9005e04e8171053e07840358d71013a05c414f81e100d6032400b409d80d6027409440eb9b4609b204ec171013a0324075409d80d6027458040eb81d60714138417180d632e2014c529005105ae0fc8ac7151e080c4f840bf817e26f20aec17502e1056e125821f14a505661708ab680d701ac28d411f82d60ed2036c06d023d04b60cf83da823f0f2c072811e819b211442f82350199016e1f083df00b50126229804881c3023c5f740cd819a04b4649409d851207ba035c04b00d62d1414d816d0832035c070809c81ff0fd42a040e1828e056206bc0d901ae3264070406b80962d6420c806b020e03240ad80e3028e051428c815d00ee07f42a784dd01fd07f614f847708de19840fe81ff197603fa0ffc9bf0a6e050c3338d8d06be2474488854b11f9)) (q (ReplayFast.packedGroup 6 0x29c0e78751013205ec17b8441030201343c340a38146003204fc095001a344c04f81cf0ed2006c3ba80a388961dca04fc495001a112404a82b31a2604046428768812b02540e682c300b9025604a8037188e184c2d68223090601c420984950ee2134c68381cd041a303c3b040958906025404f876504f206dc50583310edd027e2418223092a23bc309860f0b5a160c03885630f09025616381cd053e30aa048c7751a0e1d72006c483044612e42f085df0b622d24689800d007b17cc3b7400d807a120c11184b90bbe2d2468985e31742003424a8091056a00dc04a80978eda365c3b740958ed2006c3b28775009a133c21f4091807a120c11184b90bbe2d2468985e10a3e048c5dc8bc709a213ec3ec8403012200dc3b4801b0ee900f62418223097202542ef8b49039e0acc6be8601030215a424a81b5040e131427784c109920d84689803d020102562ef8b49039e35f42688090807b2f143b440218f8202543c087c304fa00f4010876c812b02543e04067895a2f0a01ec47f03b1008615182390f861f142bc8b7117f6169c5be80ff00ce06cc23281bf095e025c0cd8609007a164c3df82e309ae086c1278251030204c410982cd004100f601e809784ae1d5201ec4390c12164c30285ad03e61f0c23f863f0c860b8c1128227012e06040c284450ab6157c22487bd059a12dc23a80370626058c01e40978f86093c12684c3018a04c40798021022600242e1879c812b1d543e1809115e6183a048cd130ed9022e081877a810f321412240838106021c4ad408387ee1034057407b82ca00da034c02b10950176111822e800312041c98d510bc216c41108499065e02cc5f583eb02ca06e40de83a907560002022c52312d20fcc4ac400d892a0032021c27d03fd010605c80ea806f010438b80350e3200dc2fe8b4918ae1c02020c035069d00e661581ce806f047c27c4035823e008638a803900421bec38b8c250c0a16b401a850f015e123411180710e0e00dc3844035815e1c5c01086fb091a00d466e84150e1a0fc438580bd09ee1c1430286030bfa181c2b285a5179a14842ea846b0e1236ec5b482eb0712072c38a807b0446074201ac707015e008437d87170e2a088c24b838f004d008638b86ff0e2a32dc301857d0ae618142d6847f015e01040e6861b0c3e1c04081823504ae32bc0e78243179e0fc402180350e0e0084621403587e21c5c66b834d0e1a00d4385402181ee3694038819d0632089c0418021191a1364129404380821bfc38b87150206073c5e783f10592095c65b86030ae608d412186070a4211fc0578043075a0f54385816d0e1a170c3834043815e1c5c621842b0e0e0d341c640418e061c5c02081cf095e1bfc14d871508fe33c430286030bfa18242cc857316e2164c38082a304ae32bc5be82e302ee11ac10d81e703d201ec0d48705071a0d12020c7030e2e186c30f83590e2900e605787150072004c385870907aa2cfa01cc715015e01741f88b4b0e0e1c5c38a847f0e1217ac3864037815e017401b80410e0613cc11c8717089e3594301870b00721c4c55f870c808301045e781ce808312b415580410e261c5c23f844f0b96181437d85ad17860e346a8404184be1c42005c00b0159006e005801a807f002c034403b80160cda01acc19100200dc26c80348073321418184e5079100de05781670e01002e005801703ca002a01accb7046a0682006c0df0bbe1972005c6570c5e194c005865b1a26183c28f8cb70c55002e32985d30c9e022c00581cf04420034318827d06b618ba006c03f0086002c1188035006e0034165850f0235003601f864b0ba6193c01d8035006e01141a586211abe133420c863b073e19141c782f9159d002e01c8035095e0864006800b006a00dc02081170c421704287813c8117022c3118cf50d3d022e01f804303e608845544041808200fc01a8037008601142528d62810311fc6d8861d0bc20b7c038c497190501ae1fa8bb080b7137c6424049843a1cba00ac221039d00265a2800900b62d640b682a100d6005402488b0802b01ac02d816d054212b45ac8009168a020403880910116213413e801510f60d0c427409181a6237a045cb450012016c5ac841b095a01ac04080710146180c1d288ed1a0a23c41a188d9065a02243c4889318d50206475806f10e501c60358b4500b62d64004888111ee01be13e8d6a80d72d1420d84ad00b623b40b68b590012221c47c88d5037608e44bf8977128a259c1d282a100d60ccc174890d05da01bc2128b2480df14bc60e84d7089233b2035c88700d626040448303012a0e1a035c49f09ae060c0388c6b05ee15b4104405b80122d146af82cd00b6221c47c88d512ae25144bf84f3047213641d1842d0bde161466d88ac80b7106c0048b4500b622c447388df11e223dc26c824b07aa028c61d86030c0e23642d4852106662e4c5b482f7071236ca02dcd5f059a0024069805b10da2314682895480b7357c166800905423594024c8470502223200ac2391102121428e8049012d002620d84ad0416002423f827d002a358428c82a100b621144388239187204343a0405b883612b46b0820b001200ac00ac221002901260d9833304a900ae0b381ce802b09f423f82a509ee06ec24c84f30c0a17f42b785ad16e229cc6a88d49011a0e241c140098836) (ReplayFast.packedGroup 6 0x1ce14e80a504fa00d403d807315f101ee040851b0542029403d827d039e023c6408000811f2f8c304808e814b00d406a80d3014a1e3a06ac77d01aa00dc3c685530f0503563be80d30f1e1e343c5847f071e1dfc2ff844f004218145ac823c81a71e343bf85270a6503460dd82bd0946140a067cccb015d03362f680c08133026409940c9949e04ec5614023804630a413940c5853e1a2458040c3865e076c1f640779602002e03b800a80eb0fe44bc403182be02bc4ad840b1245008e0e480748017008c06d8d4d0272105c00584eb079a0c741ee400b80162b8c27085088047005c52e80e301ca008c57a80d503f629741db8155028e08440614023967e03ec52e80e3076e17140d18c2d035e2a245528ae31686008c01880b1025a04e40aa8d2881872cfc5378a3b01862c9c1d8831503e102f64438873090a0e42006c00d0e6102e60cf8450816705346e240ad8f2200cc3d340ab883200fa053c0c30a7e034203dc2cd00f50296004803e813f027c16e82d702b1028e1cb8c290cf50256097803f812a00fc02e409d89aa0272025cd55009502063488080814312bc5d2409f95ce0b5416c8aaa813304fc09a89d8812f1e5401987cc80870fec021409582c20172043c77302ce2332040c29d1601007614d801c80e703c41578128805300a411d404b88fe0cc424b83f5083e0e3c03880c106d20d94215819f01560c440254055802e0002028c66503ce0714138851905960a845e780c9032e021c0bf803700a2015403980808123179403e408f984a33c439740018ec21d7c01a875700021d8c1fb82f1063500063a9803500021d543af87610bfe1d440048574803b14d45804001806a00043a8875707ea1d7c3b0847f0bd61d4a000c009006e1d5c047874f0ec21d7c24086250c5200743a68cd7039e00d41fc8000811f1d5c0b682a10ec2002401b808f0e9a043c048834d006a073c102874a81231c74141875a811f1054004805b0eba1d840338cd7011e0a7c00a822d039e1d2c0cb8183151502363cc80330fc901261168ae3002b073c00a8048811309f41d940878332198a02dc30300b60f22032c29100c901f6050807d006e04443f7407d82b62a540ad8a5504922baa01fc1650069002e005803f00fa0d34662408181ce0502036c0af02c200d2030c035045600f600b8035806a1e1401e81cf0eb208dc3ec8d870fae11fc1528228807b00d46c387590f0a1f5c3ec803d00c233c42fe8b71054e04246484061815e2d6410f40358fb21dc401a872900c21eec10f875902ea2d82030c7c70fb200d4394875916c218242c986030ee208d441680eb0fae13b41d28c6b0faa01843ed84a71ace00dc11182ad1a89018601a8729001a1f5a01ac035007b1f6c3eb803d0fb100d63b887d70fb200d415082c9039e33e43ac40358ee21d6412b87d90eb207143b887d702060a2c65b81cf0c0618242578bcf0ae615f42c98201195e00d40bb80dd055a1eec1718cd7043600cc63d82130f2e0d54238818680bb02bc0b38036808307b40a78142807b007c3ac403380660104017805d007a183c2d8851f1836360c3e7405d807a1ed45df87ae808300f43f487b716f21f7a019c03d00660cf402087b507321f6402e83d30b5e1f3a02ec7d900f62cc41ea87c30832050a020c03d00660cf41cc805d0f6201ec02083f501022cd420c87ac80bb2de460d85fd179a1f4c6aa87c8807b1ea401e833d07320174019806080bb00cc02e87a106ce03fc5ac807a80bb00f4019833d07321e843ce8b3500870fcc3cf403d87e21e7c06687ab18321e7420c807b0f4100ce19e838a803f32dc2fe851f1692007a017c01f1a2600bc3b280430ef100be689801f0b6200bc01e8768805f344c00f851f092a00bc080874b196e07da017c02f039e344c04b8495003601b2017cd13012e003438f849505660884080802f0ed212a46428bc30ee611243b3853d0ed500be2628d1308121dba00fcd13092a13fc2f0802f012e007c0e782b30442131408084590892021a00fcd13003e025c006871f038a00bc2f0859f092a00cc267877500ba01b601b8d0f0edd017624a82c700361dbc3b4833108120d941b482f7011a30f407a844903bd00ce24a8bab0a0231fc3b784090ed20d345d3821b012612ea00fc033012215ac68984950252007c687803700ba1d945e2801b030201b40e7402f805e344c24a81290a0e1dbc1fb877080bb125408040339a26007c0198d1308121da2019c129177100be0178495006e343c00f402f9a26125400f85590eda0e24689801f0b9a00bc6be8cb3039e1da400d8099009a1dd46da8246805f344c1c484cf0eea00bc3b4838f0ee100be20b83030036342c044401f9a261dba006c00d0c1e027a006c02f001a1f0c04a8033001a087c6d686130c1e15942d6858300ba195400f878c80bb073427f805d0f9e00cc01b8495058e0724119827280bb146c02e409f801a024204ac00d0b1e2d24048cd13012d00ce00680330f8619240f7403398160ad4268828f1af500360198c09006600dc0068483051e300a006c033006e00342248091190a05943ea4091812a0242019c095001a11240198c8501231da4683875080670244019800d0896025420b87a28067027c30b85930c2616b430785830aca1744019801f001a112c24a8ba9071215bc04a80a31a0e))) (q (q (ReplayFast.packedGroup 6 0x540f0855d01b2078c008816f01ce049c5c0807c802333dc285826900f2004426e80cb0121005600781f3189e08b2007c00704420014012800f002a143c0644015801e009409781f3026e12d46698c2919ba099c34580510029003e002800f09b607d4030400f800a143c012812f03e605e400780990676039c0b6806100ae327a007c00f02da008a007c0ed01de013c0074025804a00fc01e8009000e00a602a801708fe32dc30285ad00e2040c3b4402580ba0b2c0028007004a13a4001809e804b00f4165800900360aac56081670f521f3c1fa8ac508321f0c1ea87b48037059c3bc4005800a0b2c02e8165000a0b2c03640198592028200ac0e10d11001e63980cf002e1ecc01f800700320184014801512d2010c154802d09f221cc2fe8b4916e233f45e38089123e0e0400d8044802b00640308029004a0114003825b00ca0052012c3a500c200a4003801909da010c01284f90c0617f45e68b7100d624b4018801b01521f82018c019004a096c4448085002900a6004801900c2010c27c85fd179a00a402388c88053006402184f90bfa2dc45e68009000e096c6b28d6b0052354c5ac83f1129603e448c402980c204ac6aa885a800f00640218007007e005c00c806109f217f45e680090f9a0e9403587a6800f001c08380950032018427c85fd179a2d240188029009600dc030804b042a005c0b8404b80ea08541fb8156805300a46888074805334440144047874a01ac45d403180c2025400c87fb11d623ec1d2806b18de0fdc03788db11ce006c0184029812a00a441240378fe21314412403180d2131447d4007806e011c04a801900c2001c3fd84f90bfa2f346648c75101e00c466b8074800f006400383a500c2012c27c85fd179a31d40358d1f07e20fdc1958bcf121e24b45d38bd1009a0d340be404b8032018427c85fd179a332463a88e707ee2d6447d40478032018401b83a50096011c1d2801900c213e42fe8bcd18ea01ac1f880590a3601dc0224059803213b400482cb10b605bc0d5404b803200dc003809500c21fec3f8880109f231542fe856b179a332463a880f07e200c403a84ad1786016c3fb87ed024a207a023c4f90bfa2f3463a806b07ee236c00488fa806f01840b387cc80532d2462b87f6803325dc0b387e4800b006403d8513095a124462e804b15c615741168cbb00fe26b402c80bb00c60734014812f000a011c05f80370102005c02f4081871e0b540b380270f8500a602e80a301d200a2031cc5d129e21b402380630562203a03fcc5d00962b8c2ae805300f60f8a025c01900f6144c2568c5d0b22006403d804b129e018c0b2880e80c7005c3e0404b803201ec62e822110de21ac346868f08fe010c4348c4b19e2167c2df85e1009617f202cc0b71359006604d808f0106020403d8c5d0a2a2fa40d2801900b2060c5518a9907b20f541dd82c1056e292402e80c70292054c50d8a5f13d204840314059811e006417c8513095a22f417b809b18ba2fa40d280590106020424888b704420f545ad85ce8033026c62e8be9034a01640478083010201ec28984ad0a2a01fc00c8a9d1656060c1ea88b680333174040807b0a2612b400c407f87e20e3c03f844b010e060c0d64059813631745f481a5011e020c040807b0a2612b400c80a505f22cac54e83d5030622fa00ccbe916f60c2c184801900b2014c0c8816a81372fa403d8513095a0c7c00983d3011e020462e809b014a0be4582809d1a75029645d82ab18c5026e2398192811f144c2568be900f6023c009808318ba026c37a831f023a2dd42398d9504620c3c57180b105b205a405c8b168137137c047c09b0106020462e8be9011e2b8c0298bd68137020c0408c5d17d213ac047812715c5023e110894105b20f54587408380f600f46c840818a2612b462e8be90102020c43c8857011e17dc2e685b1018221c2047c44b10ed020e040851507e231745f48083011e01fc22588830bfe2182047c8850bfe218a03fc38f00fe07ac2fb408398ba020c03480810a2612b45f48859107e135442e82370b1a068442a408380f6364400b81448103144c2568c5d10f6216c05e888080972f34025407b81561452007c00f013501d6041896900ea2092039c043160101be02183f7086200943078b9e80c7018c053404385160a440004037940a10a4501402188fe11f43ee401d803a146c01b80a5008600840378b59039e1f9411087790b2e0002037c0371811010e01b8c090fca00243d48035071e1f3c0fe87b4803b00740524037802a00d2016c27d01a217f427c4015806e0054052851b0039005601f806f001211fc00a80a504fa33c430285fd0ade16b45e68043039e088401680710c6d010e2d685a30012070416684af16b206a4010832b008617543cf8497071e107c0828365089231043e5406f814a09f467886050bfa181c2d185ad179a148401f8009015a00cc04b86330c6a012a01bc777014a01cc05282a3047201ec01b827d00121e9c3e6806f039e2d6401080c10c3a16e422f8c5080f7029413e823f0f9901ce3f380250f990056039803500f60a74052827d002a02045ac803e8103029413e829d00e600d40108165006e0024040801315fe0f543928223157619640d34015839e00541168d32810301cc052803504fa059401b80090e5e1e9c246861d0f99) (ReplayFast.packedGroup 4 0x17f43e287d1179a030c3cd80b5069a32f419887aa80270014062400d8012007400187e9001a07143e18273020e07543e7400b803a00146278c2b0091002601f80050012002c01a40098012001403940118002007c045400980121f3c3f4803507ee0014017860f0b621ed46aa803f1682105c3d44005800a0072004c0030039001628d800380060b240028011053d000e0048003005500260098009000608ac0e740138006073c003801302ce005401e80af002e16dc303844e802f000c0e7810b10ad005600188708027000c0e7816710f900460088067000a07140038275000600fc00b803d039e12bc5e781a9022a2d6401d826f020e053405980190302062c10d8693002633c401385fd071e2f343cf8cc90f39004e3e187a90f9e03343f14011800a09d404a801100ba001c00480171aae00f404b808d015a024c019861d03b9004600184af039e003e00b803e800b000c01f80170071000e03081f3001e08b40088005038a001c137850f0a1a008c00182708023003c10d81f30022002401e8015000e10640098cbb008200a401e82ab0035005600781f30022002465d803d059608b400381c504da000e00181428023003c0f980050aba33dc008850f01ce0052011c053045a32ec5e18b02802b050402e4011801e07cc0028cf7045a)) (q (ReplayFast.packedGroup 2 0x73c3f4802f0442184c2d68009091e002c3f18b890f52008403880348017007400187e9007e000416381cf041e1f72004c01d00061fa401786130b5a00fc00082c7039e088424c80930f3212ec1c9803480030074001800d000200440e74001801609d4006803f001200740018d11020e004c0008cf1003e) (ReplayFast.packedGroup 1 0x1e001c00e8003007e000416381cf002200740018005007e00041638049038a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16813 : (runProg 6 (evenMask 217) (s16813,get4 s16813 0) p16813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u110 := (R (R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112) u126 126)
  have good : Claims4 f s16813 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4998 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,(R (R Z7023 u46 46) u110 110),Z1143,Z1143⟩,Z2410,Z3875⟩,⟨⟨Z251,(R (R Z5299 u114 114) u120 120),Z251,Z251⟩,⟨Z1507,Z7540,Z1507,Z1507⟩,(R u53 Z2756 53),(R Z4174 u120 120)⟩,⟨⟨(R u68 Z586 68),(R Z5673 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1802,(R (R (R Z7765 u46 46) u64 64) u110 110),Z1802,Z1802⟩,(R Z3232 u64 64),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z917,(R (R Z5864 u120 120) u126 126),Z917,Z917⟩,Z2025,Z3589,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5050,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z7114 u46 46) u110 110),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R Z2451 u109 109) u112 112),(R Z3976 u78 78)⟩,⟨⟨Z332,(R (R (R Z5393 u90 90) u109 109) u120 120),Z332,Z332⟩,⟨Z1553,(R Z7622 u64 64),Z1553,Z1553⟩,(R u53 Z2820 53),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u16 Z653 16),(R Z5731 u109 109),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u68 Z1857 68),Z7806,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3337,(R Z4754 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6760 u46 46) u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2082 u112 112) u120 120),Z3683,(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5201 u90 90) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1310 u58 58),(R (R Z7184 u46 46) u110 110),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2639,(R Z4014 u78 78)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1570,Z7655,Z1570,Z1570⟩,(R u57 Z2920 57),(R Z4406 u120 120)⟩,⟨⟨(R u16 Z714 16),(R (R Z5779 u106 106) u120 120),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1937,(R (R (R Z7850 u46 46) u64 64) u110 110),Z1937,Z1937⟩,Z3413,(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2215,Z3762,(R (R Z4872 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5271 u106 106) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1471,Z7334,Z1471,Z1471⟩,(R u53 Z2726 53),(R Z4062 u91 91)⟩,⟨⟨Z523,(R (R Z5549 u106 106) u126 126),Z523,Z523⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z7683 u46 46) u110 110),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u124 (R u122 Z3093 122) 124),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,Z1992,Z3527,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨Z1116,(R Z6931 u64 64),Z1116,Z1116⟩,(R u124 Z2278 124),Z3827,(R (R Z4894 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5011,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R (R (R Z7033 u46 46) u64 64) u110 110),Z1155,Z1155⟩,Z2415,Z3879⟩,⟨⟨(R Z276 u78 78),(R Z5309 u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1512 32),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u53 Z2760 53),Z4206⟩,⟨⟨Z602,(R (R Z5696 u114 114) u126 126),Z602,Z602⟩,⟨Z1816,Z7784,Z1816,Z1816⟩,Z3237,(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z947,Z6379,Z947,Z947⟩,Z2030,Z3595,(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5069 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1209,(R Z7136 u64 64),Z1209,Z1209⟩,(R u16 Z2472 16),(R (R Z3987 u78 78) u90 90)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z5406 u90 90) u114 114) u126 126),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u32 Z1557 32),(R Z7632 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2844 117),(R (R Z4287 u90 90) u112 112)⟩,⟨⟨(R u16 Z664 16),(R Z5743 u120 120),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u68 Z1863 68),(R Z7822 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3352,(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R u68 Z1010 68),Z6819,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u57 Z2100 57),Z3719,(R (R Z4857 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5220 u91 91) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1349,(R Z7226 u64 64),Z1349,Z1349⟩,Z2666,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1594,Z7661,Z1594,Z1594⟩,(R u57 Z2927 57),(R Z4498 u120 120)⟩,⟨⟨Z744,(R (R Z5789 u109 109) u112 112),Z744,Z744⟩,Z1966,Z3425,(R Z4783 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z6897 u46 46) u110 110),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2236 u105 105) u123 123),Z3782,(R (R (R Z4877 u78 78) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z5277 u109 109),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1481,(R Z7369 u64 64),Z1481,Z1481⟩,(R u53 Z2732 53),(R Z4090 u109 109)⟩,⟨⟨Z541,(R (R Z5559 u109 109) u112 112),Z541,Z541⟩,⟨(R u65 Z1692 65),(R Z7696 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 Z3097 124),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z5834 u109 109) u120 120),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,Z2001,Z3536,(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z1124,(R Z6970 u64 64),Z1124,Z1124⟩,(R Z2318 u46 46),Z3832,(R (R Z4903 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5029 u109 109) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z7050,Z1176,Z1176⟩,Z2420,Z3883⟩,⟨⟨Z302,(R (R Z5333 u90 90) u112 112),Z302,Z302⟩,⟨(R u32 Z1516 32),Z7582,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2806,(R Z4226 u112 112)⟩,⟨⟨Z620,(R (R Z5710 u106 106) u112 112),Z620,Z620⟩,⟨(R u4 Z1828 4),(R (R Z7791 u46 46) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z3258 u123 123) u125 125),(R (R Z4745 u78 78) u114 114)⟩,⟨⟨(R Z967 u91 91),Z6713,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2040,Z3617,(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5100 u91 91) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z7148 u46 46) u110 110),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2576,(R Z3996 u78 78)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z5427 u91 91) u120 120),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u32 Z1561 32),(R (R Z7639 u46 46) u110 110),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u117 Z2848 117),(R Z4314 u91 91)⟩,⟨⟨(R u16 Z706 16),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u53 Z1885 53),(R (R Z7833 u46 46) u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3372,(R (R Z4766 u78 78) u126 126)⟩,⟨⟨Z1018,Z6845,Z1018,Z1018⟩,Z2151,Z3735,(R (R (R Z4861 u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5256 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1364,Z7235,Z1364,Z1364⟩,(R Z2691 u60 60),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨Z462,(R (R (R Z5492 u91 91) u112 112) u126 126),Z462,Z462⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7669 u46 46) u110 110),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u57 Z3011 57),(R Z4538 u120 120)⟩,⟨⟨Z748,(R (R Z5800 u112 112) u126 126),Z748,Z748⟩,(R Z1974 u110 110),Z3456,(R (R Z4788 u78 78) u90 90)⟩,⟨⟨Z1100,Z6908,Z1100,Z1100⟩,(R (R Z2241 u105 105) u123 123),Z3789,(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5285 u109 109) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7495,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u117 Z2740 117),(R Z4114 u126 126)⟩,⟨⟨(R u4 Z548 4),(R (R Z5568 u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z7708 u46 46) u110 110),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R Z5843 u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2010,Z3543,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨Z1128,(R Z6981 u64 64),Z1128,Z1128⟩,Z2401,Z3840,(R Z4933 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5038 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,(R (R Z7103 u46 46) u110 110),Z1181,Z1181⟩,Z2446,Z3899⟩,⟨⟨Z327,(R (R Z5369 u90 90) u120 120),Z327,Z327⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z7604 u64 64),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R u53 Z2810 53),(R Z4246 u126 126)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5721 u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u4 Z1838 4),Z7797,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R Z3263 u123 123) u125 125),(R Z4750 u78 78)⟩,⟨⟨(R u4 Z980 4),Z6736,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2077 u112 112) u120 120),Z3675,(R (R Z4847 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5177 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z7167 u46 46) u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2613,(R Z4006 u78 78)⟩,⟨⟨(R u68 Z367 68),(R (R Z5457 u91 91) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1566,Z7647,Z1566,Z1566⟩,(R Z2881 u64 64),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u16 Z710 16),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u117 Z1909 117),(R Z7841 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3384,(R Z4773 u78 78)⟩,⟨⟨(R u53 Z1036 53),(R (R Z6870 u46 46) u110 110),(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2195,Z3741,(R (R Z4868 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5263,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z7282 u64 64),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,(R u53 Z2721 53),(R Z4046 u78 78)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5528 u120 120),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z7677 u64 64),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R u57 Z3015 57),(R (R Z4574 u106 106) u120 120)⟩,⟨⟨(R Z753 u80 80),(R Z5813 u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,Z1981,Z3491,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨⟨Z1108,Z6920,Z1108,Z1108⟩,Z2249,Z3803,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5293 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1502 32),(R Z7511 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u117 Z2751 117),(R Z4130 u91 91)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z5582 u120 120) u126 126),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1782,(R (R Z7737 u46 46) u110 110),Z1782,Z1782⟩,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z882,(R (R Z5849 u112 112) u120 120),Z882,Z882⟩,Z2018,Z3572,(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨Z1134,(R Z7008 u64 64),Z1134,Z1134⟩,Z2405,Z3866,(R (R Z4964 u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5004 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R Z7026 u64 64),Z1146,Z1146⟩,Z2411,Z3876⟩,⟨⟨Z254,(R (R Z5301 u114 114) u126 126),Z254,Z254⟩,⟨Z1509,Z7546,Z1509,Z1509⟩,(R u53 Z2757 53),(R Z4182 u126 126)⟩,⟨⟨(R u68 Z587 68),(R (R Z5685 u109 109) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1808,(R Z7767 u64 64),Z1808,Z1808⟩,(R Z3233 u64 64),(R Z4737 u78 78)⟩,⟨⟨Z935,(R (R Z5871 u120 120) u126 126),Z935,Z935⟩,Z2027,Z3591,(R (R Z4818 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5052 u120 120) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1197 32),(R Z7117 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2459,(R Z3984 u78 78)⟩,⟨⟨Z333,(R (R (R Z5399 u90 90) u112 112) u120 120),Z333,Z333⟩,⟨(R u32 Z1554 32),(R Z7626 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2821 53),(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R u16 Z654 16),(R (R Z5734 u112 112) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u68 Z1859 68),(R Z7807 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3339,(R Z4757 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z6769,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u57 Z2086 57),Z3684,(R (R Z4853 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5206 u90 90) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1311 u58 58),Z7185,(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R (R Z2660 u113 113) u123 123),(R Z4015 u78 78)⟩,⟨⟨(R u1 Z392 1),(R (R Z5474 u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1571,(R (R Z7656 u46 46) u110 110),Z1571,Z1571⟩,(R u57 Z2921 57),(R Z4414 u126 126)⟩,⟨⟨Z721,(R (R Z5781 u106 106) u126 126),Z721,Z721⟩,⟨(R Z1945 u46 46),(R (R (R Z7851 u46 46) u64 64) u110 110),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3417,(R Z4779 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R Z6882 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2220,Z3763,(R (R Z4874 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5272 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1472,(R (R Z7339 u46 46) u110 110),Z1472,Z1472⟩,(R u53 Z2728 53),Z4066⟩,⟨⟨Z526,(R Z5551 u109 109),Z526,Z526⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z7684 u46 46) u64 64) u110 110),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u124 (R u122 Z3094 122) 124),(R (R Z4642 u109 109) u126 126)⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z5828 u109 109) u120 120),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,Z1995,Z3530,(R (R Z4798 u78 78) u90 90)⟩,⟨⟨Z1117,Z6953,Z1117,Z1117⟩,(R (R Z2290 u106 106) u112 112),Z3828,(R (R Z4896 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5014 u106 106) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,(R Z7035 u64 64),Z1160,Z1160⟩,Z2416,Z3880⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5320 u90 90) u91 91) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1513 32),Z7568,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2761 53),Z4210⟩,⟨⟨Z603,(R Z5700 u126 126),Z603,Z603⟩,⟨Z1817,(R Z7786 u64 64),Z1817,Z1817⟩,Z3245,(R Z4742 u78 78)⟩,⟨⟨Z956,Z6425,Z956,Z956⟩,Z2032,Z3596,(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5071 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1211,Z7139,Z1211,Z1211⟩,(R (R Z2475 u46 46) u64 64),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨(R u4 Z340 4),(R (R Z5410 u90 90) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1558 32),Z7633,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u117 Z2845 117),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u16 Z666 16),(R (R Z5748 u120 120) u126 126),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1871,(R Z7826 u64 64),Z1871,Z1871⟩,Z3353,(R (R Z4762 u78 78) u114 114)⟩,⟨⟨(R u68 Z1013 68),(R Z6828 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 Z2102 57),Z3729,(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5228 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1358,Z7228,Z1358,Z1358⟩,Z2667,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1595,(R (R Z7663 u46 46) u110 110),Z1595,Z1595⟩,(R u57 Z2928 57),(R Z4506 u126 126)⟩,⟨⟨Z745,(R (R Z5792 u109 109) u120 120),Z745,Z745⟩,(R Z1971 u110 110),Z3441,(R (R (R Z4784 u78 78) u90 90) u91 91)⟩,⟨⟨(R u117 Z1067 117),Z6901,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2238 u105 105) u123 123),Z3784,(R (R Z4878 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5278 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1487,(R (R Z7384 u46 46) u110 110),Z1487,Z1487⟩,(R u53 Z2735 53),(R Z4094 u112 112)⟩,⟨⟨(R Z543 u91 91),(R (R Z5562 u109 109) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1712,(R (R Z7701 u46 46) u110 110),Z1712,Z1712⟩,(R u124 (R Z3103 u123 123) 124),(R (R Z4665 u112 112) u126 126)⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,Z2003,Z3538,(R (R (R Z4803 u78 78) u91 91) u106 106)⟩,⟨⟨Z1125,Z6973,Z1125,Z1125⟩,(R Z2319 u46 46),Z3833,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5032 u109 109) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z7058,Z1177,Z1177⟩,Z2421,Z3884⟩,⟨⟨Z303,(R (R Z5336 u90 90) u120 120),Z303,Z303⟩,⟨Z1518,(R (R Z7584 u46 46) u110 110),Z1518,Z1518⟩,(R u53 Z2807 53),(R Z4230 u114 114)⟩,⟨⟨Z621,(R (R Z5713 u106 106) u120 120),Z621,Z621⟩,⟨(R u4 Z1831 4),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R Z3259 u123 123) u125 125),(R Z4746 u78 78)⟩,⟨⟨(R Z968 u91 91),Z6725,(R Z968 u91 91),(R Z968 u91 91)⟩,Z2044,Z3619,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5113 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7152,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R Z2581 u58 58),(R Z4001 u78 78)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z5429 u91 91) u126 126),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u32 Z1562 32),Z7640,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2871,(R Z4322 u91 91)⟩,⟨⟨(R u16 Z707 16),(R (R (R Z5764 u106 106) u109 109) u120 120),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u117 Z1900 117),(R Z7836 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3373,(R (R Z4768 u78 78) u90 90)⟩,⟨⟨Z1023,(R Z6847 u64 64),Z1023,Z1023⟩,(R (R Z2157 u46 46) u58 58),Z3737,(R (R (R Z4864 u78 78) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5259,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1365,(R (R Z7244 u46 46) u110 110),Z1365,Z1365⟩,(R u124 Z2700 124),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5493 u91 91) u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7672 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u57 Z3012 57),(R Z4546 u126 126)⟩,⟨⟨Z749,(R Z5801 u112 112),Z749,Z749⟩,(R Z1975 u110 110),Z3471,(R (R (R Z4789 u78 78) u90 90) u106 106)⟩,⟨⟨Z1103,(R (R Z6913 u46 46) u110 110),Z1103,Z1103⟩,Z2242,Z3792,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5288 u109 109) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7502,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u117 Z2741 117),(R Z4116 u126 126)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z5570 u112 112) u126 126),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z7722 u64 64),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R u65 Z843 65),(R (R Z5845 u112 112) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2012,Z3566,(R (R (R Z4807 u78 78) u91 91) u114 114)⟩,⟨⟨Z1129,Z6986,Z1129,Z1129⟩,Z2402,Z3841,(R (R Z4945 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5040 u112 112) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z7106 u64 64),Z1182,Z1182⟩,Z2447,(R Z3973 u78 78)⟩,⟨⟨Z328,(R (R (R Z5375 u90 90) u106 106) u112 112),Z328,Z328⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z7606,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R u53 Z2817 53),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5724,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1848 68),Z7800,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R Z4751 u78 78)⟩,⟨⟨(R u4 Z984 4),Z6738,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2079 u120 120),Z3677,(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5185 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1300,(R (R (R Z7169 u46 46) u64 64) u110 110),Z1300,Z1300⟩,Z2623,(R Z4008 u78 78)⟩,⟨⟨(R u68 Z372 68),(R (R Z5460 u91 91) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1567,(R (R Z7648 u46 46) u110 110),Z1567,Z1567⟩,(R Z2883 u64 64),(R Z4350 u91 91)⟩,⟨⟨(R u16 Z711 16),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u117 Z1913 117),(R Z7842 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3385,(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u53 Z1038 53),(R Z6873 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2198,Z3756,(R (R Z4869 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5264 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1447,(R (R Z7287 u46 46) u110 110),Z1447,Z1447⟩,(R u53 Z2722 53),(R Z4048 u78 78)⟩,⟨⟨Z493,(R Z5538 u120 120),Z493,Z493⟩,⟨(R u32 Z1617 32),(R (R Z7678 u46 46) u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u124 (R u122 Z3090 122) 124),(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5819 u109 109) u112 112) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1982,Z3498,(R (R (R Z4793 u78 78) u90 90) u114 114)⟩,⟨⟨Z1110,Z6923,Z1110,Z1110⟩,(R Z2266 u60 60),Z3806,(R (R Z4888 u78 78) u112 112)⟩⟩,⟨⟨⟨Z228,(R (R Z5294 u112 112) u120 120),Z228,Z228⟩,⟨(R u32 Z1503 32),Z7514,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4146⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z5583 u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1787,(R Z7740 u64 64),Z1787,Z1787⟩,(R (R Z3182 u46 46) u64 64),(R Z4733 u78 78)⟩,⟨⟨Z885,(R (R Z5852 u112 112) u126 126),Z885,Z885⟩,Z2022,Z3574,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨Z1135,Z7009,Z1135,Z1135⟩,Z2406,Z3868,(R Z4975 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5005 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R Z7030 u64 64),Z1151,Z1151⟩,Z2412,Z3877⟩,⟨⟨Z264,(R Z5305 u126 126),Z264,Z264⟩,⟨Z1510,Z7554,Z1510,Z1510⟩,(R u53 Z2758 53),(R Z4194 u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z5691 u112 112) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1814,(R Z7781 u64 64),Z1814,Z1814⟩,(R Z3234 u64 64),(R Z4739 u78 78)⟩,⟨⟨Z940,Z6077,Z940,Z940⟩,Z2028,Z3593,(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5053 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1200 32),(R (R Z7133 u46 46) u110 110),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u16 Z2461 16),(R (R Z3985 u78 78) u90 90)⟩,⟨⟨Z334,(R (R (R Z5401 u90 90) u112 112) u126 126),Z334,Z334⟩,⟨(R u32 Z1555 32),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2822 53),(R (R Z4285 u90 90) u112 112)⟩,⟨⟨(R u16 Z655 16),(R (R Z5736 u112 112) u126 126),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u68 Z1860 68),(R (R Z7812 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3341,(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6775 u46 46) u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u57 Z2089 57),Z3710,(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5215 u91 91) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1346,(R Z7187 u64 64),Z1346,Z1346⟩,(R (R Z2661 u113 113) u123 123),(R Z4016 u78 78)⟩,⟨⟨(R u1 Z398 1),(R (R Z5477 u91 91) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1572,Z7657,Z1572,Z1572⟩,(R u57 Z2922 57),Z4470⟩,⟨⟨Z742,(R (R (R Z5784 u106 106) u120 120) u126 126),Z742,Z742⟩,⟨(R Z1948 u46 46),(R Z7852 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3420,(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u117 Z1058 117),Z6885,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2222,Z3776,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z5273 u106 106) u120 120),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1473,Z7340,Z1473,Z1473⟩,(R u53 Z2729 53),Z4074⟩,⟨⟨Z532,(R Z5552 u112 112),Z532,Z532⟩,⟨(R u1 Z1663 1),(R Z7686 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z3095 124),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z5830 u109 109) u126 126),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,Z1998,Z3531,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z1118,Z6965,Z1118,Z1118⟩,Z2308,Z3829,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5017 u106 106) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,Z7037,Z1163,Z1163⟩,Z2417,Z3881⟩,⟨⟨Z281,(R (R (R Z5323 u90 90) u91 91) u120 120),Z281,Z281⟩,⟨(R u32 Z1514 32),(R (R Z7574 u46 46) u110 110),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u53 Z2762 53),Z4217⟩,⟨⟨Z609,(R (R Z5703 u120 120) u126 126),Z609,Z609⟩,⟨(R u4 Z1822 4),(R (R Z7787 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3246,(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R Z964 u91 91),Z6469,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2033,Z3613,(R (R Z4824 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5081 u90 90) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z7141 u46 46) u110 110),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5413 u90 90) u120 120) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1559 32),Z7634,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u117 Z2846 117),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨(R Z677 u46 46),(R Z5749 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u53 Z1874 53),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3355,(R Z4763 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z6838 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2140,Z3732,(R (R Z4859 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5231 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1362,Z7229,Z1362,Z1362⟩,Z2672,(R Z4029 u78 78)⟩,⟨⟨Z459,(R (R (R Z5488 u91 91) u112 112) u114 114),Z459,Z459⟩,⟨Z1599,(R Z7666 u64 64),Z1599,Z1599⟩,(R (R u57 Z2929 57) u58 58),(R Z4526 u112 112)⟩,⟨⟨Z746,(R Z5795 u109 109),Z746,Z746⟩,(R Z1972 u110 110),Z3445,(R (R Z4785 u78 78) u90 90)⟩,⟨⟨Z1076,Z6905,Z1076,Z1076⟩,(R (R Z2239 u105 105) u123 123),Z3786,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5281 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7387 u64 64),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2736 53),(R Z4096 u112 112)⟩,⟨⟨(R Z544 u91 91),(R (R Z5564 u109 109) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1729,Z7702,Z1729,Z1729⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5841 u112 112) u114 114) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,Z2007,Z3539,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z1126,(R (R Z6978 u46 46) u110 110),Z1126,Z1126⟩,(R Z2320 u46 46),Z3835,(R Z4917 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5034 u109 109) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,(R (R Z7064 u46 46) u110 110),Z1179,Z1179⟩,Z2444,Z3885⟩,⟨⟨Z316,(R (R Z5338 u90 90) u126 126),Z316,Z316⟩,⟨Z1519,(R (R Z7601 u46 46) u110 110),Z1519,Z1519⟩,(R u53 Z2808 53),Z4234⟩,⟨⟨Z637,(R Z5717 u109 109),Z637,Z637⟩,⟨(R u4 Z1833 4),(R Z7795 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R Z3260 u123 123) u125 125),(R (R Z4747 u78 78) u120 120)⟩,⟨⟨(R Z969 u91 91),(R (R Z6727 u46 46) u110 110),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2047,Z3620,(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5172 u112 112) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1239 57),(R (R Z7159 u46 46) u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2582 u58 58),(R Z4003 u78 78)⟩,⟨⟨(R u68 Z361 68),(R (R Z5452 u91 91) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1563 32),(R Z7642 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2878,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u16 Z708 16),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u117 Z1903 117),(R (R Z7837 u46 46) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3375,(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u53 Z1027 53),Z6850,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2161 u46 46) u58 58),Z3738,(R (R (R Z4866 u78 78) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5260 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1394,(R (R Z7261 u46 46) u110 110),Z1394,Z1394⟩,(R u124 Z2701 124),(R (R Z4043 u78 78) u126 126)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5504 u91 91) u120 120) u126 126),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z7674 u46 46) u110 110),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,(R u57 Z3013 57),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z750,(R (R Z5803 u114 114) u120 120),Z750,Z750⟩,(R Z1976 u110 110),Z3488,(R (R Z4790 u78 78) u90 90)⟩,⟨⟨Z1104,Z6914,Z1104,Z1104⟩,Z2243,Z3799,(R (R Z4884 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5290 u109 109) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1500,Z7506,Z1500,Z1500⟩,(R u117 Z2744 117),Z4122⟩,⟨⟨(R u4 Z555 4),(R Z5571 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z7729 u46 46) u64 64) u110 110),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4695 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5846 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2013,Z3569,(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z1130,Z6998,Z1130,Z1130⟩,Z2403,Z3854,(R (R Z4959 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5041 u112 112),Z35,Z35⟩,⟨(R u32 Z1184 32),Z7108,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R Z2448 u109 109) u112 112),(R Z3974 u78 78)⟩,⟨⟨Z329,(R (R Z5383 u90 90) u112 112),Z329,Z329⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z7617 u64 64),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R u53 Z2818 53),(R Z4266 u90 90)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5725 u109 109) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u68 Z1851 68),(R (R Z7804 u46 46) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3323,(R (R Z4752 u78 78) u90 90)⟩,⟨⟨(R u4 Z986 4),(R (R Z6744 u46 46) u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2080 u112 112) u120 120),Z3680,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5188 u120 120) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1302,Z7176,Z1302,Z1302⟩,Z2634,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u68 Z373 68),(R (R Z5462 u91 91) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1568,Z7649,Z1568,Z1568⟩,(R Z2884 u64 64),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u16 Z712 16),(R (R Z5773 u106 106) u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1924,(R (R Z7843 u46 46) u110 110),Z1924,Z1924⟩,Z3390,(R Z4775 u78 78)⟩,⟨⟨(R u53 Z1039 53),(R Z6877 u64 64),(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2210,Z3758,(R (R Z4870 u78 78) u114 114)⟩⟩,⟨⟨⟨Z175,(R Z5266 u126 126),Z175,Z175⟩,⟨Z1469,(R (R (R Z7289 u46 46) u64 64) u110 110),Z1469,Z1469⟩,(R u53 Z2724 53),Z4050⟩,⟨⟨Z512,(R (R Z5544 u106 106) u112 112),Z512,Z512⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z7681 u64 64),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R u124 (R u122 Z3091 122) 124),(R Z4594 u112 112)⟩,⟨⟨(R Z755 u80 80),(R (R (R Z5821 u109 109) u112 112) u126 126),(R Z755 u80 80),(R Z755 u80 80)⟩,Z1984,Z3501,(R (R Z4794 u78 78) u90 90)⟩,⟨⟨Z1113,(R (R Z6928 u46 46) u110 110),Z1113,Z1113⟩,(R Z2267 u60 60),Z3823,(R (R (R Z4892 u78 78) u114 114) u126 126)⟩⟩,⟨⟨⟨Z249,(R (R Z5296 u112 112) u126 126),Z249,Z249⟩,⟨(R u32 Z1504 32),(R (R Z7527 u46 46) u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u53 Z2754 53),(R Z4162 u112 112)⟩,⟨⟨(R u68 Z574 68),(R Z5656 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1796,(R (R Z7755 u46 46) u110 110),Z1796,Z1796⟩,(R (R Z3183 u46 46) u58 58),(R Z4734 u78 78)⟩,⟨⟨Z887,(R (R Z5855 u114 114) u126 126),Z887,Z887⟩,Z2023,Z3575,(R Z4815 u78 78)⟩,⟨⟨Z1137,Z7010,Z1137,Z1137⟩,Z2407,Z3873,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5008 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,(R (R Z7031 u46 46) u110 110),Z1153,Z1153⟩,Z2413,Z3878⟩,⟨⟨(R Z275 u78 78),(R (R Z5308 u120 120) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1511 32),(R Z7556 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2759 53),Z4198⟩,⟨⟨Z599,(R Z5692 u112 112),Z599,Z599⟩,⟨Z1815,(R (R Z7783 u46 46) u110 110),Z1815,Z1815⟩,(R Z3235 u64 64),(R Z4740 u78 78)⟩,⟨⟨Z941,Z6377,Z941,Z941⟩,Z2029,Z3594,(R (R Z4820 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5056 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1202 32),Z7134,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u16 Z2463 16),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R u4 Z335 4),(R (R Z5402 u90 90) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1556 32),(R Z7631 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u117 Z2843 117),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u16 Z663 16),(R Z5737 u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u68 Z1862 68),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3351,(R Z4759 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6814 u46 46) u110 110),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u57 Z2095 57),Z3713,(R (R Z4855 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5218 u91 91) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1347,(R (R Z7223 u46 46) u110 110),Z1347,Z1347⟩,(R (R Z2665 u113 113) u123 123),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1593,(R Z7659 u64 64),Z1593,Z1593⟩,(R u57 Z2926 57),(R Z4486 u112 112)⟩,⟨⟨Z743,(R (R Z5785 u106 106) u120 120),Z743,Z743⟩,Z1954,Z3424,(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R u117 Z1059 117),Z6895,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2224,Z3778,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5275 u106 106) u126 126),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1476,(R (R Z7358 u46 46) u110 110),Z1476,Z1476⟩,(R u53 Z2731 53),Z4086⟩,⟨⟨(R Z540 u91 91),(R Z5555 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1689 65),Z7688,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z3096 124),(R Z4653 u112 112)⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,Z2000,Z3534,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z1123,(R (R Z6967 u46 46) u110 110),Z1123,Z1123⟩,(R Z2316 u46 46),Z3830,(R (R Z4900 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5025 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,(R (R Z7049 u46 46) u110 110),Z1174,Z1174⟩,Z2418,Z3882⟩,⟨⟨Z301,(R (R (R Z5325 u90 90) u91 91) u126 126),Z301,Z301⟩,⟨(R u32 Z1515 32),(R Z7577 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u117 Z2789 117),Z4219⟩,⟨⟨Z615,(R Z5704 u120 120),Z615,Z615⟩,⟨(R u4 Z1825 4),(R Z7790 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3247,(R (R Z4744 u78 78) u112 112)⟩,⟨⟨Z966,(R (R (R Z6697 u46 46) u64 64) u110 110),Z966,Z966⟩,Z2038,Z3614,(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5086 u90 90) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7146,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z5424 u91 91) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u32 Z1560 32),Z7637,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2847 117),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z705,(R (R Z5754 u106 106) u112 112),Z705,Z705⟩,⟨(R u53 Z1879 53),(R Z7832 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3357,(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6844 u46 46) u110 110),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2145,Z3733,(R (R (R Z4860 u78 78) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5254 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1363,(R (R Z7234 u46 46) u110 110),Z1363,Z1363⟩,Z2678,(R Z4032 u78 78)⟩,⟨⟨Z461,(R (R (R Z5490 u91 91) u112 112) u120 120),Z461,Z461⟩,⟨(R (R Z1600 u91 91) u96 96),Z7667,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u57 Z3010 57),(R Z4530 u114 114)⟩,⟨⟨Z747,(R (R Z5798 u112 112) u120 120),Z747,Z747⟩,Z1973,Z3446,(R (R Z4787 u78 78) u90 90)⟩,⟨⟨Z1098,Z6907,Z1098,Z1098⟩,(R Z2240 u123 123),Z3787,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5283 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z7394 u46 46) u64 64) u110 110),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u117 Z2737 117),(R Z4106 u120 120)⟩,⟨⟨(R Z545 u91 91),(R Z5567 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1760 u106 106),Z7706,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4670 u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z5842 u112 112) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2008,Z3540,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z1127,Z6979,Z1127,Z1127⟩,Z2321,Z3837,(R Z4922 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5035 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z7084,Z1180,Z1180⟩,Z2445,Z3886⟩,⟨⟨Z321,(R (R Z5366 u90 90) u112 112),Z321,Z321⟩,⟨Z1520,Z7602,Z1520,Z1520⟩,(R u53 Z2809 53),(R Z4238 u120 120)⟩,⟨⟨(R Z646 u78 78),(R Z5718 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1837 4),(R Z7796 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z3261 u125 125),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨Z970,Z6732,Z970,Z970⟩,Z2060,Z3651,(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5176 u112 112) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),Z7160,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2585 u58 58),(R Z4005 u78 78)⟩,⟨⟨(R u68 Z366 68),(R (R Z5454 u91 91) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1564,Z7643,Z1564,Z1564⟩,(R Z2880 u64 64),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u16 Z709 16),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u117 Z1907 117),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3382,(R Z4770 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6852 u46 46) u110 110),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2189,Z3739,(R (R Z4867 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5261 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1395 32),(R Z7264 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R (R Z2715 u114 114) u120 120),(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5505 u91 91) u120 120),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z7676,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R u57 Z3014 57),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R Z752 u80 80),(R (R Z5812 u120 120) u126 126),(R Z752 u80 80),(R Z752 u80 80)⟩,Z1977,Z3489,(R (R (R Z4791 u78 78) u90 90) u109 109)⟩,⟨⟨Z1105,(R Z6916 u64 64),Z1105,Z1105⟩,Z2244,Z3801,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5292 u112 112) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1501 32),(R (R Z7508 u46 46) u110 110),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2745 117),(R Z4126 u90 90)⟩,⟨⟨(R u4 Z561 4),(R (R Z5573 u114 114) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,(R Z7731 u64 64),Z1765,Z1765⟩,(R (R Z3180 u58 58) u64 64),(R Z4702 u126 126)⟩,⟨⟨Z864,(R (R (R Z5848 u112 112) u120 120) u126 126),Z864,Z864⟩,Z2016,Z3570,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩,⟨⟨Z1132,(R (R Z7005 u46 46) u110 110),Z1132,Z1132⟩,Z2404,Z3861,(R (R Z4962 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5047 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1186,Z7112,Z1186,Z1186⟩,(R (R Z2449 u109 109) u112 112),(R Z3975 u78 78)⟩,⟨⟨Z330,(R (R (R Z5390 u90 90) u109 109) u112 112),Z330,Z330⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z7620,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u53 Z2819 53),(R Z4270 u90 90)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5728 u109 109) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1853 68),Z7805,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3331,(R (R Z4753 u78 78) u91 91)⟩,⟨⟨(R u4 Z989 4),(R Z6747 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2081 u112 112) u120 120),Z3682,(R (R Z4851 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5197 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1305,Z7179,Z1305,Z1305⟩,Z2635,(R Z4013 u78 78)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5469 u91 91) u106 106) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1569,(R Z7651 u64 64),Z1569,Z1569⟩,(R Z2885 u64 64),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u16 Z713 16),(R (R (R Z5775 u106 106) u114 114) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1928,(R (R (R Z7845 u46 46) u64 64) u110 110),Z1928,Z1928⟩,Z3412,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6878 u46 46) u110 110),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2212,Z3759,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5270 u106 106) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1470,(R Z7331 u64 64),Z1470,Z1470⟩,(R u53 Z2725 53),Z4054⟩,⟨⟨Z515,(R (R Z5547 u106 106) u120 120),Z515,Z515⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z7682 u46 46) u110 110),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R u124 (R u122 Z3092 122) 124),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R Z756 u80 80),(R (R Z5822 u109 109) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,Z1986,Z3505,(R (R (R Z4795 u78 78) u90 90) u120 120)⟩,⟨⟨Z1115,Z6929,Z1115,Z1115⟩,(R u124 Z2276 124),Z3826,(R (R Z4893 u78 78) u114 114)⟩⟩,⟨⟨⟨Z250,(R Z5297 u112 112),Z250,Z250⟩,⟨Z1506,Z7533,Z1506,Z1506⟩,(R u53 Z2755 53),(R Z4166 u114 114)⟩,⟨⟨(R u68 Z581 68),(R (R Z5670 u106 106) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1797,(R (R Z7759 u46 46) u110 110),Z1797,Z1797⟩,Z3211,(R (R Z4735 u78 78) u90 90)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z5858 u114 114) u120 120) u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2024,Z3579,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨Z1141,Z7013,Z1141,Z1141⟩,Z2409,Z3874,(R Z4995 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16813 ok16813)
