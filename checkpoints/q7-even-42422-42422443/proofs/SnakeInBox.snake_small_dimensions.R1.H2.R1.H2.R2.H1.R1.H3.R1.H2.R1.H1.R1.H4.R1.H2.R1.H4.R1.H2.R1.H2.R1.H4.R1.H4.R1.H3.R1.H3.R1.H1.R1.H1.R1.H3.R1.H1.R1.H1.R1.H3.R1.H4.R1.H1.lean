import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34047 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 7674638249566820237332) (lf 90117)) (node (lf 11342766245) (lf 138549069316124) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 125351037190188) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 113257214591054) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 8925921308) (lf 8560226083593100328986) (lf 2885902347)) (node (lf 26941189365801) (lf 927853678659469340) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893197967) (lf 1135002771931217966) (lf 13893197967) (lf 13893197967)) (node (lf 958549) (lf 1022420478901846028) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 9060614188) (lf 6789194543922755797030) (lf 12013723795)) (node (lf 3825655849) (lf 95668115603502) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 927843783054671926) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358887615) (lf 1022425978875985968) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279055281468375052) (lf 113258624057422) (lf 8560262131081817030716) (lf 1279055281468375052)) (node (lf 8523341871) (lf 95663954444332) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 954865382027067450) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506477) (lf 7010591487311040937996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597575) (lf 3408231) (lf 738678309885607958) (lf 1597575)) (node (lf 3154468875) (lf 810743593928343580) (lf 3154468875) (lf 3154468875)) (node (lf 15638077641) (lf 139646433361964) (lf 15638077641) (lf 15638077641)) (node (lf 8523751535) (lf 1026937269984690260) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 8926396444) (lf 855780696961564720) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 116554273030172) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 1135006070465806388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974935) (lf 1044959917650018318) (lf 974935) (lf 974935))) (node (node (lf 954862087049461892) (lf 98964972421172) (lf 7010609521500759752752) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 918836589168787514) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 113255738097718) (lf 6510288981) (lf 6510288981)) (node (lf 3416479) (lf 1022435875286089788) (lf 3416479) (lf 3416479))) (node (node (lf 88521290481808) (lf 117656670388310) (lf 1153040265150922822) (lf 88521290481808)) (node (lf 4094107697) (lf 112155286749228) (lf 4094107697) (lf 4094107697)) (node (lf 135805324288199) (lf 1144016568389943354) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 1153006176531857422) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3539315) (lf 7231970436092025864214) (lf 122887)) (node (lf 90673421238059478307651596) (lf 927840484519739420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1144009971319881774) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 1135024762163822678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6420178585566483398790) (lf 112160790323276) (lf 1044938478381236284) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 7516930076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 963886882651390098) (lf 918833287546896436) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693418338862694456) (lf 124805576917028) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410069) (lf 8926265398) (lf 8560262124484747264048) (lf 3825410069)) (node (lf 4094124085) (lf 113260301647950) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388194831515674) (lf 7516930102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 1044959922616074328) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 138547391594592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1026922976333217836) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608659625) (lf 8412643151291691417676) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260741) (lf 1153018271159943182) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 3506557) (lf 972865490777735194) (lf 1646727)) (node (lf 105015240155303) (lf 6442893340) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 918829989012013102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007267) (lf 1035953265466703968) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 138549069406332) (lf 6789194542823244169252) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1144052852273938460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 9371909858729212428340) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249050869) (lf 1022418281489170468) (lf 17249050869) (lf 17249050869))) (node (node (lf 50031738707987) (lf 102263641997370) (lf 1153035866164822072) (lf 50031738707987)) (node (lf 33538661785629) (lf 10604118112) (lf 33538661785629) (lf 33538661785629)) (node (lf 23623114840) (lf 7896125300132025040954) (lf 23623114840) (lf 23623114840)) (node (lf 3277083) (lf 792721504743063564) (lf 3277083) (lf 3277083))) (node (node (lf 783718705347707014) (lf 1144052852743716988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 113256140750892) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1144026463994642508) (lf 614443) (lf 614443)) (node (lf 3375445) (lf 720660612706942996) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 8560117993903508357140) (lf 286731)) (node (lf 11879653541) (lf 3624239132) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 139646433181740) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 1135020364117311566) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 102263641554972) (lf 792723705108496420) (lf 11476770955)) (node (lf 7583703087) (lf 112157702848540) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 1135002771931267118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 1022398488803180558) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 95666437537838) (lf 7010591501604692099110) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 98966650486836) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577650887) (lf 102261024309302) (lf 16577650887) (lf 16577650887)) (node (lf 17114718399) (lf 140752723509296) (lf 17114718399) (lf 17114718399))) (node (node (lf 105014166282391) (lf 1144027564110495822) (lf 7969930293024530235454) (lf 105014166282391)) (node (lf 69823216672815) (lf 1144009971319816236) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307497435301) (lf 9371900854828492554298) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244337) (lf 7969840193544191967244) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3391851) (lf 882793497961725974) (lf 1335443)) (node (lf 12550758563) (lf 927837185984806940) (lf 12550758563) (lf 12550758563)) (node (lf 5167996995) (lf 810743596478529582) (lf 5167996995) (lf 5167996995)) (node (lf 7449927759) (lf 1144030862041153620) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 138547525812252) (lf 1044931881311469616) (lf 918813498284261508)) (node (lf 12550840499) (lf 116555749425180) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 7822257255745224917044) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1022407285298987028) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 1026919680013271092) (lf 7969840213335401267248) (lf 10256777027746147745798)) (node (lf 103916399648939) (lf 102265185321018) (lf 103916399648939) (lf 103916399648939)) (node (lf 103971162662587912732344344) (lf 1144027563506122806) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 972881979761164350) (lf 3178761) (lf 3178761))) (node (node (lf 88521290481808) (lf 1135024762768031830) (lf 88521290481808) (lf 88521290481808)) (node (lf 175926021652528) (lf 6040240172) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870068535266394310) (lf 1135009369001033786) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 936836692953399310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3424633) (lf 8560136009401529499670) (lf 1171591)) (node (lf 34637904994343) (lf 98962489376796) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432139) (lf 7896044228741662457902) (lf 14027432139) (lf 14027432139)) (node (lf 13577312604388730732592) (lf 1144031961552912470) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 117658348462166) (lf 140750240350270) (lf 1187857)) (node (lf 103915996995749) (lf 126450683084828) (lf 103915996995749) (lf 103915996995749)) (node (lf 46734814781461) (lf 927840485727911988) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 124807187529788) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 138547391594550) (lf 7231970454783723536440) (lf 10805780631)) (node (lf 33539064504365) (lf 963886879093735508) (lf 33539064504365) (lf 33539064504365)) (node (lf 2064588) (lf 126450683084854) (lf 2064588) (lf 2064588)) (node (lf 3195157) (lf 720654015100207116) (lf 3195157) (lf 3195157))) (node (node (lf 1026913085091496068) (lf 1135032459349426276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943860034904068) (lf 1144016568389681196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1049465172316979368) (lf 9298113888429124780108) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227975) (lf 7010609502809062080526) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 3408255) (lf 7010555466210603302938) (lf 1646725)) (node (lf 131403519221903) (lf 138546787041308) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920481182758551622) (lf 9298086850338686091310) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 1135033558256894048) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 95666571690028) (lf 1153018272636338212) (lf 14027202705)) (node (lf 34638441930791) (lf 112160789856300) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443416725) (lf 1144013269855060020) (lf 16443416725) (lf 16443416725)) (node (lf 16980549821) (lf 936838890701586468) (lf 16980549821) (lf 16980549821))) (node (node (lf 102815008776331) (lf 927853682350473292) (lf 7231979464182001549372) (lf 102815008776331)) (node (lf 139100906021045) (lf 125354929684580) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 9298077849736501100602) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 936836692819181580) (lf 3195173) (lf 3195173))) (node (node (lf 1035923583015338118) (lf 98966650126364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 116554273030188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 1144026463994773580) (lf 2056429) (lf 2056429)) (node (lf 3490133) (lf 792721505279934484) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7969840197942238478356) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 116553870049308) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 138546787385388) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1144027563506401358) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 8926216220) (lf 936838893184614436) (lf 13624270987)) (node (lf 91882494582086001678942224) (lf 113255738097692) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 1144009971320356910) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549845) (lf 1022408384407977998) (lf 16980549845) (lf 16980549845))) (node (node (lf 83417800140907063963435012) (lf 927837189676056622) (lf 1153025969352065062) (lf 83417800140907063963435012)) (node (lf 12416516248) (lf 116558836432950) (lf 12416516248) (lf 12416516248)) (node (lf 9076770979996205891734) (lf 1135009369000722486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 1022424879901212728) (lf 17249059068) (lf 17249059068))) (node (node (lf 10671579287) (lf 116554675683335) (lf 1153030369411907652) (lf 10671579287)) (node (lf 140200551768223) (lf 963869282075574316) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003056068993060733092) (lf 8486466146488078221370) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 1153035863212032012) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106501) (lf 3408241) (lf 1153011674626949142) (lf 106501)) (node (lf 24741897609229) (lf 95663954444316) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521035) (lf 9371756733043346669614) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 1135023662652325972) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448974183116652550) (lf 10604306476) (lf 882806692772347960) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 1026938369496236060) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 837768494254080052) (lf 5839151171) (lf 5839151171)) (node (lf 17114783975) (lf 1044959918052671508) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 1135006071070359604) (lf 7969849220534656024624) (lf 711652314142883974)) (node (lf 105015911211163) (lf 1135009371282964538) (lf 105015911211163) (lf 105015911211163)) (node (lf 977398781112287384) (lf 117653784674358) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 1022435875822960708) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 8926396506) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 138546787041324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870067985174806694) (lf 9298194943326812946490) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473729) (lf 1153011674090078222) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335889) (lf 3539321) (lf 1153030366324899862) (lf 335889)) (node (lf 34637770711055) (lf 1135006070465789980) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432133) (lf 8486340039101441851438) (lf 14027432133) (lf 14027432133)) (node (lf 974947) (lf 7516979290) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 10604290144) (lf 936857584882286662) (lf 3288473613)) (node (lf 103916265447573) (lf 1035953265466703900) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 7896161325630509187124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 124807858618438) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 927843786745823290) (lf 1153024871048380472) (lf 12416393365)) (node (lf 68723570860077) (lf 1144030864188883028) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521759) (lf 1135032458745249846) (lf 17114521759) (lf 17114521759)) (node (lf 3326229) (lf 6051198665889813790732) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 126452763590758) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 112156226453548) (lf 117111747322053) (lf 117111747322053)) (node (lf 893027) (lf 9371909871923351961676) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 1153029266276384782) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384601) (lf 3539327) (lf 1153022670011826202) (lf 1384601)) (node (lf 131403384938639) (lf 954865381221548060) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 954858786031042606) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 1144039658134306916) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 102263641554988) (lf 1153022670682914852) (lf 1812111379)) (node (lf 34638307581975) (lf 125354929586220) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 1144013269855109172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141422) (lf 1022425978204897318) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 102264984453258) (lf 1135019265209892940) (lf 8560145037491505184828) (lf 102264984453258)) (node (lf 138551150198964) (lf 1144052854421438588) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 927843783860142138) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 7231862344203410636812) (lf 3162407) (lf 3162407))) (node (node (lf 3825541159) (lf 113260301500444) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1144030862041055276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 954876378217087054) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 972865490375082004) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1153035863748902932) (lf 1597573)) (node (lf 3020251171) (lf 125351036813340) (lf 3020251171) (lf 3020251171)) (node (lf 14027399365) (lf 1135032458745249836) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 116554675732564) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 125353251864604) (lf 1044926383753330726) (lf 1155085)) (node (lf 11879694480) (lf 113257214492700) (lf 11879694480) (lf 11879694480)) (node (lf 101553901283135817486237712) (lf 963869282075590708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443416757) (lf 1022424877082640398) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283283) (lf 95666438012974) (lf 7010591507102250238000) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 125354929586230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348809) (lf 112156629106742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 140752723574840) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 1035944471454072916) (lf 8560262135479863541828) (lf 10671546511)) (node (lf 139650795946142) (lf 98963563118636) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798918) (lf 102261024571450) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 1153002877996924942) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3539313) (lf 1153018271696814102) (lf 1155205)) (node (lf 33538124849165) (lf 1144009971319816220) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 95663954509870) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 1144031961552732246) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863866925062) (lf 10604290102) (lf 140749837697080) (lf 9961593105863866925062)) (node (lf 33538930286613) (lf 1144031961552699420) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916739) (lf 7822338320538517733428) (lf 14295916739) (lf 14295916739)) (node (lf 7852597337) (lf 1044959918186889238) (lf 7852597337) (lf 7852597337))) (node (node (lf 1253401) (lf 112159112134710) (lf 7969885249331675054128) (lf 1253401)) (node (lf 9224227824150619963546) (lf 963882481047224396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311240331416) (lf 1135024762163740726) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260685) (lf 1044959922079203408) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 125353251864672) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 954865381221548076) (lf 14161600707) (lf 14161600707)) (node (lf 7584161895) (lf 9372080998813587701818) (lf 7584161895) (lf 7584161895)) (node (lf 3424579) (lf 6936768483318561112078) (lf 3424579) (lf 3424579)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 828750302701617178) (lf 79791760605869320014184452)) (node (lf 91277957943850287122137102) (lf 113254932594716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 7600977388355065577518) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 126451354222682) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 126454441500774) (lf 140751448309840) (lf 10805715087)) (node (lf 103915996881045) (lf 1135033558256893980) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 963869282344288308) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675347516) (lf 127558583844968) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 1153025970560024632) (lf 14564139161)) (node (lf 8389107765) (lf 10604118106) (lf 8389107765) (lf 8389107765)) (node (lf 17047404702) (lf 139646433361974) (lf 17047404702) (lf 17047404702)) (node (lf 3277079) (lf 720660612170072076) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 138547391594608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1135019264605519916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 1026932871938179148) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 1153049057485979662) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1138699) (lf 10604306460) (lf 1153024869035114522) (lf 1138699)) (node (lf 8781505959783715651726) (lf 1026922976333217820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 9298122879135705120814) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 1022395190134030348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 8926265388) (lf 1153025969217847332) (lf 10403094675)) (node (lf 1515577) (lf 95668115259438) (lf 1515577) (lf 1515577)) (node (lf 16577667287) (lf 1135006070466281524) (lf 16577667287) (lf 16577667287)) (node (lf 14093884496544902529086) (lf 846773493613166640) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537051025421) (lf 963883579015348302) (lf 7969885255928744820796) (lf 33537051025421)) (node (lf 4228341807) (lf 927837185984806956) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 9298086856935755857978) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 7674638245168773726220) (lf 3375405) (lf 3375405))) (node (node (lf 7046766629) (lf 10603986972) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 117655261069356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 8486466157483194499150) (lf 2056395) (lf 2056395)) (node (lf 3342681) (lf 7231862348601457147924) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 1153018271562596372) (lf 90119)) (node (lf 11879653543) (lf 139648580960284) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 126450683035692) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 1026933971449806926) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033385995) (lf 9060139036) (lf 1153035864151556122) (lf 5033385995)) (node (lf 3288719405) (lf 954875276826345500) (lf 3288719405) (lf 3288719405)) (node (lf 16040714439) (lf 1144009971320176686) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 1022424876948422668) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 138547391594540) (lf 6936768496512700645414) (lf 14161207443)) (node (lf 466999) (lf 95668115734574) (lf 466999) (lf 466999)) (node (lf 14430134471) (lf 954865381221548086) (lf 14430134471) (lf 14430134471)) (node (lf 17249067199) (lf 936845486160740400) (lf 17249067199) (lf 17249067199))) (node (node (lf 88521357615255) (lf 113258758275150) (lf 1153040264479834172) (lf 88521357615255)) (node (lf 34638576148527) (lf 1026916379263352876) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644037) (lf 8412670162993851039802) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522861) (lf 1153022669072302092) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3424615) (lf 792721505414152214) (lf 1204363)) (node (lf 11745452195) (lf 95661135872028) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 810743594062610478) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 1035944469373648980) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 7516422151) (lf 882802294725836848) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 116554675683356) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 1144013269854765108) (lf 114912791199888) (lf 114912791199888)) (node (lf 974903) (lf 140752723230734) (lf 974903) (lf 974903))) (node (node (lf 954862087250813060) (lf 918833288956182580) (lf 7231970450385677025328) (lf 954862087250813060)) (node (lf 105016045559987) (lf 927843788423544890) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287332377) (lf 113256140750902) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 1044959920737026108) (lf 3514795) (lf 3514795))) (node (node (lf 88521290481808) (lf 117656670437462) (lf 8560262142076933308496) (lf 88521290481808)) (node (lf 1441185969646010416) (lf 113254932594732) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 135805324288167) (lf 1026922976333529146) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473723) (lf 747685508603494414) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3252619) (lf 7305757412386998288406) (lf 188423)) (node (lf 1433647) (lf 954862082686615580) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7527109347266800336942) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 1144031961552781398) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600770206283894702214) (lf 113260301951054) (lf 140750106132540) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 138546787336220) (lf 103916265447603) (lf 103916265447603)) (node (lf 1744981) (lf 9298077846437966217268) (lf 1744981) (lf 1744981)) (node (lf 1693418338057388088) (lf 124805711134758) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972893717) (lf 125353251864630) (lf 1153040263674527792) (lf 5972893717)) (node (lf 4094124077) (lf 113260301779022) (lf 4094124077) (lf 4094124077)) (node (lf 16980287693) (lf 138546787336246) (lf 16980287693) (lf 16980287693)) (node (lf 3260687) (lf 140751984681048) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414891845003001860) (lf 139647037456480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 1035930175722176556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 9371873843126332932172) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342661) (lf 6936804512115580141582) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 3539325) (lf 140748227035162) (lf 1187973)) (node (lf 97318524477583) (lf 125351036895260) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9371864819434403758126) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1135032458745249888) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 139648581017726) (lf 6936768495413189017636) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 95668115193900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 98962489688116) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249050861) (lf 1022420480512458788) (lf 17249050861) (lf 17249050861))) (node (node (lf 50031738707979) (lf 1135009369605242938) (lf 8560262128882793775160) (lf 50031738707979)) (node (lf 68723570810925) (lf 138549069316192) (lf 68723570810925) (lf 68723570810925)) (node (lf 23623114832) (lf 918836585008037946) (lf 23623114832) (lf 23623114832)) (node (lf 3375389) (lf 828750301762093068) (lf 3375389) (lf 3375389))) (node (node (lf 8486285992611741450374) (lf 1144052852877934716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1026933971449659436) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 8486529206778466173004) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391829) (lf 6789095454835348815892) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 1153022669609173012) (lf 548875)) (node (lf 12416524453) (lf 102258474057756) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 125351037239340) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 1144027563506270286) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 113258623778844) (lf 828752502127525924) (lf 13624254603)) (node (lf 3288703017) (lf 1144026463994478620) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1144009971320225838) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 1022399588314824718) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 95666571755566) (lf 8560118003799113007142) (lf 1220629)) (node (lf 12416614568) (lf 98966650617908) (lf 12416614568) (lf 12416614568)) (node (lf 14430036119) (lf 1026922976333217846) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099734106302) (lf 140749300523056) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805829783) (lf 963886877416013908) (lf 1153035866567475262) (lf 10805829783)) (node (lf 105015911243935) (lf 98959670804524) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 963872580879171642) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 1153024868095590412) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3457387) (lf 972865490509299734) (lf 1597587)) (node (lf 12550758539) (lf 954858784151683100) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 810743596881182766) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 8486529211176512684116) (lf 7449927727) (lf 7449927727))) (node (node (lf 112159649513604) (lf 139646432673797) (lf 140749300826160) (lf 112159649513604)) (node (lf 12148170915) (lf 1144030862041055260) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 7896044232040197341236) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1022418280415428628) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 1026919677798285319) (lf 8560136023695180660784) (lf 84023517546404981246148614)) (node (lf 103916399648923) (lf 102265185370170) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441764553) (lf 116554273030198) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 1044959920871243838) (lf 3211529) (lf 3211529))) (node (node (lf 10805772432) (lf 1135024762902249558) (lf 10805772432) (lf 10805772432)) (node (lf 175925887434800) (lf 6442893356) (lf 175925887434800) (lf 175925887434800)) (node (lf 9076870068535266394278) (lf 1144016568389992506) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375425) (lf 972865489972428814) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1153024868766679062) (lf 1237127)) (node (lf 26941189316623) (lf 1026919677798285340) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 837765194242801710) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 9372081014206750490710) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 117658348478550) (lf 936856485370658884) (lf 1140973581)) (node (lf 103915996995733) (lf 7516979228) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 927840486801653812) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 138001327063100) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 138547525812278) (lf 7674692312553558081592) (lf 12416393367)) (node (lf 33539064504349) (lf 116558836482132) (lf 33539064504349) (lf 33539064504349)) (node (lf 16913170636) (lf 7516979254) (lf 16913170636) (lf 16913170636)) (node (lf 3227925) (lf 6936615359831718608908) (lf 3227925) (lf 3227925))) (node (node (lf 8412526037914533249156) (lf 1144039658604183652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289283) (lf 927853678659469356) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108541313192) (lf 9371900864724097204300) (lf 128108541313192) (lf 128108541313192)) (node (lf 3260743) (lf 7674692289463813898254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 3441023) (lf 1153018271965249562) (lf 1253521)) (node (lf 105015105904807) (lf 139646432886812) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364581849158054887438) (lf 9371873826633658515502) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023603) (lf 138546787516512) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 98964972404780) (lf 6936804524210208047140) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 116558836432940) (lf 34638441930775) (lf 34638441930775)) (node (lf 9002984002601856041108) (lf 1026919677798645812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980484285) (lf 1044959919126413348) (lf 16980484285) (lf 16980484285))) (node (node (lf 86871821664394) (lf 112159112298572) (lf 7305766440476973973564) (lf 86871821664394)) (node (lf 12685099188) (lf 126454441312358) (lf 12685099188) (lf 12685099188)) (node (lf 811075) (lf 9371864826031473524794) (lf 811075) (lf 811075)) (node (lf 3227941) (lf 972865489838211084) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 10603642908) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 116554675683372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 7896161339924160348238) (lf 1941707) (lf 1941707)) (node (lf 3539285) (lf 828750302298963988) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1153024868632461332) (lf 1138821)) (node (lf 15637881001) (lf 117653515894812) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 139646433230892) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 963886874932985940) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 9060433948) (lf 140748495519780) (lf 11476885643)) (node (lf 97318457376912) (lf 113256140750876) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843418185) (lf 9372080992216517935150) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549813) (lf 1022413881966198798) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980732527781374738436) (lf 927837189810274350) (lf 1153035864956862502) (lf 83418980732527781374738436)) (node (lf 101716906541208) (lf 117658348077110) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 1144016568389681206) (lf 1777753) (lf 1777753)) (node (lf 17249059068) (lf 972878681226281016) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014032031887) (lf 116557293027412) (lf 7969930296323065118788) (lf 105014032031887)) (node (lf 105015844126878) (lf 98962086723628) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074083391570215076) (lf 963872582355566650) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 8560262104693537964044) (lf 3522869) (lf 3522869)))) (node (node (node (lf 172037) (lf 3441009) (lf 1153012774138593302) (lf 172037)) (node (lf 33538393350181) (lf 1026916379263352860) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 837765192095285294) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 1144030862041284692) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593089371192508422) (lf 95668115906606) (lf 936849888300892216) (lf 9961593089371192508422)) (node (lf 837768498751226002) (lf 1035945568885194780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586627) (lf 9297996781644673400884) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 140752723279892) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 1135006070465789959) (lf 8560145030894435418160) (lf 7895918115861830975622)) (node (lf 102816351084699) (lf 1144016570537721914) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311374647448) (lf 117654187327542) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 1044959921273897028) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 9060614234) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 139646432886828) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 9371981919621785370682) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 7305658328797149446158) (lf 3506497) (lf 3506497)))) (node (node (node (lf 335897) (lf 3187075) (lf 1153035863883120662) (lf 335897)) (node (lf 91277957943850287122169894) (lf 1144013269854748700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 837765195719196718) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 138546787385434) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 10604306528) (lf 972886381901316166) (lf 5435957261)) (node (lf 101716973625493) (lf 125351842578460) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368595) (lf 954862083089530932) (lf 14564368595) (lf 14564368595)) (node (lf 2056379) (lf 124808529707088) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 954865384510095418) (lf 7674701319752812838968) (lf 14563877013)) (node (lf 68723570860061) (lf 117658348290134) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114456223) (lf 126451354222646) (lf 17114456223) (lf 17114456223)) (node (lf 3162391) (lf 6789068428839538032652) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 126451354222599) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 112156629106732) (lf 125907840344261) (lf 125907840344261)) (node (lf 893003) (lf 112156629221452) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 1153030365788028942) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646745) (lf 10603429893) (lf 7010609509406131847194) (lf 1646745)) (node (lf 7010555477762724118670) (lf 963872580610506780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448523) (lf 9371900848231422787630) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 1135033558256975974) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 112159112134700) (lf 7010609514903689986084) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 10604118060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 8486529193584326639668) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 936839988602601510) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402512576650) (lf 1144026464464650316) (lf 1153025970828460092) (lf 837756402512576650)) (node (lf 16912982196) (lf 810743593928343596) (lf 16912982196) (lf 16912982196)) (node (lf 1859779) (lf 927843784262795322) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 6789194529629104635916) (lf 3227943) (lf 3227943))) (node (node (lf 7046766631) (lf 116558836432924) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 117653784674348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 9371900865823608832078) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 1044923084413141012) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 8560262109091584475156) (lf 1138823)) (node (lf 3959791659) (lf 7516553244) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 1144039658134208556) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 116555749474388) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957921293) (lf 125353386082332) (lf 140748629737510) (lf 24740957921293)) (node (lf 97318457376912) (lf 1135020364117164060) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858316945) (lf 98962086740020) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 1022425976594284558) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 95666572230702) (lf 7674674293757002055728) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 10604118070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288983) (lf 1026932871938015286) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 1022424880169648188) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 116557158940756) (lf 1153040265016705092) (lf 12819095703)) (node (lf 4228358201) (lf 1135006070465789996) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 1035930175722438714) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 6936651389728249266190) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1220741) (lf 3359091) (lf 6936804516513626652694) (lf 1220741)) (node (lf 59926403915789) (lf 98959670804508) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 1026916379263418414) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 1026938369496318038) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387275) (lf 10604306486) (lf 855787294031331388) (lf 96216999387275)) (node (lf 31339638464533) (lf 6443188252) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 7896125296833490157620) (lf 14295916691) (lf 14295916691)) (node (lf 7047159865) (lf 124805308432410) (lf 7047159865) (lf 7047159865))) (node (node (lf 1677910037) (lf 113258623778870) (lf 1153030368069730352) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 112160790020172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547387064394) (lf 1144031961552699446) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326221) (lf 140751447810128) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 126452763508832) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 963872580610506796) (lf 14161633475) (lf 14161633475)) (node (lf 7584161893) (lf 7822347340931912024140) (lf 7584161893) (lf 7584161893)) (node (lf 3178821) (lf 7674638246268285353998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187975) (lf 3416479) (lf 846764701211131930) (lf 1187975)) (node (lf 97318524510375) (lf 116553870131228) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480325) (lf 7822338317239982850094) (lf 15906480325) (lf 15906480325)) (node (lf 679987) (lf 138546787516506) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 10604290160) (lf 140751985180760) (lf 11879456911)) (node (lf 134702322458773) (lf 1144040757645852700) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368581) (lf 963869282746941492) (lf 14564368581) (lf 14564368581)) (node (lf 1711436586065756220) (lf 17181728928) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269787) (lf 102262098051077) (lf 1153029269094957112) (lf 1269787)) (node (lf 4094009373) (lf 138549069316186) (lf 4094009373) (lf 4094009373)) (node (lf 17047339166) (lf 1144052852273938486) (lf 17047339166) (lf 17047339166)) (node (lf 3293463) (lf 6789095450437302304780) (lf 3293463) (lf 3293463))) (node (node (lf 88859811120685952419553286) (lf 138547525812336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670170696942895236) (lf 1144026463994478636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909355) (lf 1035940071327137868) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 720658413683654676) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006739467) (lf 9060057116) (lf 1153025968546758682) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 102262098051100) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 9371909855430677545006) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 124805308317708) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 9060483116) (lf 1153035864822644772) (lf 12013707411)) (node (lf 3825655861) (lf 837765198806204462) (lf 3825655861) (lf 3825655861)) (node (lf 14564384919) (lf 1144013269855240244) (lf 14564384919) (lf 14564384919)) (node (lf 17249067255) (lf 1022420481317765168) (lf 17249067255) (lf 17249067255))) (node (node (lf 33537050976269) (lf 113258623877198) (lf 1153030368875036732) (lf 33537050976269)) (node (lf 8523341883) (lf 954858784151683116) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 9371873833230728282170) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 8560081960708442816524) (lf 3391789) (lf 3391789))) (node (node (lf 3825606697) (lf 125354929586204) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1135024762163740716) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 963883577471844430) (lf 2056363) (lf 2056363)) (node (lf 3359067) (lf 1153012774004375572) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548871) (lf 3539291) (lf 6936804515414115024916) (lf 548871)) (node (lf 12416524455) (lf 95660598984732) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 7516930092) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1035941170838765646) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 102258473926661) (lf 1153040262198132762) (lf 9597722763)) (node (lf 62125695688749) (lf 963882476215304220) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893165199) (lf 1035923578652721198) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 1022435872064864268) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 139646903238700) (lf 8560081975002093977638) (lf 12013756563)) (node (lf 466997) (lf 98966650142772) (lf 466997) (lf 466997)) (node (lf 14430134423) (lf 963872580610506806) (lf 14430134423) (lf 14430134423)) (node (lf 17114783983) (lf 1044959919931719728) (lf 17114783983) (lf 17114783983))) (node (node (lf 105014166282395) (lf 1135020364721520718) (lf 1153049060572987452) (lf 105014166282395)) (node (lf 69823216705591) (lf 95665028186156) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 8486457139288823463994) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408175) (lf 7010609501709550452748) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3457383) (lf 828750302433181718) (lf 1335435)) (node (lf 12550791339) (lf 837765192095219740) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 7600869301964008489006) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 116555749523540) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787531) (lf 9060614172) (lf 936845490254381104) (lf 112709673787531)) (node (lf 3557187619) (lf 1026937269984591900) (lf 3557187619) (lf 3557187619)) (node (lf 114912791167120) (lf 7527109350565335220276) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800679) (lf 140754333843470) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 954862085975212084) (lf 7305757426680649449520) (lf 1237015)) (node (lf 105016045559979) (lf 954865386187817018) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 113257214492726) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 140754334220348) (lf 3547567) (lf 3547567))) (node (node (lf 10805821592) (lf 1026938371710943318) (lf 1153040265822011472) (lf 10805821592)) (node (lf 175926021685304) (lf 116553870131244) (lf 175926021685304) (lf 175926021685304)) (node (lf 128108608413863) (lf 1035930175722487866) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 792721504877281294) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3375481) (lf 7674692293861860409366) (lf 319495)) (node (lf 26941189349415) (lf 963869282075574300) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386436) (lf 7600896323561772761134) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992432) (lf 1035945569556414550) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 113260301967438) (lf 936853186835775550) (lf 7600842263877932630150)) (node (lf 101716973740197) (lf 139646433181724) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 9371864822732938641460) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693417238545760312) (lf 124806382223408) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5973155865) (lf 126452763508790) (lf 1153049059767681072) (lf 5973155865)) (node (lf 4094124061) (lf 1135020366399242318) (lf 4094124061) (lf 4094124061)) (node (lf 1736908) (lf 139646433181750) (lf 1736908) (lf 1736908)) (node (lf 3326223) (lf 140752723837016) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 1035953267547095140) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 102262098051116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 7896161338824648720460) (lf 128108541542568) (lf 128108541542568)) (node (lf 3162439) (lf 7674674275065304383502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 3359103) (lf 6789194537325686030362) (lf 1253509)) (node (lf 105015240155279) (lf 126450682740764) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 927837187193028654) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 1144039658134208608) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 139648581034110) (lf 7674638258362913259556) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 10603642924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 98963563429940) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224653501) (lf 1022424878559035428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10404224881745549475850) (lf 1135009369739460666) (lf 1153040264211398712) (lf 10404224881745549475850)) (node (lf 68723570810909) (lf 139648580960352) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556769360) (lf 8486421110491804434490) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 846764700271607820) (lf 3490077) (lf 3490077))) (node (node (lf 1035920284480454790) (lf 10603560988) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 113257214492716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1026932872743518284) (lf 1958125) (lf 1958125)) (node (lf 3424597) (lf 6936669407425293664276) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 7010609506107596963860) (lf 286739)) (node (lf 15637749925) (lf 112155286667292) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 126450683084844) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1035941171509903438) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 113258757996572) (lf 846766900637040676) (lf 10403045515)) (node (lf 62125695672361) (lf 954876376337989660) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412365) (lf 1035923579323858990) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 1022401787338113038) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 837765197128482862) (lf 1153022670817132582) (lf 46731190542357)) (node (lf 12416614552) (lf 102265185058870) (lf 12416614552) (lf 12416614552)) (node (lf 16577650839) (lf 1035930175722176566) (lf 16577650839) (lf 16577650839)) (node (lf 17249059068) (lf 846777891659677752) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805829775) (lf 116554675683333) (lf 1153040264614051902) (lf 10805829775)) (node (lf 140200551866543) (lf 837768490630152236) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 963872581281824826) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 1153025967607234572) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1044923084547358742) (lf 1597603)) (node (lf 837765199679471754) (lf 963865983540641820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107553867) (lf 810743597954924590) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 9371972926716181774420) (lf 8523735119) (lf 8523735119))) (node (node (lf 112159850864772) (lf 139646903238684) (lf 846777895753318456) (lf 112159850864772)) (node (lf 12148170899) (lf 117653784674332) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 837768492777685044) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1022420479438716948) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238889312262) (lf 98964972896308) (lf 1153024870511509552) (lf 10256777044238889312262)) (node (lf 103916399583387) (lf 1035930179480633402) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441764505) (lf 116554675683382) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 1022425980218163268) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 8926265434) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 125351036895276) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1026922977138868282) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408193) (lf 140748226936846) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3473785) (lf 1153025968278323222) (lf 1368199)) (node (lf 34637904994319) (lf 1035926877187244060) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980293) (lf 837765194645454894) (lf 13758980293) (lf 13758980293)) (node (lf 958547) (lf 125351037239386) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 10604290138) (lf 972885282389688388) (lf 3288473615)) (node (lf 99517816152213) (lf 138546787385372) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623812) (lf 9298086853637220974644) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 124807321747518) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 139646903238710) (lf 7969840217733447778360) (lf 14563877015)) (node (lf 68723570860085) (lf 116558836531284) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114521807) (lf 138546787385398) (lf 17114521807) (lf 17114521807)) (node (lf 3277077) (lf 1152999579327774732) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682161262724) (lf 1144039658738401380) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311491) (lf 954875276826345516) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108407095464) (lf 963882476886474828) (lf 128108407095464) (lf 128108407095464)) (node (lf 3342663) (lf 1153024868229808142) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384593) (lf 3473791) (lf 6936804518712649908250) (lf 1384593)) (node (lf 105015105872015) (lf 918836583665713180) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551566) (lf 954858784554647598) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056419) (lf 139646433362016) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 8925921324) (lf 7010591500505180471332) (lf 1204243)) (node (lf 31339772698647) (lf 10603937836) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 98963563479092) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 140752723410980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102265185853586) (lf 1026932874152804428) (lf 7674701321951836094524) (lf 102265185853586)) (node (lf 138551150198964) (lf 138549069316208) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 7822347331036307374138) (lf 811043) (lf 811043)) (node (lf 3260709) (lf 1044923083876270092) (lf 3260709) (lf 3260709))) (node (node (lf 2751782949) (lf 102265185058844) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1026937269984591916) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 954876376740692046) (lf 1941675) (lf 1941675)) (node (lf 3359063) (lf 846764700808478740) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1153025968144105492) (lf 1204357)) (node (lf 1400875) (lf 6040158236) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1035953265466703916) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 963886876006727764) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 8926265372) (lf 792724804620124198) (lf 13624369291)) (node (lf 11879694504) (lf 1026933971449659420) (lf 11879694504) (lf 11879694504)) (node (lf 62128917192781) (lf 927840484519755828) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443547861) (lf 1022418280012775438) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840614172431630340) (lf 1026916381478387758) (lf 1153049059096592422) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 10603937846) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 954875276826345526) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105598) (lf 1044959920468590648) (lf 2105598) (lf 2105598))) (node (node (lf 10671579279) (lf 1026937272199315540) (lf 8560226106682844512324) (lf 10671579279)) (node (lf 139650796044462) (lf 98962489376812) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 9298122885732774887482) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1153049057351761932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 303109) (lf 3457393) (lf 6936768487716607623190) (lf 303109)) (node (lf 26941055082509) (lf 95665028186140) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 963865983540707374) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 117654187360342) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 95668115922990) (lf 972878685319921720) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 117655261069340) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 9371783757939645825076) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 124805308399638) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 1144013270325116980) (lf 1153025970023153712) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 927853684028194892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 977398781112287384) (lf 1026938369496236086) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195149) (lf 140752723673156) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 138547391594586) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 918836583665713196) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1135009369001164858) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522881) (lf 7674593210272011567118) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598041) (lf 3219847) (lf 1153049058022850582) (lf 598041)) (node (lf 91277957880799342247591950) (lf 102258474139676) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906513101) (lf 9297996778346138517550) (lf 15906513101) (lf 15906513101)) (node (lf 974899) (lf 139646433230938) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 125354929856612) (lf 140750777221190) (lf 5436219409)) (node (lf 134702591025317) (lf 1144039658134208540) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 954862083492184116) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 118757994029144) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 963872583764852794) (lf 7969849224932702535736) (lf 12416458905)) (node (lf 4094074925) (lf 1135024764445753430) (lf 4094074925) (lf 4094074925)) (node (lf 17047404750) (lf 1135033558256894006) (lf 17047404750) (lf 17047404750)) (node (lf 3211543) (lf 720658413146783756) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 126452897808486) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 1026932871938015276) (lf 125908377247941) (lf 125908377247941)) (node (lf 892971) (lf 112157702963276) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 1153035863346249742) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646761) (lf 10604290076) (lf 7674692296060883664922) (lf 1646761)) (node (lf 8781505959783715651750) (lf 102260621656092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 963865984212058158) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 1144040757645934694) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 113258623778860) (lf 1153024869706203172) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 138549069316140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384979) (lf 1026919678603984948) (lf 14564384979) (lf 14564384979)) (node (lf 1720444884832141374) (lf 1044959919260631078) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15944730714125) (lf 954876379626373198) (lf 7969876248729490063420) (lf 15944730714125)) (node (lf 1564735) (lf 95661135872044) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 8486430117691059191866) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 6936768482219049484300) (lf 3260711) (lf 3260711))) (node (node (lf 3288670245) (lf 117658348077084) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 117654187327532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 963883576398102606) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 140748226986004) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1153049057888632852) (lf 1204359)) (node (lf 3154468899) (lf 138546786959388) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 126451354222636) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 1135023662652145748) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 126452897726492) (lf 828759099197292592) (lf 42334217805837)) (node (lf 11879645328) (lf 1144027563506122780) (lf 11879645328) (lf 11879645328)) (node (lf 114912791199944) (lf 98962489393204) (lf 114912791199944) (lf 114912791199944)) (node (lf 1040503) (lf 936826794463068174) (lf 1040503) (lf 1040503))) (node (node (lf 810731505810817156) (lf 1135002772535476270) (lf 8560118009296671146032) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 138549069316150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348761) (lf 1144026463994478646) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 1022431477239513148) (lf 3260675) (lf 3260675))) (node (node (lf 12819095695) (lf 1135023663256404052) (lf 1153049061109858372) (lf 12819095695)) (node (lf 4228358193) (lf 1144013269854748716) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 102262098313274) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 1153003977508569102) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3391859) (lf 1153022669743390742) (lf 1351813)) (node (lf 59927477723149) (lf 837768490630152220) (lf 59927477723149) (lf 59927477723149)) (node (lf 927853687049044106) (lf 95665028251694) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040714415) (lf 1035945568885276758) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938927759) (lf 102265185673274) (lf 936852087324147772) (lf 96217938927759)) (node (lf 33538661720085) (lf 125351037190172) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 918833286070501428) (lf 14430134467) (lf 14430134467)) (node (lf 1693418338862825560) (lf 1022424877887946778) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3825410071) (lf 116557158711350) (lf 7969930285327948841008) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 112160790151244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558312547387064346) (lf 6443188278) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3162383) (lf 140752723771472) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 126452897726560) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 102260621656108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258153) (lf 7896134317226884448332) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 7969786151448175050766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3441021) (lf 855771900465889306) (lf 1253511)) (node (lf 105015240155307) (lf 117653515976732) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758931085) (lf 7896125293534955274286) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 139646433362010) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 10604306544) (lf 140753058922600) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 138546787516444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449557) (lf 963869283820683316) (lf 16443449557) (lf 16443449557)) (node (lf 1711436586065690684) (lf 17181925536) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50029725442067) (lf 102263507779642) (lf 1153030368606601272) (lf 50029725442067)) (node (lf 8389107757) (lf 139648580960346) (lf 8389107757) (lf 8389107757)) (node (lf 139652339712158) (lf 7600977394952135344186) (lf 139652339712158) (lf 139652339712158)) (node (lf 3326231) (lf 6936669403027247153164) (lf 3326231) (lf 3326231))) (node (node (lf 127005338443943) (lf 139646903238768) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 954876376337989676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811083) (lf 112157703012428) (lf 811083) (lf 811083)) (node (lf 3244369) (lf 6789077440436839301140) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1812045835) (lf 98964972404764) (lf 8560181047596826542106) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1135009369000722460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448463) (lf 95663954804782) (lf 14027448463) (lf 14027448463)) (node (lf 1024117) (lf 1022407284762116108) (lf 1024117) (lf 1024117))) (node (node (lf 14161191059) (lf 125353251864620) (lf 8560262117887677497380) (lf 14161191059)) (node (lf 31339772813353) (lf 927837191353778222) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 9372080995515052818484) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953151) (lf 1130506872374657072) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279055281468424212) (lf 113258623926350) (lf 7969930291925018607676) (lf 1279055281468424212)) (node (lf 4228309039) (lf 963865983540641836) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 7896161328929044070458) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 1153018271025725452) (lf 3440941) (lf 3440941))) (node (node (lf 7046832169) (lf 126454441230364) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1144031961552699436) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 9298122896727891165262) (lf 1663147) (lf 1663147)) (node (lf 3391835) (lf 6789194534027151147028) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 7010591491709087449108) (lf 155659)) (node (lf 15637749927) (lf 98959536521244) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 138546787336236) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 113257214640206) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 102263507337244) (lf 1153049058291286042) (lf 10403029131)) (node (lf 62125695688745) (lf 112156629106716) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 95665028595758) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 140752723214348) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 810743599364210734) (lf 1153018272770555942) (lf 14161240211)) (node (lf 3825639465) (lf 927840489888661556) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 102260621656118) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783935) (lf 140749300326448) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805829787) (lf 1135020364855738446) (lf 1153030369009254462) (lf 10805829787)) (node (lf 69823216705583) (lf 1135002771930857516) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 954865383100809274) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 7674692288364302270476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3359083) (lf 846764700942696470) (lf 1597579)) (node (lf 11745452171) (lf 918829986595848220) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 7896017207143898185774) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 1135023662652194900) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 138547391594524) (lf 972874287273410608) (lf 79174300680324)) (node (lf 3959873587) (lf 1035944469373550620) (lf 3959873587) (lf 3959873587)) (node (lf 114912656949392) (lf 7600896326860307644468) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 124805308383252) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 98964972716084) (lf 7674692308155511570480) (lf 10256632912558071889926)) (node (lf 105016045559963) (lf 963872585442574394) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 1135020364117164086) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 1022424880303865918) (lf 3383707) (lf 3383707))) (node (node (lf 10805821584) (lf 117656670568534) (lf 1153049061915164752) (lf 10805821584)) (node (lf 175926021685296) (lf 117653515976748) (lf 175926021685296) (lf 175926021685296)) (node (lf 135805189808295) (lf 102262098362426) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 846764700405825550) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3408249) (lf 7969840199041750106134) (lf 581639)) (node (lf 26941189349391) (lf 98962086723612) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386380) (lf 7822257252446690033710) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510795824) (lf 1135024762163953750) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574581174406) (lf 116558836834388) (lf 972881983854805054) (lf 7600842271574581174406)) (node (lf 101716973740181) (lf 125351037239324) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 7896134304032744914996) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024123) (lf 124806919094328) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 8926396470) (lf 7010609525898806263864) (lf 10268893333)) (node (lf 8389107771) (lf 1144027565653999694) (lf 8389107771) (lf 8389107771)) (node (lf 2064596) (lf 125351037239350) (lf 2064596) (lf 2064596)) (node (lf 3178773) (lf 140753059471464) (lf 3178773) (lf 3178773))) (node (node (lf 810740302977712260) (lf 125353251962980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115941660810297348) (lf 1135009369000722476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 954875278705459276) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211591) (lf 1153022669206519822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 3383707) (lf 6936768489915630878746) (lf 1384581)) (node (lf 131404458762415) (lf 7516635164) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028197523471) (lf 927837188266770478) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023651) (lf 126451354222688) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 95666437472300) (lf 8560081973902582349860) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 102265185058860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 1135006070466101300) (lf 14295802005) (lf 14295802005)) (node (lf 17249050813) (lf 936838889090973732) (lf 17249050813) (lf 17249050813))) (node (node (lf 102815008776339) (lf 1144016568860000314) (lf 1153049060304551992) (lf 102815008776339)) (node (lf 68723570745373) (lf 1035953269224816740) (lf 68723570745373) (lf 68723570745373)) (node (lf 827491) (lf 918836586081779770) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 855771899526365196) (lf 3522845) (lf 3522845))) (node (node (lf 1035923583082487942) (lf 95668115193884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 963886874261880876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1035940071998275660) (lf 1941731) (lf 1941731)) (node (lf 3473749) (lf 738678309751390228) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 7674692292762348781588) (lf 548899)) (node (lf 12416589993) (lf 113254932512796) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 7516979244) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1135020364117442638) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 117656804573212) (lf 882795697656070180) (lf 11476787339)) (node (lf 7583703085) (lf 963883575726948380) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 1135002771931398190) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549861) (lf 124805308334094) (lf 16980549861) (lf 16980549861))) (node (node (lf 46732801187861) (lf 918829990421299246) (lf 1153024869840420902) (lf 46732801187861)) (node (lf 101716906541208) (lf 113260301500470) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804116066455) (lf 102262098051126) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059068) (lf 1022420481854636088) (lf 17249059068) (lf 17249059068))) (node (node (lf 12819112095) (lf 116557158809684) (lf 1153049060707205182) (lf 12819112095)) (node (lf 140200551866527) (lf 927840484519739436) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 8412679170193105797178) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 7969930265536739541004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 140748227002390) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 95663551791132) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521091) (lf 9297969756748374245422) (lf 6107521091) (lf 6107521091)) (node (lf 8523735087) (lf 1035944470044786772) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 139647037456412) (lf 855785095008075832) (lf 1171471)) (node (lf 12550824099) (lf 117654187327516) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 837768493180338228) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 1022424877485293588) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 1135006070465789957) (lf 7674701315354766327856) (lf 118208171532435)) (node (lf 105015911276699) (lf 102265185501242) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311374647496) (lf 1144030862041055286) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260681) (lf 1022431477776384068) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 125353251864666) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 7516635180) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1035930176393625658) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440961) (lf 7674584203072756809742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3506553) (lf 1153029266813255702) (lf 1630343)) (node (lf 34637770743823) (lf 98963563118620) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980237) (lf 8412553062806469427246) (lf 13758980237) (lf 13758980237)) (node (lf 958515) (lf 126450683084890) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 10604306522) (lf 140750643003460) (lf 5435957263)) (node (lf 103916265447589) (lf 139646433230876) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 9371873829932193398836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 124807724400708) (lf 2072827) (lf 2072827))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 8560136028093227171896) (lf 10805780629)) (node (lf 33539064438813) (lf 116558836662356) (lf 33539064438813) (lf 33539064438813)) (node (lf 14430101663) (lf 139646433230902) (lf 14430101663) (lf 14430101663)) (node (lf 3293461) (lf 720657313635139596) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682362613892) (lf 126451354222597) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377182403) (lf 963882476215304236) (lf 125908377182403) (lf 125908377182403)) (node (lf 909421) (lf 963882477960216652) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 1153025967741452302) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646737) (lf 3506559) (lf 7010591495007622332442) (lf 1646737)) (node (lf 131404458746023) (lf 927843783054671900) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920480632667160590) (lf 954858784957300782) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 1144052852273938528) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 102263507337260) (lf 8560118002699601379364) (lf 1543675923)) (node (lf 30239992635415) (lf 10603986988) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1135006070466150452) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 1022424878693253158) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853578) (lf 112159112429644) (lf 7969849227131725791292) (lf 102265185853578)) (node (lf 16912982202) (lf 139648580960368) (lf 16912982202) (lf 16912982202)) (node (lf 1876195) (lf 7896134307331279798330) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 140748226920460) (lf 3309861) (lf 3309861))) (node (node (lf 3288670247) (lf 112160789856284) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 116555749425196) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 954876377143345230) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 936836693356052500) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 7969930269934786052116) (lf 1335429)) (node (lf 3154485291) (lf 6442811420) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 125351842578476) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 9371909876321398472788) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 9060483100) (lf 972868789715271718) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 1035941170838618140) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553310987325458780586000) (lf 954862082686631988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443547829) (lf 1022421578547707918) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840616371656237060) (lf 1035923580733145134) (lf 6936804530807277813808) (lf 83418980840616371656237060)) (node (lf 34638710399003) (lf 10603986998) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401685) (lf 963882476215304246) (lf 5973401685) (lf 5973401685)) (node (lf 2105596) (lf 140749837197368) (lf 2105596) (lf 2105596))) (node (node (lf 12819095707) (lf 1026937269984591879) (lf 1153035866970128452) (lf 12819095707)) (node (lf 139650796044446) (lf 1026919677798285356) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 9371909862027747311674) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 7674512145478718750734) (lf 3408183) (lf 3408183)))) (node (node (node (lf 565253) (lf 3482023) (lf 7969786155846221561878) (lf 565253)) (node (lf 33538393350157) (lf 1135002771930857500) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 95663551856686) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 117655261102166) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593105863934074886) (lf 98966650789940) (lf 1044936279357980728) (lf 9961593105863934074886)) (node (lf 33538930286629) (lf 1135024762163740700) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 7600977391653600460852) (lf 14430150867) (lf 14430150867)) (node (lf 139654554501334) (lf 1022424877619511318) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963857191877664902) (lf 102263507337270) (lf 1153029268558086192) (lf 963857191877664902)) (node (lf 9224227824150620029082) (lf 954875281792467020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311374549144) (lf 117655261069366) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244301) (lf 1044959921408114758) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 138547525812314) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 927843783054671916) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 1144016568390123578) (lf 7047274597) (lf 7047274597)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3375485) (lf 792721505682587674) (lf 598057)) (node (lf 91277957943850287122169870) (lf 112155286749212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432077) (lf 9371783754641110941742) (lf 14027432077) (lf 14027432077)) (node (lf 811091) (lf 125351842578522) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 126454441484390) (lf 972891879459455056) (lf 9731956877)) (node (lf 134702591025301) (lf 126451354222620) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 9371900851529957670964) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711436586065756268) (lf 124809066578008) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 102263641866298) (lf 8560145035292481929272) (lf 14563942553)) (node (lf 4094074909) (lf 10603987034) (lf 4094074909) (lf 4094074909)) (node (lf 14362984606) (lf 138546787516470) (lf 14362984606) (lf 14362984606)) (node (lf 3227927) (lf 6936651388628737638412) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1135033558861054054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 112157702848556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909411) (lf 1144026463994593356) (lf 909411) (lf 909411)) (node (lf 3440975) (lf 1153040261392826382) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7379454317793767374980) (lf 10603429895) (lf 7969840201240773361690) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 102261024309276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 963865985285799982) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 1144052852273938544) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 116557158711340) (lf 7674701308757696561188) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 139648580960300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384967) (lf 1035926877858742324) (lf 14564384967) (lf 14564384967)) (node (lf 1720444884832075838) (lf 828759095103651888) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 33537051025429) (lf 963883578881130574) (lf 1153029269363392572) (lf 33537051025429)) (node (lf 4228341815) (lf 918829986595848236) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 927843785336537146) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7010555458514021908492) (lf 3309863) (lf 3309863))) (node (node (lf 3825541157) (lf 10603937820) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1026938369496236076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 8412679181188222074958) (lf 1859755) (lf 1859755)) (node (lf 3277145) (lf 6789140490831622602772) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 6936669408524805292054) (lf 1335431)) (node (lf 3959808043) (lf 139646432804892) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 138546787516460) (lf 14564335817) (lf 14564335817)) (node (lf 7584211047) (lf 1144030862041104468) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 7516422149) (lf 846773497706807344) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 963886874261880860) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 98963563135028) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974951) (lf 1022431474152505358) (lf 974951) (lf 974951))) (node (node (lf 954846693886673028) (lf 1144009971790233646) (lf 1153022671488221232) (lf 954846693886673028)) (node (lf 94905178115550791936065562) (lf 139648580960310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332425) (lf 963883575726948406) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 972880880249536572) (lf 3293443) (lf 3293443))) (node (node (lf 7010483411371519295630) (lf 1144030862511161428) (lf 1153035867104346182) (lf 7010483411371519295630)) (node (lf 4228325425) (lf 102258474139692) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777095) (lf 1135009369000984634) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 8559982882616152113166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3424627) (lf 7010609507207108591638) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 918833285130780700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1135002771930923054) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 117655261151318) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198828687) (lf 102265185689658) (lf 972880884343177276) (lf 113811198828687)) (node (lf 93091568025198314593337380) (lf 126450683035676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 918833286473154612) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338862825528) (lf 1044959918455324698) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5972893719) (lf 117656670355510) (lf 1153035865627951152) (lf 5972893719)) (node (lf 1548349) (lf 113260301598798) (lf 1548349) (lf 1548349)) (node (lf 1558312547386998810) (lf 125351037190198) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3211535) (lf 140751448006736) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 8926396512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 102261024309292) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 927853679867445324) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227973) (lf 8560081961807954444302) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3473789) (lf 936836693758705690) (lf 1384583)) (node (lf 97318524510351) (lf 6040240156) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480269) (lf 918829987938271278) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 1144052852273938522) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 138549069389948) (lf 7674593222366639472676) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 139646433361948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368533) (lf 9298122882434240004148) (lf 14564368533) (lf 14564368533)) (node (lf 14020088513050675347516) (lf 1022413883442593828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738724379) (lf 102262098051079) (lf 7969930289725995352120) (lf 50031738724379)) (node (lf 8389107741) (lf 126454441230432) (lf 8389107741) (lf 8389107741)) (node (lf 193520556769360) (lf 7822338323837052616762) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195163) (lf 738678309214519308) (lf 3195163) (lf 3195163))) (node (node (lf 127005338427555) (lf 139647037456496) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670172896167501956) (lf 113255738097708) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 811051) (lf 1135019264605683788) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 6936651393026784149524) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1812062219) (lf 98965106622492) (lf 7969930273233320935450) (lf 1812062219)) (node (lf 1450033) (lf 1144016568389681180) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 95665028546606) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 1022413881831981068) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 8926396460) (lf 1153049058962374692) (lf 10403111059)) (node (lf 3825655861) (lf 954858789118050350) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 918836583665713206) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067247) (lf 1022424879364341808) (lf 17249067247) (lf 17249067247))) (node (node (lf 1279055281468424204) (lf 1026933973664432206) (lf 1153035866433257532) (lf 1279055281468424204)) (node (lf 8523341879) (lf 95663551791148) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 954865381624414266) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 6936804511016068513804) (lf 3457325) (lf 3457325))) (node (node (lf 7046897705) (lf 10604118044) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 6443188268) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 113256140849230) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440987) (lf 6936768486617095995412) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc2943c66b066920ae31086f08bc720ac2f152858d8e1a9c37a47218e42216290bc48f0c8d1ff6365886510d21c9c39088570ffa485c2e986dca4731b2c215861124714a0e11285fea5030abc15884350bfd496e3658811248a1fec37887270c96496a93fc8670ff54916365853f0a7a1764922527d8d921bda93dc06f24f301cc0d152779016158a93ac62d0ded49ce42c885b0f5949c635486f490231b1c43288690e4e1c8442b87fd24e11c8e3918810a4e314fc29e85d30c9a1b5a937c6210d521bc2299c51509e514be29780730a650a6625c84bb005d0a5614c806d052949b63fd8727105e191a21dc62f0d921aa41c486f2887310ec21c802ea4d71b2436b9269a442499e36486a50c4e1bca932c5710c6a0fbc35a85b0a4c70e343855261840e08042c6525f8ae215d40f148278e4e209c2f1525d8e46200a92dc8570dad496630892578d92494c36b925590ae1c9c3fd886523bd494e216862d0d92192c32686f1094614ea928c85b0ff948ee302862124761bc221ac437086a00ba927c6f10947128c3fe524d805605aa925c679249302541dd8107005d491e1478644a48b194c37852438ae615d401752418d4e1bc23e9c8370fa548fe42c885b106148f68d5882ea47710ac364923990d21c843fe88650e4e215c36b864d0a7548de31092358d921bca919c28f0c8d48c630c85fea45f15bc34786170b1948b642b922b8e4e21943785229837207a2913c0bf044a0e2c13c5225844a09e2911c2850c8d48869088864a43f212c411521d842e0a14129430d861a178a2cec3e30b39486e41288370fe548662f18801106e20aa90bc6cb0a76193436d5215854e0c62378c6c90de1484e3fd921190ce215a3c3c8370f0d483e0f0863703c91cbe416872ea41b0ecc1f942e7807a08040d881ca85bb0b7433282e6a41703940d5520981fa03ec33c520785520cd2869c4f509f219e2868d0d121a60ffc86b50d18802102c86852058076054403b52038b4a105c8f75201836207240e391ff8d2e0b828fec1b1039147ee17082dd0d2e08342e451f985c21a642c183daa3ef013c1db843307e146a623f91a8a3eb18d421985fea3df01348f751f381f204728f8c0f902a204728f7c1e5005a0fd28f6c5090a0619e28f5c155034147a620984750949479e381839707320cc431b8276a3cb013c20b8076a3af437432090d8a39b1c0c85551cb8ae21b443588678a38b10842e540a78072029a3b4c8550ed146be02691aea363080402681b103c93dce06f80e51ee546be0f2801700ed00060058003000201641f287290f8b214c3e246df8e4e215c36f51ad8d8e1e743d287270e46215c401853d0a7e19342e986de9ceb0c7c32d85409c8b1b3c30b868f0dd938be21080769bcf379c36f88570e4e1e7441d83190bbe19726f3c5d10baa197418c8d53907e212c3d04c8d80d614c24eac4ab0a2a13c2148c2911cb1274e433879c939f47642af482990ce2022251c72110d1127624e806f09451e7e8b48f85088645b23c4c48d0ac50a4656b8b6b1cea275439387ab0522056c0af8daf0da61e7c6a9833d044a32341c087888f3f0dd41c58c8d0f1330743b1c28323590a4673a8ad713aa1c9c40487ab0ec620a41488dae8e371b243cf87a50e421c8c43488030de2176429f42918d92273c4e9834506f6158c2b0817d02fe0e9c1d2840b0286034c0fd80590e5a1c6c3c487dd1bce0a44317821f0dee472418e4de781a61b248e2809d0a7e10b424c48299cea2b5c4ea872710ae20a47228e72905339d456b89d50e4e1f843d58e2f1bce354c37386c910520dd48e688690e421ff48d84d53855233dc6a9835706fe0bec1d24e2f8cf61a4c3488cf71c5e1484256810f099d379e3698ad713aa1c9c3b18de7067e0da460e91af19ed379e56b86ed23ae379a4eac8650ff61b248e586f50de20dd42ec89d50a7e057c6d751e385520b928e2c21b10061c8c3d287fd0e4221a41a1837b2389162e2b7858aa3c31d5c4218740a3bf1b24316842d0de2194c29d51c58d92471418c51dd90e2476e1d387258e4a1ed28ecd1ab1011379e56b89d10c361b8c6f38c1d218602747c580df0159475e1ad8c1ca3ab1b742ea8318a3a70f340174e458d92391460e51d18ade0f542c951cf8d12184c1b186d8a39b1b2437a91cb8d52354a8dfc31b0c9e46fa8e4c869238f216c3cf51c58caa1bd28d7c17d02fe043c04e91aea3870a8c18c51c1891a157a8dfc31d0baa1b62706c6c90ff61ff4393872110ae21a436b85cf0de1275636986c90de227542ec862f0a7e32340ad8225067920a63698e0d06690c3642d882886170c34038830aa37b0abc0f251bb8a361a848dcc683060a1b028dbc6cb095a14ea8dac2830c5e0e041d186f323671eac8d5c86710c93836369833702b6307436591ab1ce6184c72288570e4e1fec29f8e0d0a79391630986dd06ce2b5a706c42d1c1a176436584af0c9a194c72286d710ae1c9c43286f10a9a39d28d5c6d3066e056c36591ab236314fc29e842b095a46be6f385431c5d46ae60e8225191a1fec39387ab050646ac56b91ad86b60e9a8d5cc8d06fa354a4eacd530d520abc4ea86f50de20dd41c4861d0c5a2dac6468e0d044a02fc13e8279040607920d3c35b013a05fa0d2c1a500d6069a8d4c3b707f1171603580710539170e2e180750b89) (ReplayFast.packedGroup 6 0xd40e141bf806a06fa1e2c03707890f0e01b83c2878f00dc1e340a38062028a04fc031013d028601880a08257010c0954129808604a2096c0430259049e0218126822b00cc08a40b1808202c205ac041016902e602080b8816f010405b41d7808a075a0ecc04503b1075602281d4822f00cc08b43c9806e0f220edc04503b5044e019811287cf011c1f343e9808e0fa21f2c04707c90fae02383ea8deb1b2437a459b8ad2166a3bdc85b0ef51f3e42d87ce8fc7216c3f1480790b62052398c8670e611fb6433881e8f97219c3f6479590ce1e52008c82d00211f0641687c08eeb20b43ba476d905a1db239cc82d0e711d0e41687428f9320b43e547bf90861efa3b9c8430ee51d5e42187568e97210c3a547b790861f223c9c7b70f251e0e3db87828ecf1edc3b347e990261fa23b2c8130ec9178e41b85e28ff320dc41a43b190960ec23f2c84b10911e3e425878e8fbf212c3f247c39096205a3d4c7a90f851f363d487f88f7b1ea43ef47b98f521f323bbc8070eed1dbe403876e8e33215438c477190aa1ef23afc8550ebd1cce42987708cbb210432e4731907619721d8c7b90761016639980588e571cc402c47298e56016238ec72900b1004638e80108e3f1c7c00847198e32004293ac6c924e90c66366831886431b34190431b8d9a0c6a18fc6cd063d1b5e36386d68dbb1b1c36e453f8d9614fa29dc6cb0a7514f6365853c8a831b2c2a0457d8ace15f2238c04f08e14c660249318a53b012494e5229809a48a2907c04d241d4cbe07080a6a4c315bc930520d809e4832913c63d244d481e3699206a353013c8d451fd840247f28f8c03b23e1480e1039202a3e700ec8f9532d810e029a0f0c04d03c1078e02681e283cb01340f241e9809a07a21fac04f07e90fe602783f887e7013c1f943f1809e0fc21fbc04f07ed1c2e368870a83cf01340f341c9807a07228dec04d23790cf6369833c815700e405543bd8ae60ef2090c03b0241047e01d811e823b00ec08e40c5809203122d8c5710b6104ce0258132826b012c09a4137809604da063c049018d030602480c08187012406140a9807202a2056c039015904c60258130824700ec091458d8ade16322c8c56f0b2116be2b885ae8b5b15c42d645ab8ae216aa2d4c5710b51071e01e81c6839f00f40e741cb807a072a0e6c03d03990f6601f83d887af00fc1eb43dd807e0f721edc03f07b50f7e01f83de866b1b4c19a43378da60cda19cc6d306710cee369833aa39f1b1c8e7458f8ade163a2c9c56f0b251bb636786eca4bf013492f532b8182023c048c0910bfd4ca68a291430d76447a5c3d32905120a3c5c35329991e0a0c60f532787ea15cc1dc8678a64b19e4084931ea64717dc1158229264319e425ec4bd097e00ba98fc5f70bea025c921531da206445c1769034a637189c2cd447188e20edc1f953198122030a98bc049009a09da98ac60f037a08fa989c427091a11b2988cfcf04964442987c4b709d54c360ab81aaa61705641845309803600740b546df8d8e1b7a983c5690c561ab49834865870e2192951c56510b34a8c42c530783a6166a432c62f0f3b1b1c43247278e4e1e72982c6850c161b6636386d89fcb4bc47f253038f221dfe41b877ea6030dfc47652ffa1ea404c15d9150a5fb10b48db52fb82ea3aea97cd1b3074944260e99108a5ef087c95846db8d8e1b6a8e1c21f23854bd67fa81751edd4bce7fa8f6f02ea418a908c4af0a79219636c921110c945c697991708fb320dc3ec52f38af245a2978cf6502ea416a36fc6df0f394bbe4318725074549a636392690db14bb63cd92e890330afc40c88370f214bae10d834325614ba615082fb05e51ed63da865d0f6e21026a9cd530cb94b7696e8058a5cf43c42bc915aa5cb274c3d548239046212c3eb52e3906e2062059c04101651cb6421872d00b14b3696680588fef01643fb81bea5c3205c425885c8feb1fd43a9c8530ea54b7e4128800907b216c41e865c92f3119427789788e9321543a452dd8e6a1caa96dc0ef02511e664258798a5b30d5c5cdc35b173520fe425883f0cb91e3642d878c8e7b214c39e52d78d5613c490d85988e6b215439a52d581ce01da969c73510aa1d52968c0430eaa04a2967c3bf09991fde3b4872a8e5f016439787f6a59b1cb442187dca5970ad418452c98da60dba963c04904f91dae421876a939b272c4e68076900746cc1d146f982b201da0b7c6a7095e14f440188130f4a21bc18e85db0df105b60b7802302d94b168db86870ba61b5a961c07309494b06309835d0db94afe15882af0869498e368863b24c51e9e3d387b710094af636886b10c661c2a95dc6cd070a49c2414c5630ff720a43fd46f78d960dec37b5287a50e1c2a3f8c84b0fe139d6366815f1ce94ae63db87a68f371e6c412c83710494856366838524292196432879d0de71b24379865506314ade4058560a56b274c42b52b384fe09d2958c6cd06ee4852957c0e9094e4ab603a829ca55720242b152a98cea17fa953c18703494a963049232a547216c40552a190ae1f5643387d48b3b15a42ce529f8d4a189c378529d81b6030a922c3e30b3120464089244a537171494cc20f06254a5e1ae929585060e9a949c41d00ed4a46257853aa51f1cbc02c528d841a172a945c5a50b911c9e3938778a4b7188492d52898ffa)) (q (ReplayFast.packedGroup 6 0x1d02a72c58707b5538e0828678a9c303bc08942db841a00a490482db29bf16140e554dd84020782a6dc4ff026953662d085c8a9af13b429854d581f2047aa69c0f102ea044aa68d4c30145533e23a850b07e1533604380a8a997160c2e654c9812605aaa63c2ed035e0762a62c07b01660284a61c7350e7d5306088946d025152fe03d80b4a97b137c08f54bb894a52e60358536a96f160c27083daa96b021406b80c28de746ac4e986f28ca3194432c94b3a46a52c68e48318a95f08240e5546b887251aaa56c20b039152ae15082fb057d52a63a0875702514a4e01f9292a94f1f9435f54a58d42146c27854a38d320a6427554a18b9e48d2a4fc7311089379e1538de6a8bf517c1d152e1a5c215eaa4ec6550631526e06690a4a93301fc0595497819e3e92a4ac033006e00d47fc549382a20b92a48c07300ea0c42a45c06d2915523e036806b062552360a58310a91701ac188520188224802a44c7e510d506fe0d781be9d633ac415e8eeaa90f0d041aa83571415521601380a6a90746348b2839f228552068ec8562a5531b4c112863d25520ceaa3fc2a9275f0cec9d78336a8fb054c091547ba4421b72a3cc09d030151de91086daa8eb145408784ab099d49c69388278a8e7037c0565471829204daa37c0d9018d51b63a48754a8d718d42ff5469810e05aaa33c08d02d5519606b80aca8c718bc91a54618d260da415486ed0bda0ceaa2fc77b0f595176346945b85f60a84a2cc10f0581515e2468dcea8ab0aec7b1545383f24a3aa28c38d044a498c335833ca89f19f436d544d866e0ce433585f30e15512e28a8560a8930d141ad8bc4a88f01ac14d5445844a0cf2a21c10f09a151063178c86a87f0a0c855543d8d3a1bd2a1dc1070982009c0b553cf871a4f3aa1cc80d0ac150de28d85211c2950d69918334a8670bec1508355282550c630886dca85f03fc099542d8ca6176429d542b9aee12346b35429834a05b483154278d3a5002a12c6990cf1508e035811ea84318d435a83ef0b51507e21185cca83b06f4345857ca8370d3442054198c5e49f29e9c6930dd94f469e893d30dd9505e246905ea82b175436c5413837a0afa9f9c61127e550463058613182d503e256853ca81b33042468ccaa8170aa49919206a8131c8436c540786061b02a02c32b0cf1500e1af90c2a8031b5c91086f4a7ff4c8c19d53fd8d2e162a0b7c15f02dd4fee33e86d6a6f71a249bd53f98c260d9c11f53f7828e04c29fac1d304a54fce3098bd6a7e31ab40e993070f371e6c17953ef85520cda9f6c22b06714fae2d985aa86cb0d9434486daa7d31f9436053e78e62215a9f2c07500e214e2299c4ab0a654f8e33e933ea7c3484c96d53df854e0c6a9eec14d026d4f6e06f846099f34f6c67c834b1b694f6e1b2835319614f663c9865ca7af10cc2ab53d580da01c40d153d38bca17b442453d18cbe199438585f306694f3e31d822510914f3603781a8a7970a0c1d153c98d320b829e3c15506214f161af86dca78701ac25353c185520b829dfc32702d94ef60a48130a7771d2439453b980d614e29dbc34304360c729dac63d0bfd4ece35385150dea47642b053b1855219e29d7c22507314eb636a8716a59b4b3424c53aba4ba21bc37a53a18d3a4e829d4c8690e421b5a9d3c60b0d0a1b5a9d2c22904560a629d1c089014d219e2568866a74319f49cc539f8c260d7436c53999c1a14ec2e985d9245a1b5a433c68710ce383429d886927314e7628d8560a73746ac29d93998bb21bc29cbc5b307c216a29cad25d0a7940f68ae84ef20794e3e2d485af0bca18dc930938f03c14e4e91086d8a72306d40e3538f836216329c6c3b307e14a8e99f848d25454e2e95a831aa71318cc3588415084616a29c3c83f0ffe14ea9c2c6330d6216c42d482070b9902ee11380bb04f14e0e0988510a703436486a84651f594dfe10381e0a6fb494429d537b86ca1b629bcc3c30f5201629bbc84b0d7a4dd63f68844a6e7436c86a84ef205d4dc639087ee87a718641e9858aa6df089413e53478c2e4d1a9b6c08d01814dae3908846a6d3084c2e353678cfe16dc35f53658a2a219c95b53638fca1ffa9b0c27904f6088c0f2535f89e24d763f887fea6b7089419a53598ade0f542759357a41204729aad0dd21b61aec85c535390d249448db53518c261b62433d2510e42219a9a7c7190e7d4d36095934b8ea61c729a4c6950b154d1e347858aa68b023406153438ff615829a0c4cd10371fa440d533f8c221b5a99ec6190d2a0f542c5533ba4261b6a99cc67d266f184496d92130dad4cd630d86eca66714842af533181ce068a995c4f70a6d4c6e391855ea5b712bc96bc42b0a754b162a183daa58310b429d52918d02148435e5287885614fa938c0d900ed491628d86bca43b08442e547d78fae48463f884f0a4030ecc1fa51f98a2e1af28dbc42b236d479e0cb91e6a3ab00fc8fc4de78d8e379a8e1c6c723a946fe024932aa36b15a496b4e75885639d20b7c6cd02dd219e36392c490b700f490048558d8e46fa429c6c92369212e355924490931b4494348438ad24c6a420c6cd238520ee02192da906f1b2490848358d964a42416c6c72581207e0a58308902f189490e48158d9249c2409c0e105390c76366831c8af7159c2bd4111806604422ccc5690b31070601a81c08387) (ReplayFast.packedGroup 6 0x15c403980710b8d536e03681aaa517137ca3e51ef885a14fa752c0e909493a8e310927c932f105c4cb42e780860b9c7ce472f8e5e14a2495c5e50bda09e2173d28b008a3edca998fc7008e3f4c8f785a51fb20b9c35d8fd68a1f0aec08e8f9885cf01147db8ea31d4a011c7e991ef0b4e0b9caa494da85cf011c7e980451f6e47bc2d28fd90b4e4a2c2878ea51d46199434a953305ce3f1c7d886bb1fae13542728fd112563e628f7c0451f6e011c7e98ea51d4657340f280290372574428391ef026957460238fd3008a3edcae681e50052536c7eb928b0a1e1a54a998fc70d763f6420b85c8a9b70534a6d55cd808e3f4c03a80712b9a3f5c27f83f5005604d2ae6c0451f6e08147e382072b99573e07b811ca517011c7e9850b008a3edc0238fd32516052c0a691ef1f8e57447eb528ba516143c34c80451f6e011c7e98ea51d46575a945d28b008e3f4c20a841100e6143c34c84eb096e12ec09a528b80e6143c34c80471fa63a9475180f725163f1c16395d4a517143c0238fd3082a01d403986992ba5265e103928a8a6b0ecc1ed450f808e3f4c28580451f6e011c7e992031fb214d47eb850f00e601d435d83111f8d143e29a8fd7008e3f4c0228fb724063f6428781350296573a287c50f005603dc7cc95d90d2e0f6c7e884cb132e1aec2bc8fc705aa3ec2aecc0451f6e54ccae74535808e3f4c0a684150a6924ae15d85791255143e0228fb7008e3f4c7528ea30a1e053427f84152baf04d401595490b4e0fd2ae9c0451f6e011c7e98ea51d46574c0f28029037257562838134aba73f5c0228fb7008e3f4cae8c5a52b9b1aec7ec450f9f5a05247eb80451f6e011c7e98ea51d4657342d285a71fb2552409881891f9e143c9e395cf8d763f1aae6c0451f6e011c7e98ea51d465734015802902020794283807507e957360a480451f6e011c7e98ea51d4604d40988507031206e47e781e50a1f080c1028fc1073e3f1a283c5070a1e19e28f7c07300e247baae5c20503c9572607b81470269571e0d881c6a94b12bca52538f8cd619942c583b3271d5716157822906694dfe2d8937f0b51570e2c9820d0b15316624a849118b157060a991f28af719fc2bd53db81ce4f6aaa8c5210d3a55442b055bf81ca4c32adec4af0a814fa61bf881506064fa443555bb82aa0c4aadcc6a9246948ae9158844946f28dc51a55b7832e156aadac5710d6a5092ad9c45d09d556c61b493d2a84b12dca1255af908a1b02ad6d3930de14f660de93d8ab5712bc9995399895e1a9c9cc484b8ad2212aad4c2fb21714cce36b921325811fee3fd9332ab4f4e7c91f9246ab431a8428d86d714734dac35e4a379462569c5168a371472146c50289e70aa628a424895a10abd569e51b8a392b4b15444f355a380520782ad0c6090922188c40787f92465567e85290c5073e42ca9bbc6230ad216e49bb47ed8fda215aac6c85f0ff2190aaaac5bb0d7928deaaa86210de221a439093fb146e21c4392886d0ff21bbc38a958d067e0da45028a21051e0c141d5558d8c42391451985bb2b1956760438338a3eb15c48fa559b90d61f9435e5599a57221c491a51d18d2a4742acbc5b50c3e491aacac6ad06064d9aac9d1ab10295646417958fa35655a2ac6d2471409562e91a85db0631131e3c787e5107e0b0426386c0ab131afcac3c7e510655616147823eab07041c26052478c12491aac0c6bb099955fea449234a7b352ac15093d8aadf0a8439846b994621ae4ab7557da58255ee92e88610db955e6909853caaef0c0c1bb92eb25cb4b941d146b98d0228ac2a18a27145e1ae451a5575851e0e8a35cc4950c0e193496b880124fe1fe44048a050abe0a3c35c8648aae7188430384950c8555c610d8318aadf19f451b556d8b664cf2ab5c37f144555a631095678d3a1bc2ab2d55710d9558e15491e305be054408f55618c0a4f12403c8071061529ea53886aa7f718149fd555f8b7615f4aae86be8af716ec2bd555d900e211aaadd1ab246955661a986dcaaaf1fe432255558d52288aaa9c689069a1b62aa8d1d90de1502e369940aaa9f1a1c36b42918522399aaa6d2092a6d552e09a95498206040433c40d7810a035c05355478f721d123dbc0cf01421cdc3db846507c95516a97871caa87132caa0c0ef022954fe2f285f108c154f622f844f0bfd54ee1578229067554e61fe83af0226542c1e15537829e047aa9ac59703ad54ce0a59531840a0c3aa97c753024d54b601880d30e39114e2bf845307b154ae2d084fd07e954a6014802502e1549e0aa80d92525549634b8592aa471ee43ae552189960ebc1e14d1387020de41be8d128e770f0c3d4873aaa2f545c2e5551f81d2129aa8ec457094d546e07184a4aa3301d4a8bc0710a6d511e0389446801b049c00681d4a9a301fca689498aa2b05540d55513882e0fdaa88c1572a12543e03781aaaa1b148428d8be6aa171ea43a8550982ae14daa83c9d32a0b1eac1d255038846172aa80c159062153fe3a9883aa9fb01d403684a4a9f7039414d8071035553e606f930ca9ef137c29c54f588061cb2a79c075053553c630294ef8d120d6436c44598ff21ec2225c44b08b217faa76c1f7006a010c09e928e89c3050c07784ef0255135626a84e10cf1539e09d80ef0226539c05954eb820a021c1958170a9d30ab418754e78e96))) (q (q (ReplayFast.packedGroup 6 0x1ea609d80ed00520ebc26587512a860ad40e58577078e0c1c3dd475181da1d1c183c7532c5d0b6e27082db1ffe108c18391230ea217342bb83af0276010c092803300a600a438e80590f8a1ea41e283c7087e130c42d91d503ca0c4498e51d588461654a6b83e890b7108c092806b02b2445c98e82eb03ca0784890859504da0f9c7dc846308ca128489344e188020ff4894830722450b6e7ff813b008600cc02982db2252108c1839123075e216c3a880590f5213842bb83c7098614ba3a8c01d002a1d4242dc4230086014c076801d002a13b40958759251e1d4606480770a53055c84f44e19ffe0b6ca0f9128860f108c014802b29ca161c0e582ad2616475216dc13b01da00a401584e10eaa1d2416d912329ca161c26181cb05fb0ad408a42db89c21d543a4813b060e550c2bb82b50395015e09d804300a6008c210841d224e448ca9696311ee9014e01481eb00ae216c81a968f222e07dc0ff90e32256014c20b8423083a4494894912305b63ffc29482b505fa072c2bb830685b75a3c88b81ff225607dc87181f1220607ac0148efb1dfa0b6a029d68f222e07fc89581f721c607c488181eb00523bec77e805305b71d4416d4053ad1e445c0f8910303d600a402981e48ebb4784093430789960ebc27095ef078d014e015968f222e07dc87181ff22564f24a7291231ffe07c4881885b206a1694892805322520c1c294405380565a3c88b81f721c607fc89593c929ca448c0f891030b4a44941d785950a5e216c81a805700a603b427683e90f721d7409454df82ae58e29e4d68f29be0ab49e454df803a0054014802305325a3c88b81ff225607dc87181f1220607ac0e594df0b0e13ac0f2968f222e07dc87181ff2256161c8918577098607c488180570b2a169489283af078e1eec3e283e909da542484f530b883a00ac77e81592d0e52dc98594e905ca56d42c385c88a530ebc02b80530a52550c26585770e9a1f041e3568b8b2a07923e6d1030ea3168c0f2452989de015c029954309961d1c3a687510f8a1f043e6968b0a515a560aa909ead27008c05356918b4a0792b47c1eb278e427ab46c1e122055a2e02b81eb075e0f941f483c30b2a12342e48421224d599e0ba9666ad1310741ed568782b25a162118536ad0705d47ba80df2d031174054567bacfe3dd242dc85b2cf54b5600e801508324b52b3fc43f2cfb037c054485b83d607c488181f721c60be407b810110b559ee88b814b03d60c42b3cc0df014d59de21f84432ceb02a47ba5673820600a4aa482d529bd59c60f29102acdf130c26583d7224559b61d9841107ad59ae20d8530acd3034c22180a0accf01f4050566587fe0f92b31c21300ed59860ab80d90351588e22184db224533d609d962319e9597e03d80cb0165597620a83f0acb7035c7dc48e5841a4792471c8e511c601dab2cc41f0a6d53d602394f48567005400e8076836b06d415956578026006c03b5655a412047a16ac2d5058a19e2b29c06b00de14dc25b8538aca3107c23a84f707e1593e26d83d6ac9b011c1d79378ac97108425356498112022c2ff56478b0e0f62a72c41d29c9591612880b0ac870804ae3564188ca02cab1fc24b016153de01994f6ac7b00cc0a1840b29ed4db61d7859707cd064e0c9936cac7701ec22180a2ac7300e406f807681d303a414e5637883e129ab1ac3fd075e0f941e187710f8d21061a08379108158ce1c881e08de70dec10d86f284d31aa41bf82fb100648d212fc25f04d217fab18c3fb00de1eeca90843f015150be0c8942eac5f13bc094562d846a028a961c06b2585514e01a813f0086103ca29531989024c62a5ec153297958ae24283f0991b01bc646562982ae4f34a84562783da06bc0e15625890a4d12b11d46d02255886047825f0189587e2088485271938be0748e2eac3b00dc203928eac3701fc058561989de3ae2b0bc08d24853b865998377163d3aae1bd837f16193aa67548ee11e1e0af475556158c823b4a715c5b91c55581e09d8cf581de049a679c56f0ae233cc2dc8cf4aa1f581c79984051e7153de947874d022552be2b78575295d4b160a994f69e5701cca874ebfa58a0f6218bc6750bee0cd47918f051e563bd475f824905d20c5c6195613828e03dc08f561181ca583e0a781aa9d5b063413e4ea9ac1e3ab415b8ea8ac1f0ae415d8ee2ac1b053cb05c0df035558267638ec907423b12a49c30b29260c42b03c40d08123cba3fbc1af0fed045e3948749022d5816273845d07b9580e00d805b0151574e16995d2ac03083c18852ed882a4bb2affd5e91e8d57f603995fcabd315bc2b895e8abfb01d418955fb829e048a3fac1290fea14a2afcc0f9024157a6af48ad18b7216ec56855f781964a3aae7c1472b9d57d61818c9caba715bc2ba95d2abe7008c05455f18af23b3aaf7c7c10eb157b633386730ae215cc288847507e53d167a38f450d763c62af5c4230b9157a62b785712bcf2b5c2db8ad2abcb15bc2b885c2abc71c0c38a55e1863e17842a055df895e14f2aeec56f0ae6136c1ed55db8b2e190456b52ed8ae215cc27b83f48d5b1ab41be930703a64bb243ec87d10fe01daaecc45108320f62a5dc5530aa2107ca5d55d782a2048aaeac869238e0c6aae6c37b2b995476071951caba7082c0e555d19d8e3b0415d8ea6ab9b0dfc68455338ade) (ReplayFast.packedGroup 6 0xb6a080c10100563bec77e841b03b2552426a83db0d2e0c3a0ecc5010a6d070e77d8efd088659a439b87bf078a0f0c2bb85790986438c0e582d50a0214ba092cfff027640d40a19129213e015409c800f2256008c00e802901be58e420a841b083e44948919127075e0434b3f81250f8e1dc41e285770af207248714125875e4db41f3968b2205043623184651f720664061400f9ffe0074086800f0286427ca729128801f04340079129003a539484f4057822254bc3a3400f821a47fc02b8fff00a603b400a802b024a044c3a3874d0e661f040e1823b087e117489184072a420f241e191250aee003c20b91e5132e1724881859503b2427c0a48155263908ee7ff805723fe043401581252be6070e02980ed0192038cb1e9126824b130c2659123083a11741eb410d9ffe015c8ff8f75021a049411d9129028610a407681130e9a014c1d88307056644a40a180d30196427c89381c31f7110a602980ed07f610843dd94f6876303b40a181130e9a47fc02980c9060f5874a659122847747fc02980ed003a00540158423296e448c11d9035027614a403b80c9060e53da11dc42323fe014c076801d002a053403b80c9047653dc1fe82db224908ee07f906700fa0054211801d029a01dc02a8141213e445c8fd858501b25a1c8938fb909da13fc89283af0f6d04967ff8efb1dfa049409d8143028240d4894911725265522092cf75021a015c7ff80ed003a005408981250192034c065909f224e3ee421091fb00ee44a40e1c1490476070c892423b8ea240d20e1c02308f2063406141259eea043402b80ed1ffe044c3a687390e8e1d4c8ff812521c600cc0298023003a0054014802b1df23bec77e94f707f6070c21f85832c7a101c2009127224644941eb82990a0e552433c9035020a419cb48807d2206027c0d7823b002210a422287d1076212c409445079df63bf433585a107ea0fcc283846308f240d47dc807b29cd160e7ff812521c6015c7ba810d038610fc8ff80ed00a653dc1fd802b2252160cb2791228b070fec183c405224e47ec84f41c3a3fe03b402994f707f6044c3a6876d0e72007400a802b1df63bf4050800900fa01ec8338fb901fe041c08290350cf20c1c894952b224a0ffc89380dd00ee056488b82bb038615dc2e6430781da014ca7b83fb022600acb1e8751224e449423c85a107e504368ff8057024a438c7ff803300a603b400e802b0986043489481430996448c20e83d7087e114489380d308164a3c394874d0e6a044405082bb00f6445c7dc9527213d043626184230ed2427a02bc12521c63ffc18384c3021a043c84f885b1eea05d483380ff020e041481a80570b0644a43b4c1570a71160e02b8043098600cc029802900563bec77e84cb2cde448c22883db224e15dc2c180d3081619e439487692c4e1f3242dc023003a037c05494e52252132c42d54e58846537aa6bc4ed0a5d4f2607180a690b711748914307860e427a27ec30b222d0c1e7ff830709c240d409d812521c600cc0298efb1dfa216c8338107020a4f247ba94d705660324073912729ca44a429c853709ba588c26d8679224613f4202964d224953960739127019204ec021803300a603b4205928f0e9a0454a6cc2b5057656ec88b54d79ffe049418384e1206a4f247ba813b0086438c019805301da00a40ab81552252445c16e82bb022a1d343b694d7037e440c3a896912249535e029809b013a4a3cb0e840b2246449c2288527197d4f26011967890b7008c0ba96791ee9138600e80ff20ce05d484f8f75029258e2183c06f07f6105c2108423083a449489391292246050c02b84e12069015e21191290286105c89283fb01da0c1c02b44e18066014c01180ff20ce05d47ba80d701523ee421f94d8824b3ffc019805300460074092903501fe419c270909f02924f24a6b885b02ea3dd4b1c80df01ae02a422b9683082e3ee421f912722464494a6cc0cf2c99535e0a4802b0986539489184cb2252528e211853890b73ffc0929035279247fc84f814909c2014c0768023003a005442d94f72246032403b91e508424494893953901a610fcb3a53c99df63bf40a181412252445cb3992938a025a1a8ffc02923fd216e0929035213e05242708fff00a603b400e8efb1dfa216c94991250192011ca7b530bacb63dd28ffc047008a4494b48910289c3049481a8efb1dfa0fec270912510b6448c2039129029a0b6e27f8536824b00ac77d8efd05b6449442d9123024a101c20291292ca2449a8fdc15701ce0aca092c2db224a105c014802b024a54ac8fd806b2616071c0e482ad23fd4c2e011801d002a00a477d8efd2d0e12f416a830ea3f7005429491e4824b00a48948125038d1616035963901ce3dd42219126824b04942c28fff1dfa3bec16d912510b6448c09d80430066014c00a82b5055a550c170874d26164a3a092cefd1df60b6c892885b2246105c7ff813b00860494019805301da00a40e582b5055a550c3a3874d0ea64a3c9e491fb0b4a4c7409353c9802a4c2e064969523c94756011801d002a00a4a51485b882e008c00e8015005200aca7285870532072c156869929b219e216dcfff0276010c019805301da008c00e8015005200ac27082db22521ea4891841d29ca161cb2384c30532072c15a8699022a56cc3a684511eea4a3c3ddc0d3224d)) (q (ReplayFast.packedGroup 6 0x4836208920ca3fb00f48fe54cb8c7a02fc13e5215870a566490a54b984360e1418c54b78d624dfa9bbc34105124dda9fec35905124bbca7853a9a75256e23e6c2ad0f994f9e9c995b8a79b38943048beaa7630c0c35f537786f24b94420536d93a60c629a2c15f0a7d4c762e9853e8bab173c2ea94b28df3083c37c45ad8c6e16b2985c20905390f6e10481c685af054409182d72ca903f61eb80fd07b54b7620580d50e394b5607180aca5271a542c851ff882611d41fb51fb806e011c09f91e72c3a1d043ac80b1000e58ba2d7c6b50b5d479e021813f0e5947460e393fd039146fe03a806f053909c61138271012146d606e847d224b06549a251238c7a1222871c20f288e0c42820c1ff028a1cb277ec0e126591f063e09041080e411c77e8157204d3bf677e81ab204d412607381aaa08b1cd4050504381c6115ca664efd8f824104202904501ce409a717d3850b851f063e090430802411c26d87c12086100c82483ff208a100482383fb1c5e4ee4b254e2f8f82410c1ff8451208933d6073930c90b70844717481f812a024c2ff47c1903e216c824840f208e11443e04997812a10f242dc81f08a2216a23bc59f08ee0fca42dc81f204e039cb25481fa08a102c82384db0a5e102c27b90468f9b0aac01747c7842217323e0c4db2cd91eeeb2480a88f7306c4a6e47b78da64ec23d4c63b07221c2a3b6c3432aed097e12f80db237d1d76147939f247e191a3a8c2890c891cce9bd82a127cd1616a4c80f30eb909ee03794b884e709ec2f982728b072cac294c5531ae5141e43491c727bd14062b9856f07b513fe06f932c89c31aac28b937689ab19f4ad644b1837a438a214c3e30b6e46d21f5c0ef19e90f2609d94e0878b047cada811c860f142c099423b820e538a050c07b0141000e001909e824b170c086c61923a1000e001810180e2536a050c0cb014103f630c858c816f06bc0ea40038006427a029c4ed0a6d003e20a8076800b01fcb204003800603f407d801d00563bec77e814f000a449c00782b32c723dd4029840d080a102c1ff912b224644a489294b72a5619e2029c0f920ce03dc81a80d91f7201f401880c90086014c05b91252c821d04396813f258a44a205bc0f920ce03dc81a80310086014c076802b258a44a409f871d0e7a1d4ca4c812900ab118c27683f0801f01bcb078002800b000c0a780f7206a03b400e8015005208ec07392d5225201dc891813f07f61084209912b224a13bc1d7962f0eb21f24086400380a603b4011801d002a3ffc019800f225601540809129081e02dc07f9067060e427c0a48003224e039c96a80772246104c2659125008e5934a7b843f02ea59d2001c0b7213e052408091291ffe000c2659123000a011c02091251f72104406c82b2800b3ffc0768023016e03fc833909f020244a400184cb22465a0c02a800f2256103c029830700664a3c3a68111056a00a40e390e30576207c88b4003a13e0c1c05b80ff20ce003c89581012252103c02a8fff0066014c07680230052000c270817500de3dd4b3e80d72d0210fc7dc912300824a3c394874d0ee2049408a4003816e427c0a48307001e44ac0809129081e01547ff805301da008c00e801529ee044c0238041000600143a691251f721ce43e080d900ee104489196692cf60f0a1d8c413299d0c1e06480b7003a005418380770292427a183c073060d043608683e8860f02dc064909f05b7062c0d141d9890a0634a5a40598f7201620e5d12105d6445a086c5950b2e59c205bd0350086003c89581012252103c02a8fff0066014c01480b7224a13bc84f81cb2246043406480df01b2039ca7a871d1eea3ee489387410f8a1194a5f83eb0486165cb4641cb820244a4007912b081e01547ff87a90ea2438ca6c9542821b043489381c388321144253410d801e44ac080912900aa3ffc021840f00a6008cb408f7529fe54b205bd035004602dc03784130822449c8919677021a04048948fff0996010c007912b081e0154019805300524a3c394874d0ee2550c092c3c9056a15dc2bc81cb21c5043606980cf261502de84f80b709da40d4021800f22560404894840f00aa3ffc019805301da007400a81290eb24a3c064807702aa1aec88b40b7a06a02dc0158043001e44ac0809129081e01547ff803300a61d6494783f108ea58ac89380cf1f7102de01583f507e2118c81a8043001e44ac0809129081e01547ff803300a603b4014812708ea58ac8938fb9019e1c7439e9499016e419c12181e122060bc489091e72259040684f8055001e44ac7ff803300a6007400a81570476449c2068101206a010c0869125024a070cb1c80771eea032406c952d1f721cf42329499254e419a0e1c157279904960c3818d20ce3ee4067807f08ca53d43a080b2821b10540ab932a8203055c08081d92249040607f9067001e44ac11d9127081a055c02a8fff0066014c076801d002a00ac02381012246106c270963900ee3dd4064807d29ea040ea7b87370986028421f83d68203011c07f9067081a00cc02981011eea05d403e80d325ba59a2080c0ff20ce00cc029802301be043406b8fb9019e53d43a0949880ab003c8958fff005204e402a813b0286050484f90352252445c07f810320ce04947ba817500fa040489181d9224a0ebc0e191270477107c8fd41d9882a) (q (ReplayFast.packedGroup 6 0x85c14196deae6b592405556e1adc20c7a32cc5df0cb20c62b99c33d06720aa41b957318c321182b97cd4506fa320ab96c5b3077e162ab95c22507160ce2b94c2a92d1d0966022804104b14ad695a939eae4f109c2f1572185f651622bdc61f2e41131635e84c50af55c9614783a6ae47057cb8057218b725c4c1cf8644ae3f013402785b08eeb07543ba8758adab187cb6a4de78d46379ab8ec7550ebf1d7c0b24af395e60a0c581571b980a0a0c63f57178d465c5ab8cc42b088d5c5e15084c68d2f1a5c3db571582b6085419e459b8c3e16e434f859aaaeb4e7c9399574aa9f1814aa744d1806600dc26857138b721a7c35f458f8c32163a628cc45189250846285711a4fe503aabac35d2ae95bc62b496f0ae1f4824090471f8eee1c7ab86d65505c5354e36682a725d61abc6a9570b8216133aac0d5810b155c262ec8540adff0c14b7f570786ee4f7ab82c02d079a5a428fcc68123f15a5eb4b9246ae07171409157018a820c762f0831cad6b1a04b5a55e1abc21e2ab7fc2a328b15bf61e0857aadf7021c0b8481d8b762072af0d27f13a65782b7cc3a1218147e635091f88cab19541605581877e5602b7bc23b02e15bd6039955f80e2173240ec6090afa20743e18783106608fc2ed8644903318240de85bb2abe15f432a8818ade7180c2dd8642add74f7cb7587a10a82177441f56018b8a58025aec15f16b958be1a0962ea7d718cc35888178c4a1e1c3fc881727d6491ab4fc61f0b725a7ab78c6ab107d4fae0e893eaa5cb087c14492e506315bbe31986b10b555bb628b84ceadd71b343ff8805107e4ae42ef8320898f1a0426356e9851e1db2a83d50727bd5b9e0e885aaadcb1f949d856e3868a0d0c50e56e18cb2178ab6fc09d0c2a0902b6ec37d074d5b6e30a85e2876b0ed421e56d982ee4162356c5b90d595b5e2168540a42f188c90b56a383a65a8ab6ac5b90c895a6e181969aada70d6c57a56d1871a5b3e11283388b1b1a5c2c656cd86aa0c1488b5445871a5112b65c7f90c8d5b26158812106164012aafc6032abd5b1e2158540ad8b530ca5f56c3a00a45342659148ad830cec0cb8334ad7f038405656bd8e4a2142b5dc6250c89474e423878d0581163630c858b23a61632926c02724995ae61c59672ad6f415c0bc8f6087af16342c88411076618641eb56b58d42145c36056b38b6606ec2c64b89ad662e246104d5b8dce0dca649cc9306fa356ab40c04f07da00ba258c35509614ace0e892b2a88f511c94c55978c12085c2dc9680900f180c2da9597100e5072b59c28f05063242b58d0b5073e429ab57c23b02d55aae182830319454c5e9bf85f10779492e1cd85c1873e44a205ec56f0c6e17fc98b85c1053a018c02d80bd04fa5aac0ef924a8b831704104858c87770eec26053178ade18dc2ff931704ea590cb5581df0b2619e401f9248ad5b0df469d4b8985122e2294ec275253a09f2b55d6430b461632b54c2af2c420cf2b53c04d258d5a96ae185cb0b15498693081e2ad471a7c30f85b90b364dd435f56a18c120902b4fd2472b0e4ec2b4ec6cb095a20f2b4dc30519415a662dc9588ad2f561c35e569586220b8a270c68109c1474e0e291d2ad23164cae181c6ad1f08941c5833cad1b4904257937d10d15a0e04380aaad03491cb3fc827105d59f61a18345142159ee154967b01f2478ca5682e0acf70aa4ab181c900e2082c08f82e0812b02540b5425383a2094ab3bd67706f60ddc69756779b120dfc68156758b661912b39c225240d59c61449564826703dc099566f8b761d42b2dc6a92356274c91a85db256159462dd93b08ea318943a853b18d464ec2b27c03d00ce00ec032831105b95936a4982de877300b41dc94b6ac97559434e83a12c81591eb10953aac8316ecb1fd4a71d45559631086031d4616ecab2563d8c420d541478268ac770d541418217262958c61ab8355142158be17d8377228d58b617d837d228d58ae2db9306ac4b0d1c36c885713a60dec35492b10bb64e4a9b6c8570bb64db2b11c41707e15886012802902d55876317828923ba49f2af7c65b0a815626ac48644ab3b02ac044959cabbb0d8c10b8285239e55c698a95538f06218a9c9d3932469506eaa992b528350d2615183492ae138ae2dd8e2aab770bfc35186bea3f710048fd546b8ae251aa9ffc6d327fd50d63699434a6b31a549ac53a98c0a4ea29f3c60527cd4fa61fe964c9dc31a749f44eab9d563b82991c6d326454c9e0279326a42b1aa490a55b980d65352820c40f20811d76302875c8ea318143a846f386861bca26ac69d09a9566603f963eaaef063c0d254d1819653429fbc0f727ed540e1099502aa2f108ca8b46518bae1942a5cc2a7297152de31994b6aa871884adc4005819e0012a9ac0d12c5954be0679640aa5704fcb175527819e58eaa90c1870345531606594c4a9ff1004a9054f5827e550aa74c1f32a694d9e34f9366a617038498544538842114a23bc41708ed475608c91d4a9cf1074b2354e3840e5a420dfc1ed037d15ee301857aa9c30654b12484b8c52212aa6ec4232a5552fe06594bea93708240e45497819e526aa08c0d5292d4fce30293f290871814a0846a58d4a210a41dc13b1075289651b8a24a9b7053ca6a54d981b65882173c04105cd14d62088534a99f106caee538d88224e32238c41308e1) (ReplayFast.packedGroup 6 0x1a045c283692eb12e1614a85210d02130cbb58b852e8230f469282830a9a14bc8944b85975e2e14181940706fa5dce428872507495dae1ad8baf2ee62f12bacd7411a1d5cfe29087170d02130c53d8369055213445128a1b052a299c141837d280e211c92892fd153227fc1c791310a9a14ba085d73f0215015e077813b00ad5cfe290937d281d5a76bac8ba6a81f1fec2b6940ea6fb057cbb148fb87561904362456d895a148434094072ea6211c266c5dd26f90bbe34984cd05c1042e47d87fb0e2e186c08596af2e8e2c32085c717052a0bbc17c83030dce148434986810986042c9e0856c821712b408584cf28731f7ca1c44cd851e0d6c84f80032a6d0bbe29082ef0dce0aa434084c3099a15b66198b9f05120d6c34f909f225234349c48768899b0aa414f84ad0d961a043519407108e49443f1883d099e13342b385dd077e5cfc2a0952502ee0b1478642ef8a421a4cbb586e7095a1a042b6973f259e1ebc1778c33173e0a2476ac35b07550bbe25686810d46501c42387e3099e133408583bf05c20b94ae187b906224f1c0ac814b1daa425c81582ef2d395dae25685210d260da42b697472ed60a3c1ad909f222e44a4bbac1572edf522c0d5576b8a422eb49679438ae8f14843409741a80e340642787230ac12c36680855316195cfe6858c4f2e7e160e1be82890b0523ee3fd871711f65abc537855313d95abe1b4974091f71fec25685210e2e1a4c36886810986289414a88fb05f20c0c52a8a5914120da49e086390d3e042c53284cf0ae21ac43f396552a9a205c0a996b091f728943fd88fb281f29642a989ea91f70a24290868106fa501c2c1c8510e4a0ea20bec58302fa1e06bab8e5082fb1a04256817d15960d140af8ef91a9505f647d96af02be0d1418187170d262eac10d86e702fa0a7c18f87a524ba503a0bec21b0c12057c1a282f905be0b840dd810b2b0a1e043b2817cadd7171490556af8606298247dc4ad0e2e1a043c1834502be1b9c77c8bab2d5e145c47d56af851e0d1426197470aa214bc8a6960122513be636686a306ee0a9cb7548fb9a661544ba3481d903e5bda3c1ca610efb5ba450b45838e2e1a4cbaf861b0d02130c2c18abb1ca236641b482a909a21e0c63e8bff052a0a24304835b042e000cab181bb103a08fc726877d11f64b3a2c1c7170d26160c6d383690552134460782951df2440e1818d4a9df3130c15484d1190e0a0c565835b0006558c25686cb0d02321c141911704163be46a587b906221a8c9e5910302961ebc81a82ef107d160e38b975f0c365dac2c183031a121e0e17c87170dce1a4c15484d127820b7c14a81bb06062eac61c8609051e0d6c10b862500065614a5e8783225220e435d9246a86b05ec7ac4583aebe1c5c30d976b0dce160cbb787170dce1a4c30d82a909a20a5447dc2a90a2e1a04b2788fa981b1acc1c7943491f723ec147835b222e427c5c0d48b2a2923ee26886d1175623ec5fa8b810d6650d49ff82892d461c041c781a51d8a3034b23881f04765a049bf4d35903e5aba2c1c6930c36160c25682a90ada1344bba97790f5e1f949678d34aef30eacbbbc28f05122e02bbac2a909a20d6c5d59773855212b436586810d46501c42392510fc6133c085817705ca4f042a0820b0f720c449e385dd02b2052c41e909705de40aabb8c295213d5dbe28b8d8d0aa22caa2c1d76f0ffe4bf42c1576f8d021f9496786c50b76368abb6c6812ec15dae34986d10d02225444b8a7706d20aa42688a312ed6145c55786b3286a4ffc9918701071e588453083032d462b242b891cb249217fabb5c2a909a228c453086810606501c1be96a3109a2b2431986b1102e285a32ac6550d815da6986815700de14e2b5ac6811576338c1a283052dfe1e4c42896b51c6a15445ab57218d022eacb908b94aecf2984ab78a48aecb1a046578d0914ee5c8619082a106ae1e2cb905763a686503abb0c303280e5af6b5e83aaaeaf5d5c69e575f89861512baec3450686285abadcc170b6e3072bacc55115c955beab79406aeaf5ba45ff47fb89221fec97e575582ae06a2ba1c3052e85058e2dd8162aabf528c211955eaadf0c8442244d1871a4d6a190c6a32add058e30192d082c31484256868106ee0a9c1819753259e177c2ee87a10ffe0c8441a816102c61342ba9c6cd054e1a8ca4f9406aea318cc2d452d185125aea40dc6c5109a211c3fc92510c8a1c662e9853a8adb1a042dd86030ada1b1417c82df10360b822b6c84d108e4b8c3f1857d099e06ec08582e48ad71b9c8be44d1895a1a041bb82a70d46501c42388450fc65a743ca84d1099e15ac2b682f305ea011438c813b25a15a5e3fc880e8d3f187c2dc869f2d2d5d3e347974d8c2e164aba3cb172dd22bbab7ec2892e8d0f0629086812dfa16ec1e092e30ca6213435e574b860a4ddaba4d0d30a5d4c6e29086810d460c0c360931b109d5d1e3128646ae8b00fc01e85929037042c0dd84cf103615f2ba1c35510315d061c69672ac5b0d54b164d358d025ad436086a31a6a154458c534197560d5464e43c18d020f049a096fcae7f1b1436085bb0d46342aafac3052be94b3e34087df0fca1b1436085b30ca64b3c2c554078d46501ab9ec05b005d5bb625596ecae77145c8fc972dae5a13326f3c34706ee379ab9cc79310c54f2e1be93caae6f))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac6d185b30fbe1a3c2c583bf288629da692c28f0c421a04751956510da21ac4388da30ff21f7c3929247074616ccac04b8b86f6131c751886910e249448e387251716338c2568a490cb25c8a5c5d1c724a202f438a861b0d261bb419f8b8b095a5c040af9725142d2e2eb928bfe8ca3128c96044c786f61a74364830505460d0432884c70f422e2a606c6510cba20fc95c8b8b90d6562a328c5df0ca12e163d3854096e71b9c82d4b0d8702313232ac65519de0d546084b0b8c5e0e041af947724692afe8c191770996404a510c61306ba4e4a502c07b0196028a47dc41b0a711a7e1bc8c8a8af7080c14945658da218ec941444d8d1e164a129c06f29e502f605e82530af6159434f86cb095a1fac30d830b2bea3c5cbb2844d052a5ddc88f444d9e321b44261863b24c60e34112865f0cd60cf42ff97492bf211348b2900b0996456a3f5c4c30a8d1a7e2b280bd0986338c55d8305021e2ffc147830b20165c0c88f4565817a39446d384ad181e2b2c676810f060a130c2b285171c7e1acc9318c87052a0a0c88f95d7200515ee12980bd062a196418595f506d64542129c7eb017a1a04261857b11f6151c30d95b10d2634243768303067e2efc595869f189a094c1be96a30f624fac6d2469f8c760e44340870b257a1acc6d28d8d0a2e1a7a47dce6b1b4e186cad8457b912a02f434088fb095a1e0c0af83451df22eac30497110f5620bc422972506ea15ec95e8d4890372b3440d8d4c91f75d5c44ac6811ca2352c56584ad1037057c1a28ef88fd7130c3f4c6d50a8d19661a086588f6b057c77c4659868a292232ac35f06b229222c1c32d0bfd0f7e32c883c85df12b46f34253989a4f2c684417d886611820b0c41907bd042e9b59406817b1a04baf810b02fa148405e825302c23394182810f06ae0bbc2b241618a421a040b08b93051e0d6cbb08c9a84a714842568d2504a615945858553199515963408305021e0d5c26787eb0fd21e4c427865484a71c5c12981610a4234943da937d161a2e34147835b2ed9094e0b085211a4a1c5c14a86810616094c147835b0aca0c0c64a855316091596373911684a72e2c1298b7282c314843408305021e0d5c0b082ef8ca6196c8e986c084a70c0c17741618a421a04182810f06ae133c3f587df0fd21c94406884f11f6159205ec5210e2e186c3408253148e2b0450a9743157a1a3c0b08a5f1582285434f8abf0c66291cba18abd0ade224444986d12dd229d41c682250bfe4afc4fb80bd288905865608a150d3e2afc358863302c228ba129c5210e2e1a0436584ad04a6293c50d8355149e0c141858a672ade1b9c78642538e2e186c1298583281e0c1425686cb0a421a0418587b5290e29541b58f0d2add1ed629086e7044a0e3419c815b2ec5160e18284ad0d96148438b8681052a1ed49bb8a05051e160a3dac4ad0d9614843408a250512160e182830b1dee1b9cab7911706aa2822129c7fb095a148436886811482281c147869f149a47d41298225147a1db451d4253940e1a7c526857104a510de4fb85511559094e3688a3b1482288418196a306fa501c31c84330512189440d8a4d109a17fc2d986b10b561e1c10a825282fb042c38b84c302fa2aec67196b5060a043c1ab8d99112a3944261871719c60c1455d810f06ae2ffc1478295086d05f60858717098605f46768acb060a043c1ab85831b4e1ed444ac38d044a1b9cb6483348f6b303c5658ced06ae1c5c6438295050610de373843682fb12b4085868102fa5d743c1815f0b063be464e4583868a057c256868105465784b7f417d821605f4baf4437a22e575ca238ffe82fb130c34087170d9612b40be8517086e144c30d86d11a421ed414a85c50c76048c37395f506163c3c2c196c3044a11342ff47b59a4230322c1d5f5061612b43658caf2eca0d5c786443794ee2abc3598a49060a225c44a861b0da20c2c53086a30542285c14783552e862b1c2b7868f0b0618ec1c682250aa217fcb5484368b07285c518829527963bdc3da4437886e4afc990417d82fa1c5c30d85830dce18ecafa830b1a4212b436586d109862e148a68f0d1e1e1714bb2853909a208940308069250134861ad83571729160e2c18716981b1b9c5c2d5f5061612b43658f0d222e0a3cb904583abea0c2c34084c30dce160c0878357200a57ec8564583abea327461582ef8b06501a0bec4ad0d961a042618a17051e1a7c5648a49060a0c2cbb38f131dee4e242e2853882175d7c34084c302fa148408582ef15822e146ce8345186e35025c2cac1136626c438b869306d20aa4268971b052a30141ad9129213e14bc60681a485df042c17786810a422e141a28c37175218241478b150aa61584690880f0922188cb654c3786060ddcbb99406970b297cb748a1487531c0c0cf42ef8216148434084c30e2e2e1417796af1a0e2ef41819407051e0d6cb5e42ef852a0ea46838c3717520da4154828906b60bbc8949775213d0ea6181940710a21c941d48b7f051e3b521d4c28906fa0ea25c2c71714ea0da415484d1146e285434f8abf0c661ac40b0ca5f280e0df440b884c821714840858b8526fa1c5c349861b14ce12b4290868102c25d4c2b38ad2970b148438b810b2e7e34943408b852d5e2cbc6878551280e364cbacc84f2e831c8c9ce4d25a6864bf25c2c5210d26) (ReplayFast.packedGroup 6 0x4ed611293b4af1f12bc960578d82be47babc5c1bb0b6648babc2d78510964aec1818377074a1eb48e392eb2ed63022bc4d0b92f0f1b9c856578590962b7cb748a1ea5770d1495d45ada71a16b2bc1c5b32b754ac61a392b0a56b4ad497557818856178abbfc51b280d5cde91796430b55505633e9407108e4ac68e38721282a4ac2ac5c56f2b155c161ad9736adc71864b825671868e5b8aaccc3812ce1507606695988d2f15bc34b460f8c1e5072aa2c0452a891cce3448732aefb01b42e6555d8c1e16dca0e955d26cd5dee20f849eaea31ac4ba843d78f720f5aac0d25110691f7e3ef87e52b015de630b9744aeeb16ecb9647278e4e0c62bb9c06b093d4ee603793b8aedb180cac3c5bb2aaa561cb96c6230922190a9bad37525215bce30b868f0a421a043ef87e5293d53061df85b3268d527eb969290a717159ca4f9554a42f03bca604c078c0e485a2b6c56d017a4e2c603565b8c461244b79538b868a0d0c50a456d8ada02f295dc343143d30de1a3938b0db5301e2908681186d212e95d886b0fca212cbb080bc909721a48e392eb0606301c438872524a20e14b2d864d2ee628442a1884b1419596e43491c725d60c0c60388710e4a21ac3f2965b070a1bbc38a8e452eda5dce1a283a4aedb2864b288a1aa7bf1c547224c07980e0d1c9ef4c0790d2471c97596e3180e2872bb5c34503ad5d9e1d983d8aecb1d2c1e457618d021484a034ead831e3ab232bc65725ad5d7632692d6a447124491157578922191ab93c6210c851fd609f87f485ef011402182f6adff1844b9355bb8d0656eaaaac67f2aa9370624884951b8132de24a8cb68ca31944b7f573f817a3892b9dc30322b107060d781c0ae47146c2af42f586060bd2b84d2b910e21e9492e84af2e1248d2b90c5fd04ed4f7e35193dea7774eec08a53df8cfa4c82425d2d714291dbe2dc884a83af057c9ef41c18eee1dbc0eb9367038152e6a5c92b910e24aeab8bcc0502be286ab2dc33f070a0c0cb2d9504ae23148405e5703862a0daa603c38527be52e40af8c06adff18b491a5321854e0e1499056ed8d6a18dc2d5545b82f23dba25ec4bd086a516c01755818d0256029c9c361042e0a14b6f515b8baa4e4a2e8c4ad0ba120fe0af8b568ba320fc2e885d722b61b5a9f3c62127cd5b9e31986b12dcd5b8634096eca8cf0654a3356db8c0a1b5ab65c5f70da61544359823b2991558e15482e501f2558ab64c04b0092067ab32c5390a21016602c9664898b1314751521584364852b61c5b90d46487c3f2859b05d21afa9cbc4270c864e5c23456bd8842127a9d4c62127515ad610f8826ad530da490385ed2b615a0621396daa8bf081c0f3483f8d8e20f441f886910ba517ab25c62f106f20dc2519240a8171a4c1b4940aac4b188492055f9903e05c2266c6cb0de221ac2668868abc30d3c10d86092dc1562e2b885c31e8d5606255973aa9670e1c317821f29655596304860717a513162dd85670d3a1b24340886d10d64b8c3f284c5107d53ce2fe8278a94302bc13e48278c62109c41354778e1618e42ab5211a42221aaa2fd4a10dad516eb4083cd0779511e8d589d32b151a962db86a490cb0d4410d861310c947e68fc87fe9cc316ec73054438e2e4af28fcc6a10a2e12ac3f887e509e24e5c8fc540f8c06178a9fac0d901854d4e9a98cbea7d71b9c8a55377a306461435d9150a6a733b42478cc8a6831acc33c52818de61de2510c62d1441493e182869d1df147261648678a36f085c14193f49e2f1d0c0584147845a17fa099c1470265379e1f786b50c6a4dfa690c38128c52e2e9a986f4912b22545c54ceb8f5e4f2a606c6b527fd2e2e608835f142d2c2692791b6958f02fc13940bd817a5d7a3f5d777181e0a0c64347b5841e4f1a177c35f068a36a207dc0df2a2902f63f582ef017a1a0407d833f0f6a4d041bf8b0906ae1c547228acb2c962b1a584c0bd05de1fac07d87b526820dfc19f86810e2a33b4722964b19d5196632c8cae8f6b33c41ab8ace81f71fac17795f506161ed45c586c90d3a03ec1bf8c0d1612348478b971710d62052690c0bd0e292c265848d210716349207dcb8b0d3a1ed417795f5061602f42618c9d14c22eac087885318722c5c112838b0e2a402c09095f901f60cf2692c6e722b1303617795f5061602f46924b8b817a395425686cb017a353c1778cf10fd657d4185868117162b3ca2d878b06421b9c78b4b8b817a353c1778cf12bea0c2c3408f0d06421e2ca2d8ace8f6b1fac17795f50d021ed434e8b8b06fe30342638d99095a379c6d34d258e2a4542606ccaf19c60a9c256881a97170bbc64e84c71a1122561ae835b15990bbe05e87eb0c360bbc38a95b090cf4724b8342ef8f6a0bbc349861b017a219c19f87150dd91336266883e90cf219c6cc84ad0f6a34241bf82ef0d26186c6d38d25177d219e3da82ef1716225240dc6c918190bbe34082ef1a1236a453b835f25010bbe34e82ef1a7a219c6a642ef8d3a1a049bb84ad05de206a9bbc2a706f62aec729834526431754b1252818db6215c8d5926f1b4d1ed605e8dab1a9e2b3c72a83450d0212b43da42ef8d020bba1efc6cd238e0f7a8e9c6210c0a4e4a8add55b10ad3c4e1af86da9a4329245ca8c2b1a42214a77cc35510a53b561aa963b0506517a6f3c69d0c361a0475196412c7e)) (q (ReplayFast.packedGroup 6 0x5d49538ebc9dcb15bc2ba8235295a3b9275bcf2f01aa033c069932f1dfd014ec12875500663bbc02298391d6e04ecc1a93690e52014caf68f2e80a760e475b80ef00a61d5420f84131e5a3cc2af6c0d51dfe543e3da8ece80a760e475b875501de199c33a866d0ae219840298f312bda4c9c796d52b1e59014ec1c8eb70eaa0564029883aa6d33adc2b8857307f64da4c028f3308063cb41fa84ed10754da62b7857126d2543ac1dc37f187960e6767983783160692c1ac1f32bca3ccac19d5e51e661aecadf8f30a65f3a647418085265d07560f882ed03a930ce1bf8c32abaf15c42ba820303c94b1eaeb804d0bde17dc1c592c72baf19d4aeb5831af8624d2c17c03b0aea15cc04680f9005d2d765ae8a02b05b29acbc28a7eb05760ac76855d98ade15ccaec582b9d86165c76c5829832e09f2c13c20b0aea15bc0e458258ae215d4ae555d7b04a5a3a79ac2d12bad3bb67a38f350af23bb2784cf091db160960b381692485608eb2b80a6b00b084cc02582184225f4ac0fcec504663b22c0ec56f0ae2084cc0e4f1bab660f62740ce811e36110c78e581d883a1722c0dce7b1d8a08d4760573d8aea15cc031973cb033081c0f152fba5f63a9ac08c06700c60a4aaf8c4e330214bbe0a481a09e334bbc9824f09abe23b02743ceed1e1208d47434eb39dda3c6415d8eb2b02f081c92f58158cce19cc33a866d0cc206240c29324b01715bc2b8806f3015604e30f95a6b023106c280580f8c823c22c06c56f0aea526ab0aced92c2a3b12b0bc0ff2c2d49c62f785f724e2497ac05c06d0b8d60269dc9807883e1292c02c4212fa5600e05e8e28b00319f45854785a1263dbc11a90aa8ef71dec3c257ff87020a2489a57fd88124d2abfdc283051e2462ad7c69d0d025c449cd95aeaff35c4436057f78dce42eabfac4af27415fce308867d0b72563499f57f19f22420c0ba9018afdf150c29c57ed8c5a559abd9c05d00c214dab1fc6330d625c7aaabc67d0c0a188434e97b32aae0e6c1ce9588aaaf5ecc33e86050c421a74751963f10da0e84aab57b38c0a19f4bd986dc88b30a2422c96fcac3b0d5cb0e57eba5b63674b128da091cb00f447257e986ba5f9e309838128f6518abf2c983130200bab9cc68928b25ce478957e38dce1c5a007c04f001d5f8693f8810a9430744a5057dfa91e5452beec8690693471c1bd83488f3b18bc3ce57db86d259cabecc61306ce1b62bebc4af2dad5c2613f82728b3b1aac2ce481b89561a9c40d558586f61a9c257834502be1504b84831ca81f159ca0747278c121c9cac257d590ae1b7236fc6df063d5f4e2b8856f0b9152c61bd879d8f3a5f4c32794b0afa748d4325879caa870e14aa157d18c0a1b62be7c3510c26086c3d2886102be1b64327831eaf9b497443788052572176e1bd85daac4716c42d583b72c45556e10681c8a52f0abc114833ca4e718bc94b92730f56192caad57cb8d260b94170820b278d1676314859caf930e3c38a57c78c224deabe2c71527fb1bb43488544a7570df49fe536d810e00ba8add3ab0a7d0c6610d83430631175632d86530c9a0d1c1bd85d522b64db436c57c38d2600f401d82e2ad2b1a4c033803d00760194b4a57c18d260b7c16b82e48d3347f42d886990b552b8e1478ae2ac57125430396fc87af1ac431983d72ea1116622c83a687af0f5c2d544298c5210a29bac6a30b6e4dd4b1557bfa47e5cb2bdec65b0a795eee59285531ad949ce9cf9273252d49163509244ad6b1b34b5a57b9836608b2970c60b25c24e9abdbc37d0ec534a62b68d28a5cf0c0c97357b59ab215b46db457b81b6098c2bd53678b660f84ba846a590be217441287e50d4a0ba49b357b38c421a7442f885d10ae1fe43f291ab0c8a1afc1cf8ea294430dfc51057b19b025ebe4258d2cacc703540698240a94f16eca53539ba4fe4e6a251c4a32cc55eb61bf8b1caf570dfc4f557a9871227aabd3c69d2ad25224aaa549d86fe2052a0cc3812831176e93e86f50bb652728b8d17121e54ea61bf93a8af4b182c99957a3a4263c4a34cc417041a1732349c6930d32151abd0c4fb0a5d1fb6302859b0fda1b5a8fcd1f925f95cee1bf973aacc718b437854a78d3a529cab44c6b8c4618946354daf94ea15b452f4da5882a0fd26cdc289180d3646072829c965b1084b314517965a145c6d24d8588565a325e1c3050d061afa28bcbc31b22146c28b8d9b26864b6a6b2c51b237134361478c068a2f2f0c6c88d651b0a343428b97609acb35946d7579f870258726d9c8090ac136c624886050abe216436b4daf9b62343433e8da51786364428d9407108e1c8436b867d1b4a2f0c6c8851b280e211c92885d3106a366a6bac42d0c5a5a325e1cda50aa236cc5e18db11aea36bc34e86f110d249446cd92fd1b0a5e7c6b2c5431ac95e7e34e86f12f3b21bc3918788978715446d98daf0d3a1bc44348721105a2f0a6bac54f1ae95e6e39086dc9b5f36bc31085511b655e6629f84a310291fde0f687f6801b1d5c3b9800caf2f01ec05846f9883600fc02480db0df15e568a19003099644dab59d0cf21b6132c7fa54ab8d061e3c3f294ab2d6656ea9ddc14f23e503c60a180f127755e4e3a68114a1e31b9c878579186aa4f62ba3d7470179145e28b8d008ec302acb41822b06750596011806b02390046008876102c9) (q (ReplayFast.packedGroup 6 0x267cba3894c8fef25344cf856d12cd027e03d80cb013e5e5a3bac94d2d2a5e1415489668e570aec35f46f98d1e5de22b9c04d009217f42f8827c8a6b1044bb3450182ce0ac4b4744e580620104afb44d7a8fa1a4cb2a441d89ae139433c43dd817a2a8a1e8c5b32842145a174c0c90355081e1d783e4837f1dd4093419388064a3a0c4ca9f154e0f8c54640f780be5f4a06dcf412c323cda042ca5d109629ca029c0851e5a014a04bc57119e616dc2dd8cf680a7014c04b808501b603dc2b78573034a3c0404b8053010a3cf47448e7902ea061c74640f7abb2533c79e8e89007e19cc2b785730cc23cac75e850107b23a6c26195b301ee3a5c0c4814902aa3a2c74a82eb07d5062674f8ea10ae206ac036805b01ca49c474995db1d21036e029856f0ae65a242738053012e021406d94cf083a6084749981d1d2a15bc2b985b3007e17bc2fb8f1b1d7e03dc74b8279302e3a4412482e9187e37e461d40f7834a06240c298151e66497a06dc08501b606349ea40db80a61074be94085812e014c7478085083a6084c0e95d900a6025c74780db010a1074be98ec71da63a9c0a08207041a3b0c76095d101ee533c76b40f7808a3b1406a8ea70066144c2058f1b12f21fda06dc5730ade02142739688810b576476c8ef11d8207e401a8049007e15c42ba8ed3081a064caf88ed701b63b1476780d507a21dac8f38eb501ee490c042981b2b963b0c77f81be87a33adc75d87370ade15cc273960507ba39ec21f807d2a69036e0c98ed30ade15cc06d80d32c0a39ea131c37b0a2d036e778826301b6064c0248ec3008a3b64769840d1d8207e401a83d10e561ddc37c8ec71d863b640fc856f09ce14d4b09982b298e3ad237cced9081a3b040fc8ec3008a00d41e8872b0eee06bc107920508223b44a74824305250f46af88ed7028a04fc7638eb5041e481437c83d12c251be62b7857309ce0f720c9ced91da610347538a951cf6034c79c81930282050c76386f91dad064e7788ec104c63b0c0228ed903f200d401f856f0ae61ca439a874903263aecb338f3529a5064e1318ec301b601242ba8573011a585c0178eb501da551417881931d993ce654a8ed91de215bc2b8961530365d6a79ac4c3087e0f72778ced9304e3b1ca6786bb1dad2a5622e946492f315bc2ba955b3035025e04b897900a62a542b88463241a15bc7784f338cce19cc33a866d0cc2016c06f93249e03117479583d89de3170caf48e859e72119479b4a979112212c4414a95abb2014a514c13b242d25e604b805312f228a4768856f0ae610441ec85350ae248042858eb508ba10fc2618e7b0142139c39b97651d4d28a602995d9015e014c01f86670ce619d433685710cc22a54514804f24022a5c976850b1e363a12514c5f50bde02bc244856f00a62a5420e85710b9202bc2f785f70422081c7808ef104ee092c5144a95815e17bc2fa856f0ae23ccc54b8489152a3cda799c0af0bde17d475e84891e6e15bc2b88a949d7b00fc33386730cea19b42b785710ae619840278411240214d41ec92ed0a1656cc742d2a726492a5e2b784e70a6925e604b80af00a617bc2fa856f0ae20f844bc95e52bb2122479c8a95952e16dc54a497987c2025c05785ef0bea122c244897900a615bc2b98a951d0a16cc20e8ebf1bf22a6a742c571152e15bc7998a9492f3014c75e8097254e014c1f085f50bde02bc2458489111a00fc98f89790cce19cc33086750cda60dc992497987c2199c339856f0ae657c407b8511151e139c1ee8a8d152610fc28a94c51d09025e0298979012e3cd42b7857308ba0f6403780ac9e6b3aec2b785731cf64bec0bc95f11d923b5c2738f352d123b3e76386bb1db1025e4bc80531d9e025c79ec4e70a0201bcb074f2f9e8e603c79e409780a602bc2fa85f7012e00fc33386730cea19b43308f2f02124c94b9e925f80ba06aa797c0af1e5e062ca384f2f9e5e533c3338673306e1442797c03f0ce619d42b78571009e480429a931f09ce142c0844ecf80a63af622e856f0ae60f64039960a9bf31a14970497980a657649538053299e25e26fbc5c32c2925e676980cf1d9e3a9c05780530bde17d4339856f0ae215cc3308ed7028625e423184890822480429a83d909da142cad98eb51cf603bc03d94a9016525e67698ed71d9e25e402986670ce615bc2b8920d1da211947978ebd01fe144475a84ef1bee37e478d8f338b6e3b6278dc6730ade15cc330841d1e365a22797c0531d9e3a9c2b785731cf605ec7648f2f1d7e3cc638b8eda9e5f3cbc1e88edb0dce151a797cedb1e231b9c2a44ecf80a603e42738ece92f33b4c76b80af0bde17d4025804f1d5e3ad424489791da13bbe0a7818726613b3e2808073023d027ea61809e9d5f199c339890b8096013c288415185e2242a029c56f0ae2170c7998eef1e62014c75786bb1e220544bb78ece9e5b06340d24eef80a63abc26f85451dde3b3a793c4df0a8d3bfe15a95ce9ddf014c75785f50bce053c9ed81aa9dcb053c8244eb7809260ba029cecf1d6e3bfc0298f112aee0e7c7934eb780a63adc7884ebd8aea15cc01c936c9d6f60cc76742638406098c92f4e9988ae4b52132c0e725dd014e767805301ce54520c9c2650325014e0298ece9d071b9c1b74053aa2a543c77f80531d6e1cd406f80d91d063a64772807b013e) (ReplayFast.packedGroup 6 0x1a492c9337247248ec94f89810b9a0fd2220c653105510a60b9842913721be44e089bf0cfa1d3c47c442982e610a40e086ef00c600f401f80690cf61be434a85930e1a1804253844112e223cc4b7867d0e9f4e7c395d58f10ad11063648039007a00fc395874f13b2188424a8f9121f6465c79d8643088208c4b3f474f8d3a00ec01f867d27c6217442b87e524fe1af4922851309d612a425b92d713411cae48188ff27c6188424a958c8cf710a40e0817312da271c3108607087b1254ac88642885307040b986ef00c600f401f80690b664a4c4b689b9138e129c24a894300ca019c38a8311060645820e0c1730dde150c3888543007a0434032803f00ce070421489c912920c44973442982e6070401e810d085210f401e810d057910f633e81730d3a10f4305940124ae0dfc49d443d82e625fc92b8605138d10a62d9803d021a1bbc15e97f5085226944e394210b722712214c5b30b7616dc1fac9a728420a4215ec9b10b7626ba0e0c03d00ce01a408685cd0076407401c8f950a8605cc0e089d9138e19f430586d71362228442b81752fc107062a181c10076407401c8f9500ca018c4538175210e548486e41c1aaae05ce0e08173057a25cc3a78543007a04344e5867f00ce01a42e689dd13c210f401d803d0e1a407487f96db10ba1f94395867a857b07040b989dd00ce01a421486f90b9a10f415e83f4861f0c14ac442bd856a019401d803d00ce253418782ff21de40248b382bd0dce453a1fac1c102e60fd23a7c1c102e61d3a214c429038205cc4ee89e10cfa10f499f885d0fca19ec3a7c6a3129919ee49a8693007600fc35e86bf0a260be42758677306110a60e0817313ba278433e843d267e21743f28428887b0194031803d007e019c03485b30b764a4c4e64429838205ccadd894c87eb1dd449a41738852154c468806500c60054009843d0cf612dc46688c90a361d3c0d4817310ea0fd4830467b807600fc21e84290aa62344275867b0d261a5434888b711aa237c30586d710ba1f942a691bb119110f6214806500d2153429b4429885225d433e88c3096e00f421e897d12ee25ec99c8969021a222a21ec42912ea19f446184b7007a10f44d189ad117a4ce4086896a887b10a44ba843d118612a401f867d007a222c94985930b66180436b93332f7e26c2461c43d085225d4032803b007e01a427585130a6e154446188d10cfa36c446d48c186de593a21ec42912ea19ec34a843d0aa2222c45ec9a3135a25f44dc84af2f49222e21e8551111625fc4d2851b1b62271a445d3a710c21c8c445939d12ed222e9d3885f0ff2182cbba8945136110f646188d111aa182c9d3885f0ff25dd446d44298df210a446689ad12f626bc2a889a10a361a84bb689b0885301940318015002601a421488c311a206a43a781730a8621d4460849f07ea505a214c6910df218ec368806500c600ec00a8013003200fc0348551072214dc1f884eb0a8612a433b86690ce606ac21e87a90dce1b8c9c2935b0bfe05c410a842912f2222c4a888f502be0d3c45e49798d9610b49608623100249fca078809137226946e09722885300540098017003226fcbf289a7138e274428d842892eb006403488df138226142a883f11352146c35089b52f1e1ffc3f887e5294a0f8c4eb9751129216cc18186c292b320a496d495390525e3a4a2d5ab134d231e257957c917b00ec01c8fe49173181436e4819a1160af485647f786060c14490474f871a00ec01f874f0cca1fdc33b84ea8fef19ac931838d044a18ec032801300ce01a429b854d09ee4a748de97510e2e1be42e6474f844a0054009816b06790fd60af88bc838320643fb881903820054009817083832064032801900d207043a78539131e231c2a8839113164af42a9851b13320fd44bc89748e9f02f4032801900d214e44a9874f09da0fc44ac856d127630fc4a286b10f5222e261fc52112f125662908959126d25e61f191a092b3019403389588e9f1d3c4aa855111791d3e2b6874e92a71484032806712a624dc4acc311060645924a9c56d0aa622e23cbc4912349070640c81c10f2e25742b689468f2f20640e080bd1032070403380690f2e2174aa789530b9a15dc47b4953903207043cb885d2a9e019403485390a4223dc2dd80391f2600f487e803b20360194033871706221b9c8b1964f23020aec11c88ea8f2f07043f287970b764eb447bc8f70ada24964ac86f912c523de4a186f912911e5e3409291248a1a8c3a7c93f0aa222e20e0c1c10722231a0e0c953048624f4032803b007200f403386a306060a9c1bb83111f0243b4803906f11ee26741a394150cfa4ac40a192b50f2e211ca6982f30e9e07b40e048f780ce01a437c899b132a17342dd9156903308944b3838d187e24f4181897906720cf419f82a9124a1a0c67986f91336265440c88f699e733cc4bcc38d044a25e449e806900ca019c031830306221c5c37c899b132a17340d585bb216d30fe4b3838d044a30fc36a8cf3275a25e2679c71728a130fe4b3838d044a30fc19c97e328a130fe1128967071a25e437d8c3f00ce0194188806912920c0c29c92a72e2242d24bcc63b00ca018c0338069257a46bc4bc827c987f18ec031801700ce01a437c829d0b9a09e413a94e10b52079254ac67d2b41267e4a482ff126125e600a946692cf)))) (q (q (ReplayFast.packedGroup 6 0x1be403380690b9121962d5801530221a94445836910ca019403181ab0d261be401d803f00d25a5433b85530aa214dc25284eb10ea00ec01f91d72152429c7f490a3099638aa445c015002e019c443c1e12ddd22061f8938487270e4c2a9855107e121d64ae89470ada266a2d5c6e700ca018c0d580153022019c18986f90daa00e401e803f00d216ac2e487f722ce42748458f63216208d42bc84c68b57019c00a801703c21a9437c80690c661ac42e685aa90cb00540318067053601940d488b311b60a24855479d8d16504a352c319115a019403181ab0d4a005448f890530220a0c1ad86e7213d1cae18297868d4b0c64482801500ca018c01c803d302206ac3c2459183a616721a5c34324290c66352869d0f3a21c43928381063216441a5964f11fe0cfc94a45918632164435288ff249e1cac49643198b221be435283192b32219449288fd249e1cac49448658d4a56641c0869d0f3a21c439285910df25d2c494964f11fa0cfcb92479d9a421a92395c3692c9d0d2e34e86a512ba24b4395834b1141164618c89d90d4a0a242c8477582ea41aa2c8c31912061a7418c89d90d4a18bcacc924f1a422724498886d0d261fe401e803f2e8a164430096748e9f1a4c8f1472b854652ca352c6a50e56005418c891d12321884473877506d21d3a3bac0150d4a239c48c86210e561a4c01d803d23c61d3e484921512191cae3498015007600f419f91e31212212c48646a5802a246400a8907002a0c6448e88e7002a1be448a86878d165d0a2c7c03d007e163a2e8d553272513161c384c4863317449fd83188ba31cac18cc67d0d3a005448c862f063248b499f44c5843e1e7218cc8ff0632005401d803d0ba21a4c4cd891912de04344e3868510ca25748f182a9067e5f0c14183810989174618c8015007a266c48c896f125a085c0868359239e0a0cab889c686330c64343801512120e0434e946310d21c84789888086330c642e8892706b20bec1509739112117461bf86a90d0e0054032806300ce01a42e882a1120e2c2c43e43198d521a1c00a831904c62434585888686331a1c18c460f90564884b6d44c990da1fe4b9344c792061be447e44c585f23c62214c37f051e200c93743198d520d1c99041738c421912087c621248d00560b98015021e19f49cf88630e4a0d7418c894706060dfc1d2431980ce01941888173002a043c33e939f10ae46ac36a86ef00c61884147926f0e1e0a74379911f126e098c3fb410f802a19f40b988ff275223b200ac015021e0c6447586f911fa10a400a88fe88530c1434181730d3a4c04b204319821e00540b9964f06d21d3c477410f920600560b9810f002a267418c8963098e23044984319821e0c6413189308633043c00a899d00ca019c15a835506260dcc182868102e61b2401d803f1e1a4524802894909961324ab7410f821e019c0328319056a0c4c0de803d08520c141aa90ea885300f418290f086330c64b2784c486330c6421484c582e619fc34e89210fee0dfcb20892c885319fc0b9869d06d224dc181837f2c82257218cc01502e6212cb81893d02e65a54425829f06f613144a3410f8df200544ca810f1252593c1b488f6821f1be400a899500ca019c15a830506261be4031803b007200f40338899021e3d4c7fb8235053a3ff215ec9290b7624b20e0c6211b09005600a81c1127205cc425894f04c6248c17f84290cfe529c4b74015885215dc00a82bd063110f615082be87eb010c9a64319885215dc0e081730dde018c03380690b9a129c38a8039007e3e548ce8443234d098e1549694802b10a40b98263002a144cbd389be802b19fc0b9803b007e0c644be83f5267e5fd442b89a3235612dc275865f002a26ec93386a512810056032801507de153c9c143f582e600ec01f842b0d3a270434884eb095214ec92e886f0dea0dfc4a04319807600fc215862d24b25a344e0843d1345098e0b983f504c60c64289851b0c1e1af6bce97ec8c1f00ec01f898512ee10f6348930e8633098c0b98429087a26048e091d92fd9098e1fa8173085219fc34e8065007600fc034877504c60dd437a831910da21ac434838b25c61e3c3f2925125ae12a445e85b30b6e183c27585372842235a307c691116e50cc4a442638eea0fd4214867f02e61a7401d803f10ea0c6413185b3114e183c35e86bf0a26222c27586930d22267a445c173096e222a307c1730d3a10a43778065007600fc034884d108a4b8c9cd860f095222dc27585370a9e3aaa453d2db26c64912131c3190eea05cc1fa869d11864b5c9cd925d101221bc94f8263273a229a461c1730d3a10a425484af114e230c464929f04c52326436886b25c61f9445e426384c605ca461c42902e616dc13143198eea05cc21483f50d3a1bd4436886b10d24b8c3f29251238e4b5c96d84a90cb622f42d985b7114e0c6245ec67f007600fc30786bd0a2613ac45bc6930d2224c2453c1732842222e4aa884b127d0c6618c851690eb05cc34e888b10ea1bd2445c22502e610ac214867f0d3a00ec01f886b10d21f9492892d70a7e12a40ad833d0cca0aa427585130fee1b0243ac77502e607041bf806500c600e40d58881013a0d6c7b78f111ec91dd60b98429087a23fa3a7c84b11d910f630686210b7610f233dc30521710fd60b984290cfe1a742bb86ef00ce) (ReplayFast.packedGroup 6 0x249e04e9718924b1b2cbc04923823a00a40e34921815602b40119422923f186436985ff04565b8c017491d806200d401b80331ea211747fc49198c0a51ecb124917868e0dec91a8869238e1c8436d864f238524561bc92e48ca30dfc3284911ae42448a487c65b063d24360f381e900ea00b41f947d78d560f8c314842d095e1f5c2344013802649c2484c013258d003e009800e897b004c25e490780263032482c01328151636009858c8f9b004c3e6485b8026216a481c013274923fe009946a91fb004c9ff48fb80264c8a47cc013264923de009931e91eb004c92448f380264afa21cc013087110d600984348533004c14c48ef80264792017c013005d01de0098076864356ec190884491db1b449a04737a67614f2345c27b2c6d02d62b3868b054220f2051c13d024d01ee03d80cb0e6e1d043ee80a3016a0a1424c48eb87025872473c37f2f31135e0a984d691bf02f4bd842f58d460bd246dc6d327690b6e0a482da915b17c4b1147ed8cfa1fb2103c67f1159044609d811083db0ff4103403f8d2600fa05bc1ed016d235e3108c6a91ab032cbcb48d18d264f023dbc6930f6d0b7e34982de85cb1a4c17242e18d260b82466c34f2e49232636695e091871a0cab748c18d2659ea399c6c70e6522f60169316916f1a4cab148b38d1a5162190c683064122b634e9640914f19fcb2848a1806e4fa244cc3772ed50446077811087cb0d7c1f248918c3647d2445c68d28e9221e35a971e90eb0174027804b00c2197c33186912cc917ae2f285eb0911219632f86630a21209e04e8f688353017402d81a88903121c24085fe90470dbc1b9832b05c71a4c17147f789f64f720a5d711169a146c5a44137829604c409b850d2a911d7606e84a48ea3004c596441d82a6107426b43e586b20d74503400b8e861f24059800b07c91be61d783fd078d1a9601880cb0e39148e271815311f5016602385230a2a01622e4c6eb0dc6430a2ccc6d3055256d22c7c3e32949131e037806d0b9512c6350862307c616e42cc84a1904611a2235c0bf0c7a0e2c9b743c3806600c47a743938c061a8428d958686331a8428d95548627188c3fc87d9091e4e5a17fc7e50f321a8c17f95bb05e616ccb734309892a2562131c0130ce24afc941424f804e00ac0b84245a1920e7c85c41e3880e0f0a033c693055a0b92032c13f0251018e24a848f1ae500fe1b491e280331e9495c925d10c615042e986dc802f089413a4013802e004c00c88c0807b5e6c418401784c6004a00acfa504a24252009c019002a005c033803f002601942d9803d13b225c42c789c90b6a221c4eb403d802a004c18c8393007a243c4b7896929e2181442f87f92dfa12444b5403d80ca16cc2c7803d11fe16ec47e403d80ca16cc2c78015007a24642dd8914807b01942d9858f072600f4312868906321d74aee897f092226e201ec0650b66163c00a806300ce0a6c1c98019007a271cbfd83730961019600a806300ce0a6c1c9801900ca078c47f97fb0489078e0f1801500c6019c14d83930032019414482458626131a0f1c01506320e4c00c891d1232244434486232b4e239a034cfbf22660944882403b9fb2463c128911480270c6400a8013122226043128019130a18441c994f10512217c3fc8647092a25f2009c03f007600540098919091e188c00c891d0c220e4c00b806700d2217c3fc86430b66221a034c61129dd00ee00a80131232123c311891700320054bf9891c8027078c009848d137d004e0f1839300c601a418c843f0942004c00a80c500ca00ec0338245049e3e5c15d83091f89093e0f1801913b218441c986890d8e018c0348319087e128446d846b049a093c2e4882710ae4cfa2e4c01500c6019c14d8f0288d700644ec861100c601a418c843f094200fc1c98065283625741c781ab2189091600c89d90c220e4c34486c70c62018c0348319087e128401f8013002a031401e8ee71f5e236c99f885f10ae5bfcb5a824f12ba0e3c87b41e380c601a418c843f094200fc0098015018a006400b803d00ce123c0f182451dce3ba47d788df08d643dcb1990df0536092c872446b8c0e09341278c07104e20ba122c245002a018c01d806705360a2480042458726005403180670576091414d82892235091603280670625078e30383930d8e1a2436b848f0c0e18c4213806300d20c6421f84a1007e004c00a80c5002e019c42f88570fb21fe432386430b6617242358e9d07c2209cba8824503c63ed22e4c48f0c0e005400b8067048e092c41381e11de516ae2fe8460863316ac01fc31913ba00644f08015123e0e4ca78885f0ff21d442d9803d007e17244e5929312cd172618c8015123e00644f094f110be1fe4b3745ab87261a0c2e485ab0032005400b806705120c1448e94f110ba1f94b89891703c22424bc196ee8b93154c46d45ab80ce01941898393002a018c14d8019098f0c1438b911e8727006400a8931120e24b4490837d0cfa1fdcaba88ea857b12441f1919e80730dd495e401980321be436a801500ca018c03380692c9e173414d83130072131c47388eb11fe0c1414485bb223900e600c806700d21be42e6801500c60a6cb2797fb0072019418996cd057900e601c803d21ce3dec11c912a80331b9c2d583690d4a005400b801900d2172431986b1257a0e4c9bf45c990ca)) (q (ReplayFast.packedGroup 6 0x30361448b769817430c1d090b88123089c0488276932b31644ca8c5e980303347d44bf78b9658fc03b4bed809e104403b4be3846a0bca5eac0ef02552f060a1813b205523a6147828911d1064e0238192975b053409a4b978a6e14e427684c3170720eca3683c88bf300dc9bc45e98bf217a436785470a922dee26d93da8e6f10141d7873696bb1c0c3884b498bce17d42304b2d88ca0014aa381ec961b3dac0bc906096171a4c166867883e72c2c0f981fd03de442a0f9cb0b220207cc88e4b0b83e207fc0fd910495e344340f7911e9453542c37c4a1981f257e24f3c45512a927869f6802e93bb12b4ad749d9895a06fa4ebc6b50a2127466a58389190d27261e7802e938f521c51e8343140d27160bb81791e9d20569788fec800f092c00347a19f82119489d479583ee07ec87447758eea3df23bec84b15bd1c9e246855f101a202c3f292512eba1b02338c56d1519175e17a8a6714362b2c42586a315be0c0c97587a113fe1fc43f285510aa62ad45608a990a3652942c786c307c22b5c2d9975085ab0b5453381bb05ea138414f8a0904360d0c39342d585ea175c2a182f50ce20b5454496e9141919c63be8aca85ab0bd4338866b0cea19dc16a82c909c25e14181879513fe286c3b683430506451c1c88a348f2b5e14b748a1513ca0c242a88a128c933bdcb3f45d78ada2aa4b748a10899b5e1453543d1895a175c26642f5855229ec1548a7714aa1a8c27082f514da29d41848a7314160f4441791ab246e272453f43d1851e181c68686492daa0f4453742f58552295440a8a7d09c20ad414f8a770d46150c5388a752ec25c4434084ad0d96211c422883d24a21f8c3ca85dd099e0bd441a8a2888530c0c21443cb879600ba40ac2a909c229544e28a7f102a21a439089c6939315444f649c5855229d44e285530aa229bc539842d106a497443089c7905a282a270c2a909c229ec52a89c706fe29fc2a9855114de29d45398a77092212bc4e88a7d13924c6c53849d18922188c302957d25820e7493649c989c20aa44e38a5506fe29fc53a8a7b14ee154453983090a8629b2270c9c9138e19ac2a889d106ee13824e8c66b138e27244e787a90aa21c5c1bb8a5d14ce298452f83090a86295a234c4910c4610b423492a12db5273e1bb8379144527362e18417241a5a92270c55314b2297452d8a67139a138453249cd8aa6296431991f914bd27261bb89c8939704d40cf49c986f629aa1c1c9e7070627aa4e3c9c506ee27aa4e2c2a913d92706257935f2f1d26fe1478b7a9377527435480b510d1242648488da8c87181c3fc87d3088a5304321475182aa039c3a842638cea098a4dcc6932391095e12094c504ad26d63739062936312dc29584ea935f03e4a3446578d96125421586471062494432b830c836706cc0e349ad828605147f549a98bea17bc24449a789b2151a1f3c465000a551c1f34093811a024c13c49a5884212922c3c58723f914c60ab8530801b0d7c9cd8857001924d6340893493475f34ac240bf8c7a02fa0dcc1b903c926860af8b2e933f2d745994985892a261241fc9f9107e2caa4cec4330c6a122205fc0bf26c105868bb816122fd266e4e78ea293334cd42a24995990e123c632498f892a123454c498b95962a1c2478a92930b123c5f04239847215e4179406380c650ac6d3406380c6358c2488d5c930341ac8418641210d1a7e2f685e52d4d0e1e01b803500623dc21c2c3850d3e36aa1c2cb0d070e0e1461c497f82be20da159d657056605c24bec0710a61243e8e3925102be4d1429e85e1121d0bce1798c0a92f7174c326853a92eb210c9e242f385e630024a2c49529010bce50c897506ea251460d893f0e461584179851b17ed25e624a856292ef0aac0e44975982e251460d8bad06fe212c1818bc112ea1c548ac96a9061525d65d689451836212c5e0897506061aa41bf923710d21c8460c870f29e24f9c8ac8b97067e5804154935b2ffe2e0a4bac9450cfa1a0c60c8b9712e71c54b544945928a302a4b8c37d2211251657885510aa62fdc6008be310cf146c9a1978e8faf146c3eb431d90ce49ba179c97110d249448e382f317820dec0af8345063a4d12179caf112e625c4434925110d61f943cc8bad0d52251419f835f06ae30645cb96b917065d841818bed0b32150c60a8bd503a64b5c32d82f2928b25cc181894492e70dfc5d64971a93a2eb24b7c56310b21b724b6c49112a5141e283954292d70ac40b3833692d303e40b549678d025fe24b1c67f0f861f942be86bf03760be416f495dae225d8a473cd591a3a12546a746498c0e1254324481b8856239a346c68d0546206a4acc35d043652c24aac07327852546106821305c5253e30a92328c231844abd92da929b0b3c0e3494980620344947494781b253824a2c3a52366002239dc37f25f252722ebc5d90bae4e1a39bd66908861cea329c28f050631820dfd395127d02c632586530e6d003636e86db0b9e192c9444009927e1bd493e925d2859001e0f7800d0e8202c40038009037d250e0a984e32cd504ce0c581329283082416f493f90de50f249ec4f70aa90c6e32d831a9277086c310828f25025a823afc75f0e7d24e60af8937868a2dca496c379068e24b249ac521293d24c634884ea8e3f011438f80b6925b181414486dd23b6218a494c2852d75) (q (ReplayFast.packedGroup 6 0x545c79b4f51830e58a27a7c7071d2d3cde74e8bc6800f42ac7d68f37205e001c84d4f4982d20abc0174f418d1256aa79bd0b9205e0bb484d497da1023e7c232907c824b108c4be85cb041a049278cc9f313d615b44f64e89a57a3a2253ed67114160d7453e40a1814214ba768c433224522b6b2480a686671e5457840a189be031c78c84571d3a3c6420f80c70666155c23e96290da222b429b814d1e820ad4219863900d23b4479b80a09da3150c40a8ed1064a0dba7a0c0c7066658a4034854306e620544f48a0106b2430a78ccf1901ae09ec06383330aae3d0478c4f47a6e252927a0cefb0c721b4479ed3a32a793c6619996292a3209ec0638557086601a414e8bc71c5e0f54b984ed19e0611542ff4e0382ea05dc7c548ad818e0ccc03492bd2a2e4cf4a8b96290b632d9c86e43339d3a01a4a8c94bb04f6154c0638ed10e0e1c240c783911e324e241998e031c5e043430c87b90b6222b41f8948508c13c66a8b8bc69dff2b4486e4ed180d24af40349517297609ec5c6d30d178d190682a90390c82414a5bdc641231d1c7ea43835b171917c62f885e516f506be0d7871e9d6b44fc889916120a63f54066813d000d3a8638485fe9d2302b440a4c0b981642aa063ce9d04f64c3434580c700d215247228e2f178d25467be8f950c823e42063ce9d018d09c64fd8ef70b76469a063d5110a921bac03495190d1609c45e3852f09b6134c26e95190da238bca8b85930d62472c4dc93908187400c80e8641203102460638091018509c62b8856f2bd63cba048c63b04e2024234bc027004a5974a5b45c786e60dbc34b87b7055215c479789510b8d38aeb99836e978f475c85549c589ba134c26d8b490cf1041608289e50c2628021dbc2c9272104164fc89f5152a2802034c52f09be14bc4e283b700d22f1c0b686fb0e0618e436887170d221b9c3718e2b02d6041411d85f7066938ae0468efb103d0ede29783b7138b1c5c2a18eb4876f2f1c0d2871704f6546434884d309b65f8c3718543015a20541db8e2f2a2e164c8e582d527210ede74e8bc7034a546438b8703268e0edc77f89c51de137de84f8f6102f63fa25e3c55300d12eb609e8ea08b5717b42d549c59d2219047688e2b07364282034c0690a5d265e1478ae893170aa43b0406980d21c0c2ab827b014e008c99680d7261a2eb40cf4977add227aa034ced300d122f61a2835f06b62f1a034c4df1e221bfc37d80692a22546434986d10e2e134c26d86e3076e15bc34b95251e3219e440a82d4876f54044bb406989be01a2199d38d07aa4e12034ced304f61a2c38b8e9d1dfe4c343738069224a205474640698e2e1b8c37384db09a61a4413d930d1d3a1bfc37d87030d162714034856f1bed01a613d930d1dfe3a74a8c86d10cf2262c1999391055e17fc13c8593132e078471783b7117a01a24e2c27b261a3bfc34589c49e730e7c84f497792ee0b82768ced121813cde14789e4879710d41e58c1693c357144b589e092ef25dc16e4f35864e0dba4e2c81513893b7e368823b1dbe2072753c7cd05c13a46acf8e9121512d0659a8ea7091e2d02799cf651ec20e847b14ea185da001a73cc2ab05c525f6211897d0b95380e9c48e032ea139867308e7921c207e488e4e859d0a3a8278dc605118d3c66371881c938b1b147784815902a2714a1a8fe09e1b0d141af8b309e074bec73d4f0191e60db2361c41d05961b0a77fc1592bfa14da77dd2ed13513bde4f7849513f13bce124824d1f453a363628e8c9de342cc862839b21793ba610181b89dcf3da40bc905e9c075bbc1f8802d03c137066e08e031b82123c6ec4edf871e05aa76bc08701f205c2769c5430e2d3b4684f86412179378e8608ff302f63db2540c5bb0b72378a4c5c6d110391b164c5898f09222a02361c15326ad00f601e86468c971b0c32586c49d9f0ac401749c993924d220e5c1cb20693a6e1be9118982f00bc14c83bc85735a5c3234069ab3e09cc60b899500d2091e74d9776845f08bc123809e856f0ae47f38feb056e3fb2762cfef21660aec8484ec38d125f42022c047008a01047d94ebf88464a3275ec6172d213ade27b827b23d13ad6345854d093933ce6798fdb027a3faa753cb35167532de9a98491196d38be21185cd1c5e01c47494e9fa9fa03a274ec5c51d39398673c8e609bef15c46fb4e9d84f64ab429b4e9b8512316274bc32f0cf139fe0298e7f1df63c1411c8ede9d2b2dfc144828f16ee0c245be4b678b7616e45b34e93882a4caa748c6412df238aa571c28915c53a3e2e585c3041a5d32746d0a51d1742cc1d090bc9d1318ec9b04c1b9802306a0fac1f503f6422a600c0d5180139e60fe81f503f607cc8774e619cc207ce0f595c703e539860fb81ff21cd38ae84e8641216d1a96352873d297d37e6026820300ed2066a2a8f5e8573206415c82bb211936c63a3873d2cbd35760c885109a1b17b411191d0822f00cc08b4c17982e3062679c1410276409239cc74d0e72599a635c04d00ed07560d781d498c3032c0698fba987f082410782dc987330fc61c4b35892a124459a4c3f81a6033c7a44c399ed2032c7d440a1883e400c7e08f7d207204443a68b970e7202844aa4c1ba92e50447dd4c198b72398260bc5bb1b81028621f80a096ff0a3c1448b7e96f30a3c1448b78982b1a4c4a891cb0b95) (ReplayFast.packedGroup 6 0xe741cd909c9dd342bc1d090a08ebf01fca4c80f30ebd35a66c68dab2732366259ecb3d1b512d466bc848d1ad12ccebda8e3295ff2ccc58f856d16a12be657f8af90ada2bea6d0cd992f0a34f26a2cd452f0a368276ecdb72f0a35623beca7b0efa299a75bcdab2f0a353a59ecb3d1cdd263e4c78a889c230e0497c8d209b87378404e8c129b8329844258a76992b37a42468e1084973e641258ffa972f2e5c5554c618c325a425cbca7f0ada29aa5c6cda706f639b22cbd05120aa165c8194b6386060c1464a4b3d909635324cdc01d003605ac781887893030ff4232800092f70e2c14a46db8dba25ec36d46518d521942361d25324aa1b6a2f4d1ab23bd14ae17d873a89eb243c1bd83b689271ff4a4e43b790d20022138cb3d091a2d0a046c08d04e256fc13a83b70bd214ac3738295301a199c33a9263258a0dacb0082e2876f15bc2b887170aa22d9cac542758e2a3b6a138c08d2b7e266c4c08691096e14ac13886cf0dd61b9c2a184df09b65afc13a9347284213e42a78f9125e63bfa138c4930aa213e427a899b0d9e0edc04695bf0dd21bac3738f910d862604295854309b65afc13a934725e609c2249c5131302266c2a1808d0d9e14ac27a86e90dd6136c13a934709261b9cadf83b721b1124e26e97a71b8109d610882750f8e1ad4249499b930212dc27c8eb706e526062f4808c92a318ec1128ee904f917a62e293b9255a14e226ec9511f2612446e143e78a5614b4b2b43c38c0a496a1dbc08d083e547c1db85c5083e5fba12ec25d04ce17fa1dbc08d083e3a94245833f0a9a0f0c13f8513076e2dc45b197ad13350f0e046841f0a9e3a9201ec60500790ede30286dd10be21843fc87230c8e157c3108b64811b5f8c04683b71e5e33d476d43b7811a54ccc0581ab1db502361f384db096e13740468157078653e40d5806d0bd2131ca0f86b50cf226042a486eb076d260626e85e90cf2016c67a84db0a8617c42d58619021a17fc4dc8f0092a312547c94249a62209241268fb68eeb1d5c41d45c7a3c223521f3c08d0786055ca51421387fe0f9a09cd0151f1a05d483d40eb8eea400a046d7e302720f0c0468f6909ba136cb4180eb0d6a171a075c139011a3da425b84dd1ec2021c76e96f6811b04e41e18423258a254426e84b709b603ac35a808d1f2103ae2118e8f2a063afc411408d92a213741e185510a5a12dc09c84230d6a3d844c085490d9e1bac11d881d02e218dc31a808d093a03acb2b8213072a3b3a4c0c54306dd254609c89510786108ca5180710b961ad42a386e909ea3e424a8c5450786108ca51814d02724b14276843f032a254209cd7e3027125261f7899c8b8f170c27dc61918c10ede1db85928927164c1db867882730f0c21192c50272547424984dd096e136c27d854909f21b3c3758679171a164c2e6806d015913ee26d84b709ba108c2a1845f18c21ad42e34493aabe151422e845f0a8e1b3c3748593171a434a09cc3c308464b1427d81390a5a418c7fa902f25ea2e5a09cc4fb0786108c96294a302b204e427690ab1fea42e47b7902f107607ec02189810eb210fc4a48955092643621f4c3af07fa0fa27dac63d07293d468678b2d21a92e3610683b6930313b48558f6f01a23fd47b790631f6a40ba4a8d0ab1fea3dbc8178f511f590f0e4a88cf509f6254420f951d258a5f8c4c084db09da0f0a4c0c9513012153c4c043c3878640ba4c0c951083e1da4bf193b93012129c22894210a8e4d1c2d8495189f65f8c4a894f9178d2546bf1864112a23efc5c6852b0a5a137c0618bc7172e061c0ba8980971b5f8c9dc8b8c9f7f5f8c4a884f909ea19047df84dd0a5614b426f8f91018626040ba8b969f7f4ee4baa8bc69f7720ec005875880030b9c39680010e3a1d043e280b303da3f421e1c3c300863dbc7fa90dd2156433c09d883b03fa0344bfe4fb590764b4cb334fb3817a2d327d7ca0313da212c4f54f4982ce3d22494c60912513ea6302972c9f4b0d5ca2e4fa3870249ca7cfc13b2a81369606f8da497ab04ec5ea494d84162532078c03301e13e5e33f938a9f27382c2478de096f72dec8c54f919ec205b27bdc36902d93dc686a9635219d3db64258a089ed7039c2524371877a0dc27b4d3b92659237e46f9802921b16944864e618d661c520f9c1f31cc13d8636994049ebf154438a4f5190761d543ac87350e86281414288d49e6f42ac7d680cd000d3b3e12290aa8e73034c39c4eb78f6e0dba75acc13050a322a74ec63d29e6448a0fac1f5211207dc84e4a97952e22ba5bed237247a05ca3e6c289051e2df216ac2dd05aa0b821b8c7cd06e24a5c7674e2f8c0618241794da5abe654da630c4232d4a170a4e2c0e7300d09d6211921c824b033c06a8fc08143028475a40c781a23182060d19d08863e52050d05322260bb48b04069814201a413d932c80d3028403480c7138a06540608125257a4efc2ab816d2c424f3c24294b6818302844e2808d236a0654063855702da5884297827b2a3218e424284db01825d442d5838d03ca3a7413a49c5818e028403486d10a5e54644e28e2f0846545cbe986190d2a4af431986b1103e3b7a4e2c0690142031c2978f3727ae3d7c0b6924d138a107c99e8eb7270a3d442d849c58c721b442448da5257a1ac419789c49ebf155c79bd4bb00d202840cb8187257a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa547ba4909885a4864bc748379c82394cbeb8e088cab12bcbc792d71b7d05be17d8ef8818b0f5434a9690816b054c05a80c502de38fc35383692d72321c84786f110e21c941c08763181d1746b828c0e82df054c05a80c506d21a4c0b781c18e2a4cd20b7c153018a02d41b496b90fd60a544c581c106b63dd404e979f18bd03160b780c4884b0c14341969882df05bc2128cec892710cc4844425981e0d842958d4a82df1a9c05a81530c4205bc2498cd5172a338c584835b2d1a32fc212842d0c363324484979f1855124e310924110d61e3c249963d017a34b2249cbeb1f4a2eaa0b7c6210d4e02d40b78ce30de212bc434925125ae150c65f416f816a150c31081c12c7a34646c2901b17fd02d62a380b51c7e39045fa83671172215c8d5926f1a6502d635380b51cd6303c30983671ca212bc9cd97d4816b054c05a82a9112a05bcb47815b106d05be310889502de35342148c1082df1a9c9449088816b02d4062ce3f19b62fd4b1e8d32816b19540a980c509261524310838b1f261b240b78d4d19de394c37884af10d202d49288e630d2a0f54086933d0b023184ae192971fca056cb6b8e0882df188437892211d8503167c986550d92423c0b780c50ba235346778c891ca6304421d8389050a12bc304886916fa02d42d9933d1cc5174684789d0818b0314735416fa11e1a9c32a81c102de394c7288ce318fa374c2e8907c892739ac72884931a9505be9448dde82a7054c0b780bd1b011deeb82877b236d0c4e303831282a705bc0a98dab1b1a1a9c6d386210de221a49288543212105be75b8345109634f469995cd02dd25c671a8e4f0ede37fa34bcd3318ea4c1c71e468b98ca4bdc69141538d163ada062d2891ca103067378f1b1c15005e06080691596030434b838f00d209eca8c95111d224a5c14e85531a96540418180c503ca25c431d8016818b0e3c3199389018a14dc912815301ae4202748c0c100d238fc72884af0d42144c0ad85531c0e10b42a087ff0fe21f9427883e107c6399c31986b10b5216cc881864a92e3352c7338c8703ce25c234bc0c100d2154c7038e3f1ca212bc6d3815f085a150440292b91132352a0a6ce3f1cd63944607867d2fb2215c93f978f0aa6381a062c27b271214dc0a6819f0d2e03126d1cda71ca2057c6d14dd9ae0e35226d1ce3f1cd6369c72884af0a7a4974be78c0e9ad3425c9794b8d88fa067a59ec501023928e633e8a39289d1a2e345884b167a42cc69e468b9b1a36a4bfa8d98818314bc6b480c1159e2abc1c2cacb0c4242a2060c0c104f65464a888715053a42ac2aa92270fd503066b4852f01820cfc1c2854304f6544426f8e90870b09ec6b4852f0182150ca66951109be1c5485740c19ad2544406087150a5e137c979852f0a8609ec05640c19ad254442aa8197032a09ec29787150a865334345815b0d221b3ca8c84db21b2430c86486eb171a03049a4829d0709030638a95190a26507c6d18de11cca16ec0604da3af4e3764be68da2870b3bec12795170c6a2074a6e8e9d070935a66b48e0d959e2abc56697f5157535a644a951104f614bc3868d690aaa54642a484df1c1a10cc97a845f12120a6c3f590aa9ad31c346b4951106de430a706d0b71c1a390441b8e6a9c1b1a7433e944f1c1a215c40891ab2ad2394285bce431cde3954a2784af2af135a659e867d06a635a2859d7f51a6542c631a86b6a15f3fd40bd8f6ea153150c55d8d85150d42961c58a30a14709fc9138eb4a13b00949078278a12f1b9c40a50919b1a358c96d8d98a11f1884a2049d18d4e274443487211d8633b48e78c0e9d873b0c9448ce293a358944e8927ca0fb22e483e8ddca1170decaea927ca11331f4bf48bfea03758f469e48378d4e188441b86f12036394a841d33d1b4542067f58f6302ea4162800c677200141f6be38ceca0c301043525055868a369a806cf8d226a03445d640bba41e02ea5f1cbe322413f3e839900d02ea3e125d6d135209a3f3c8ac8bad222140ce1cf9150a04b3dfc802817520d9406e302947a96f72dec89a50199e7a02b26f5c5211bd540560658584a01307c40fd9106a00f032c7d64b4980a60efc5a4500192060cf2588cb4f164a2bacb748b109ffb449c8b6839f22953fee28d8dea9fbb146c66c4dc58a36371279cc51b1af937162908dc499a3148428d8cd0966b42fc863839b216909c659a827097c745c48798be31f093ba603e807f1e99121ea9d833904560f2a0a1c13f028605147ee425f890e097a71dcee921763ce485640a385d6028a6ecce3b1c9a376425796c69bbf36146ef498597a626146074ff3827e3fca7fcc5210a362a7a7f6c0e31fda4b527fbc51b14253fce0a290249f5700dc01a908e91df3f648538fab216a40ac5d69096842308444778ed1052d3fb69d1844a9fcf13bc7dd4fe5ac8606cca654f0394f62b741a88a1a931f1b144c7438387063c0c5124cf999f2293c56e834d14f513262648ea29fc301bcbbe44dd89ba32521b1cbc506c632c27edccd70a2a33827ecd0a7019a3eaa7eac5ff2c925ee27e2c1df04ed3efe33e94268d7f1a7491586be9f271a9c3548d328383303c5ff8bf503822f4a7b4d63114853cbeb1e89ea9e070e0450143df85460d041ef4f01ae22146c70b4a7d89ba39b24acc61312b122f645e8a7c9dff01ccbb94ee99dd2) (ReplayFast.packedGroup 6 0x86cb6f877924fe274c73a443d849e560a1eec3dd25f910961818cfe87bb497443797ec84ab18b412a43d9909634aa1dac84b1a8109560af842d04a90c6e1a289a2862723345e8430f84463f12177c2890c0e16e45be4263870230ca006c6a7095e003212ac3452f9a57bc845424182be17541bd801910aa484c18d42179a5237ca0a6c84b1a2d030633e8320816b02d42a98017155e02d40a68a931596188c10b80c115921dbc2dc921f1066491c50b40c1957618cc35880c107b9085e5658a93159a125c564876f0cfa208439088952fa1053600b8acb0f0629da060c5432f1e1a2c5434017816a154c05e80b5029a14a41c7801704825aa495e80c10c76089493194510cd20654912827d0b8a46c410191f303ca0a74016806f098e48bc10b8e251c4633545f588071c41085e2a183d91261030605e87eb042e150c7098e251c464f3466a86a10182109210bc2551c7e39446438e071cce303c6ee86cb0c565e3c2b482172d02200212ac49d052a1fac060956504aa3c2c783913f05de26544c286a1042e24241874241816a0534294824104c61b9c31d838f09a25cac0ca89512449090613180bd0bbe098c05a814d048214a2177c0c10d9638f46fa8c7505de2fd2187cbe11c0a3324304842485df10b42b4959684ab38d47288e4f0d4216e41874241871e1b8c373854312d657143278241240e1fac1158255190e399c6ee8d4b181e0df4315877a84ab0304ab2858d0c8a20cc4188839243e494439286972f1e1b7a120c3b52bea09046438e071cce352c67682a105dd09061c7864f0caa200441287f904aa0c4c3b782411b36376a1dace3f1c7a34cc63a86ad19b50c4e6328e050d5a3322131c0b5029a14a4319963f06260ed437186e70a8a098c26843b5816a053429483132c7e18cc2b880170a025abc1c786e30dce150c2b295c52e5623d40b48195076a489449885c502390c4e05a814d0a520e3c21e86b10c6602f41898e131c4a37bc6968c6f06fa5e3c400881717d50c4e21e83131c7e31d41448d3306fa37d42a1849d1b9a123c14a912e86271ac431985430caa2004402877f0ff21c943f586df0e660c0c36c83130ba2321a36ccc5f0db22f4a399cd4b180e346236fcd2318ca5edc5f046d986b64f2a21ec6b10c6637fc7288d3d0db2374c32783132d5e1e444268ce3114e10f4add978b1c991b6605e85431c31193e7288c7d051234f41be83031bfe12746e9848f22a6438c8974529816a154c294461fa7e2193cb5145298a5238fc6c68d332dd22fd2294c5290db2369c28b8d730c3e16e43b7921f10661daa36cc5290dbe12bc0af83450f021b646a58e070ec2226236cc15f095e1b643994781895e38146ec8761885a2e1236cc42d0db11b7e7288e4f12e2187c2dc921f1066491c5ff46d98a824b7c3b745df9c2638949e68def1c4631bc3b785b9243e20cc9684529816a14a46c68e350aa6057c6fa8d3311321e9492e91ee8a5302d42a980b5029a1ac431980bd0db21b7c25787611b4e36046b986230bbe20043fc83131ac614a43b5d247177d1d860af8761085a1504400880525725c1c6a5862311922eaa3b0ce070e67348cb748be08dbf1e046cc430f9ca237fc5ff8ce30c4618241478683061d1b6682a83451b0235cc2a190911ac61a2e18988008bbf4b046b945298b6616ec8414385854e0c0c48a4321af46054a17fc2a105fd0c6e18d970082a7057c98e81d6829b02d40a680b502a60e3c29483851cd20c841548c110c12154c30f85691ca61b2c7208e09085a1dbc4109251061a5c5441b43218b7215a472986cb1c8212bc67783211a990e1629480b50aa60e122c6c5b30b7230644de89c8870b181433e88950db2217c42e88250fca0e1412a85b9276114a605a8153092f0e3ca2140c58c320312177c6af03a60df43cd859c82cf0bec9d54153816a054c6d48d4d0aa6394c0af8837100a4ae444c4153816a054c1c882ef1b46181433e81671b1a3664ad5852882cf154ca21816683af1b6442b927f02be14fc29e85e10cb61b7a0b3c6050cfa1b6442b89d310be209442e825512e20e14b6181d682a702d417781531b1a369c6cc8605118e14a20a9cda30cfa181436c885724fe274c0a98167054e34ccbc785530d150e16302867d12e238f4ad58e0484ab34cc691876f1a91090663a876f1909054e0b3815f02a61b7c63a85e12b79059e63e92f71a79054e10f92f70dbe057c69e40c18c4a187c64240b5818202d45678aaf070a0f72060ce0d016b02d406087610a86600a060c761087e02d472181530bbe39540608c1305525a3c6458217056a39bc1b386131cda3ad431288b9118e00f442f877f0f0e1fe412093f92cc624a420684970fba1f6c3b5873d2cbe09542dd9626818302d472181530ec2177c0b4816702b639547378c1306ce184c4e18e6d1172030442f885721461fe493f95bd0bb219142d9858d0b7639922efc0b51cde304c30987611c86054c6788e55095e4dec42b927f2f1e382c2ef898b1cd9177e2ef8d4f0d5e1cca4c5ce6f1826184c9bd885f0efe0d9c851931527f239940dd810d0a8d10f618183570d0610f23b0c0b502a639b44e88c131b860d6c14787610e2a370c6098cf11cda0a3c6a782fb0616447cb5f8f828ec30aa41b496b90ec2262a4e8c0b51caa37847218e6f1cda181c9f093c49317)) (q (ReplayFast.packedGroup 6 0x22e442b886324fe1c94aef815b19460c84618838b044a5cca190c2892db90c6e00682b706ae0c6c71c8e4b0d120c846cb871306e6191486181872e550c6e05a836506360adc00685db06ae1c44861818f254e45ccb678c928bb70adc1b9431b856e0db405a800d06ae0c6c1b2c3650a3b5d04430431b9cbe36e40af87132186061c83c400d856e176c28e831b0d1a0d7c0068cbd2862215c8d5949d19351a366618ce725b64974437949d194114762ed82b719be33641af87fd0d190c6e2ed831b06be003448c8ce486371a9c15b80b50bb60c6c67384af273620242b08563081614745cd8ce71aea1a9c257939b0f5610fc6508ccd125e24cc1bf873b06020e9c13f80d5244e4b34bcf8c2e863718a418d8cd909ea32aa18dc31b001a1d9c656431b99660c6c67347678d4e0dec48b92850b9e21a439095588d1b527464c4629868a0d7c65945db856e0dcc1ab852b0bb618a41b2868910ae49fc3468d31174e20447d1815b2e5630d2346d3990d1918a615b83570a5634e431480b48bb70d5c295876706ca215c8d589d30bb6341c0068d048ecf350c69c831b1a211a3648c8d40856f0adc00b465180b6497a22cc6a112a10e9629790be86c30d1427a43498d3a0c14151837b288e5412189cdc5013a543215bc31306920adc6708cfb19d225b41848ccf198a1e0c6188b9d19460df43b187b30e4615842a18fda856f0d2418982b71c9239741b08de925b6201493f87670e4a20241ab8563192a11646488d5905f60df41d244599bd20d5c913846b04fe5afc101964318420eac6c8809d28f20be440c436186920adc724868d0a8638ca15bc35706920c4c15b836118f619446e88607092a5ab422c465186920adc189836118f60a241ab8d3b05420bec1d587af0f1e22cc2a18e1686c30e2c2aa922708d61e0c1018dd117fa16349578d91092a209a15bc35706920adc3cd86510612318c68e82890d5e0bec1d583610f5d19466418dd70c0e1254328479b856e0d2430d868d0a860d5c4988bf11a5e0bec1be93cb1daa1ebc716868f29551946b978458856f0d2418986510aaa489c2358203255e17143b796431b224a6415b8ec511ce1b9cad44781a44e1552328c34906261e0c2a1892886930c4c1a4865119ba336431085e9198e1e04613979f06b62e423c0d22704fe1e0c65d86070f3519461a486a7119a3394257939b0f56194461683810ec62e62328c349119a33943288cc125b64974437949d193d1946466834919ca12bc189861b0926332c3288780919b5894ba0886e8f07186c249434986ae18a41a483130c520d5c29588eb0f0630d43108d311a2e17a430384951a3e489c13f82b891170a3c30482b88f37125415c47838c3618a41ab83130a5623ac69885e9186a124c68f462986ae14ac31487818d4e3504257939b0def20249ce46298d4e589443583618fca35921a4c52b1a6d0c4e189834919c2365c71c835702be0d821a4c313069233746c98e3706ae13d21a4c3130c420d246558cd9068a243c43486f686930c4c1ab8629069117a624885631016202492885e88c530d5c3108313054618a40af908a8d2f25548244361922a34ea1a4c52b1a090c4e189834906c233ec65a8cc519d20d1424a890f24ed0d8618983490f360c4c1ab894f06260d241ab86970f050d261898543069232d466b8fdb26fa33a21a4c78111150c4e38a834906260d821a4c543119a1a341b58349177239146c386871b052546bac8d648f3736dc6b5879b092a4aaa15cc2b90ac5253e72e815f122a3562498c68d18e524a63468e1f1c6625b46f9491586ee0beca8348cd8d4e23346568ca9095e1454484d39b1b65233618d837b2766334a1b0c8cd063632c41b08ca4919b33941b08cbc91171a346c4478186ae0a8c3468e1f0f022fc2346c88b0a2a50e21a4c35706360dec4668ea30d1a21a41a48be88d2f12543038563101e202c3e987f9121e1a5c60488f5888e17644a747839ad62f6c3c18dd686270d5c295831306c2343c466c6a706360dec60297dd0de90d864a2962486270d5c29586a706262f5c6b383611ba90c4eb1288710e4a33fc18d837b0625232646490d928e65fc2464c18721b115ae2b591a4918f231c6de84951bf5231e2489456912b01a48d2485589225c8a41cd6f310d520de28a8ffa904316e4b6d923f1f51201e2c78cf68ba7491454a88470ba656023eed56d24891f6e2d983e12ea2145a3d3c15b23dd0a16142803c8f4b188c911460f8d3a19f4307414d829a35821dac3b51b391c6e78f86e71e850d861b0821b0546057c38d831e8f3746ac93f97eb1ad51e4663f8e5b2fce30122c6d68328e616323c1c2a30f03086c0af831f0f4e577a34bc69718111dee0ad972a8c5318a471b41658156059405645d58d3a0c1418185d518451de60128023018a04823b7c2950b8a2cf23b5c38130751d863298bd68e670a0c5fc46df86163b3a2eacd2110e21c941c08e11074e175414483051731187e2dc830306fa187a36cc67d2d3d1ab61ad84288d2f02746eb468b8d525fa232ac30322a1193e1828303193519161b98295171244b2315c613180918a65f98cd92c7a34c22efc35f289d16761be862b236d128e25191ee88df18a41f187d9104a11bca50859c8bab0e0494a45d18c26231a2c6c0ab015a035c011806b139514a631b8278892f) (q (ReplayFast.packedGroup 6 0xd24684415d8cf6025c00185510a9e0dac006915116c6193cb55895109ea150c35e8424827303ac32f839f02710336001854f0aa219ec066815b11d642e2066c67b012e000c2a8854f019a121c1ee827f09da4bcc85c845f2b9e4a2c5b1864f2d56418c81790db02ba01943ad87770a5a0dd41c09297033e0f6c2bd909303aa426a296d1dd24e90f76b5f854321721e6c5b1864f07ba5aaa243c67b025d117ea2d9062825f0dac00690c2819b19ec066800313860cfc2a890b92d563b3c1c585d4819b0dac4e14097812e000c2a8818b1392000c04b850b033606442a8812f0096151c2a484870c51025e1b980030a9e033433d84ed012e53ec0728f2b254e063412181ab1d4a219c0a7901320963f348bf90791076033c4984097800615442a780cd0cf61dbc85c89ad0a8e152498580e108ba113c22f84b7012e043431486d3274617fcb6086652b6626c449e852d1bf21f1c2d7863f0ef623aa3b7c0cd0ede000c2a886298006153c33d836d0c5103364e58f2b0006153c953818d0316063c7b583730cf6219c83c904b1f9a45448969173019a03cc12680a312634784b0d46298c5224c48a849cb8cf6000c2a88c0b1393000c19f867b0a9e24c485c49c38cf6302a4ded0431359025eac58eb3012d05de0bb9062935b42bc86149a3a00e3dba4cad02f10763fd24c8c3d50d2a13aa1fac13d07e919064c2913e8bb715c435a85da8187030c41d8640931b400c41d90389317418c7a88fac930341448278f9d1302414a4c2d13b1f8244dc596906a92e310042039190800f306c679800692ab05942a1812092a3237cb558b630f3618b4aa8417b92a205e40bd8fe292a33d4c0bb8f5a929f1694c0c412182460484035969291d75aac34e88ea926717f41158c16923324647b149318c9e5aac5b186c32d3524be1318d1318825e1462b4929adb23faa48cc17920b1035625b8510819b033406a8fca91df3fcc47745838da6160a32cc3570cb1245eb47822504e614a40dc4109897e0ac408449158ed632423cdc3050f3523ae32796ab09462d8a473c76b17111376031837b09b9191605e898d13221912459c61b2d050fd617583f4874b03741d24409881a22cc8d1840923251ff63fe9056919b233486b840721952336205840521991036205840c917326b445c42179666124410b8d7a88f35c446c384911ad90e9623c83a4917342d40a08ff0881b101420691989167101c20791948083010c0208f9a90df41dc7c481752021219e1f292d8904f102c2029174903333c464e884b195d201e83a900f02ea3e1a3fec1771fd11eee77383648cf719ec38a426386f6098a3b3c205241d1cbe13980df2cf24e8c84e472b928a002238fc59f0c7d137626e8a7c8d1b417c0bb8fee8c530d5c314467b8aa2000a322c40b0e5d0e9620984a4801b0d1438f4003802e00342a9868d074a000c33d838f032e191418590630ffa42e233dc00d0aa61a341d2800310321caca28830b0322432485c902f0ece193c5b182eb0cf51cae39588070f75206634683a50006191418590c921720ddc3b3864f0cf62d8a403c295287d1eee6168c27185225b4612468d802e201c00687bb074a000c2a98187031a062c0c797df02024af419f951110321914a28829503ce520c6688543056e1a34050481990323f74668890f0a86202c3468562903342143fe9164900f0034bef83a50006154c0c3818f289a19141a2907922a21ff60af864e8f771ff405a87bb00060e94006855306da0e3c95e830b21721d9c3278b6312da5e3c9ae88068ffb1eec1d294030006339c66f80b5001a154c4338ccc8def49fc37b47bb86e602d400183a5001a154c0c3818f289a18a4322917320f20ddc0af8c9a8f370c0c64b4767860632621d2c017000600342a983a506b61cae5cc8b91171e25b45c94645996232ac653896d19590e9600687170aa6005c00183a5093a1a341b28187074a3c4438b8003002e00342a983a5093a1a341b295110ad6334434897df0e061bfc37d86d11e3a1b8c2ed86448d1b32dca0646459ffa403c83a80e502ea1eec7c343a58e2e005c0018645254e5f8c2a18cd10749191638b800d0da2000c00b86ff0e061b9c2a18cd10a5e3c8483b90bf2fbe57ec3229011225205d422c8f888cf725b464f445981c23cf2190d02508b20e7c7e740c1860a0c2c856400380060c2c33d830b00060d5c060872b06e503061ab83052159000e00680170aa60304a8897df030e06340c5818f00060c8495e868d01be06ac03983f725860c148b28fc722ba458481e84651bd51a36afd97df060a197e805907102ea3e0a190c6d10dfe0c146ad95fb2fbe0d5c3cd85470c361a348124003801a063c0c397df2a2203041ab87670cbe19a437d854306e60c840a781ab023a0394001903322e50c86ad9832120f11d9e3b380c10a860dca3b3c00d031e5f7c1ab87670f5253ec3d9d17322a20e7c896479b860a3c3a3b3ced301811a36b2496788c8b45341cf916e8bb7053c9ab44599ffe3dd40ba90668643380c80940c1802e030422c85db093a231c19097df060a45822edc459018215241ab849d118e0d94bef830527d50d9637390bc8643127446390d886370ddc1bc8c5918790ade77f90488183154c006c31b001a0c8465a82b719fa0d7c0608ce886430adc006831b19c233f41af8ce919f6) (ReplayFast.packedGroup 6 0x64406683690dd654a41938efd2d064cb4821845d29d607542a1806d0192169c35a948b03ca09cc1678bac8b4f01b403780010d2615542d391d129160b8a2d3c67b1d1d0c9e066800106d213a40c88195032e43242d384ed064d169e2748197219200040668369002e169c29790db1e02171e1bd97111e71169e2aa846309d206448178001032a0ad42618ff51ede3eb409d80ef1b620452249c2730b4e3a72193cd131ede3eb42e38994859f237c131967712ba3512066c4e903220654000869306de15242a382a9065a0b3c996904308ba54f406480cd0aaa09ec19342cf86de000415485470a9213a40c881950d260b3c8f690d3261e114461c83da859f13a42a4836f065a065c2aa82cf052a124ca65861923fa580441142cf8aaa151c2a4836f032e056c19f80012156489c5c38b890d3a3b3c167810d10861b7442b927f2356204441587909233115449844e980021a4c0b6855b0ab20aa41b490d30a92151c219930f07aa56d422d85c311b643745b384e8904319f441045a38a224d542d1945e922b11f424e48ef8da20004349968303aa1c14a9e44f58bda067ca6c85490a8e2e3427a45fb8be617ec2f68a1886e34e8c035805b00de17cc2f685fb2c9217f400086930a6e594c749837121a522ce8318ff52d66233407890da906f137cba44425906e37aa19ad5b5090d05660ac951906210c9e24183da839f13748b0839f227d05968c6918b230e413427788c6819b434c98740018242000433a85f7019a0cd4af18326819b073c04bc717064d000604b80030002059421281a506162554066442582ca073e373832682cb025c09086d306e6073c212816511661bfc37d953d024601ac9d148b390ce000c424c1a5218510961b980010616000c0d280cd884a03320e7c003034a1c4400181ce8dc340245784327800607ce0d281cf8616109485c4001812e04843698003064e51a400081cf03e61b8437d823a83e722cc9e893fd089e21220e7c0030242025c1938001034a1c5477e932d291e302a000d469020e03fc4d79621208622cc0d286d301ae0cb477e86e90dce3e4460d9683265a150c22e953d00de01b4a4793b92d221c142e681cf19e6156c2ac840903e65254231848309da0004212915c864f000c38b832706161094433915090931b4c1988ea0864f1c5c04b8efd02420c9c00186df834a1b7a225c6c10895025e04b8003034a0c2c212827d2fc6069485c451191de3cda274cb6d16de2c0c34e98008247048c274935688ff5adc84f4425860a0c0c582432b8a362c4a13ec919215909d609e8145205506e6351869d163d025e0908003034a025c33a85f70bde199c13a81b9066a1c0c76d41b9864e5f8c385409782421b4c00181b9012e1b8437187150df61bfc69a40978656000c0d289ad23e647c404b41b98e2e151c2a4832b00060694090847f135a573c07c91f323e2570427384d928ce532403881b9109218e4961953e83730cd4335855b0ab2109428881b9090609f414a8c0a88ff151c1958003034a0484369832f135a03e48f984e909b20254a3386790e0e24541cc432b80060694090832706e61b9c195855b0aae1acc931847e865704841b986e7064e000c0d2832b0c7a11fe14a86de86570dcc3758121065a1b4c2408003034a24c461c86e90dce0c9c1958583012a11fc07f80f9127a153418583db12a3546413d829d1d9d24f600181a518720484369855921a60f6a498c47308f6160a494c5c51d9d24760d28ece8d4b07dc352491781ce47a248ac6d30ab2156c8f688db0c7a279c24447fd96b22db4a278b611e8e2d4a1b5c4550892160a097d3d70911048600181a5001a0dac764836b0ffa000c0d28915123a1b3c09785430c3604840bb87150e061bfcb248459122e029a097c91d0d9e245400181a5025e1c5437186ff2e6924761b5800d0006069438b90c2922b0dac00687fd0006069476588151252247422f86e11229247600181a50ffa0dac4948815001a3b2c348891d0e2a0c2c38186fb26ae171471d49298e2e117a48ec36b000606943fe845e922f523c71d4915ae1e23ae37d871491cf1acc2ab43dba6e60f6a40cc3971d9d1ff6001816c8ef7146c4634177a18605dc7fa449f8832127a3b7d4372e7d1c7e35d8f95210e05d480e46c188f63daa33dc5a1133919969c08f708cb31ff484f464f96822d8201dcfb315f200ec5b38b1b169e2dac9ba8b688c53023403445db961a42fa22fc45f218517560398922890f121c20645af95ce2bdc4258ae489eb139c0be44878b8616c20d9c1b32462073a0bdc17b204910961f789d6881b2c6c5b7884b165d0fce4f08169005d0f7634e957f0d810f6e8688ff51f5a40bc9c08fbb21a90cce48a849116f1075611d96fa80070c2c001415dab664bca066c9292159030e0fb81ff21fd025e2e28c0a80070754001867b012e153c06692a7031a062c0c7815d2dd6040494b81c7122e078419982e70aa21b3c27695fb2ed204e4a4180df014e02b49d181430c360cf433586750cee1444b248e9908ba1c7c48e80a1081a04945d6871d0ea6263406188e683ab000c33d80970a9e0334953818d0316063c0ae8101252e5bac48b81e11e56154436784ed0a861a4415b9473014204e4806814f0bb6047401583f309ce2614124824712290576001855102ba206432c8eb70a56)))) (q (q (ReplayFast.packedGroup 6 0x113ca9e96491faa22b4116806b29160aacb8640918112026401d801700e202540cf833f00020244297814706d2186c2aa845d089e052c16890b904ea0e5431e825d2a7a09ac79b414b8a5e436cb598f012a1a50dc49d8f38828f151c048c089007601c404a819f067e150c1b78325071625ec855953d170e2e2430e869d25122dfc3c8408980e2025401d819f00021a4c97982cb01220e3c1c887070e120dbc33c92090c36150c044409180021a4c04a92f3059620dc16890b904ea436c16c803b002e268c0cf8375067e022c780950d0f0a418c8178fad04fe0e9c29687ab2b261612045c0010d26025497982cb106e0b4401d8071033e150c26c836f0f6e0e2c4bd85a2811313041dd8027005a051a038c0950076067c00080890aa20e3c383836f012201c42a24089812a0004349808909da152404582d10596434c8f6814b01565afc05692d51242009403695b503ca0284273898a82970b6416890b904de436c37585450d6a139c22685c30d764372045d2f30dd602acb5f80ad25aa5cd4012806d29160c9a044c0950076067c19f80010a920da40a580ab011602242e485ff1f6a15520a5c0010a92024416c82cb05a20da401d801705ce025434990b90dd620dc13a90db048a139c2aa8463029630e48318fad1ede43644669093293207dc39e952c848b0c4c7b7414b833e11cc23d85ff072a04c612e826b0a21024604a92f30dd602acb5f80ad25aa5cd40138c1b00de09ec1ed848307e101c634982cb09b219e201dc001048a00ec06b8131012a1a4c12f861b0a864bcc165883721b6052c2a686b32caa01ac2e280908077097c00082450812117474c81310a86186c1b48693081a1acc21e845505960b64b2a91ed089a01cc038806b2dea4e1480c80a70e1218ec01281e100751156b598b10887b153431484f727022d0a206c52f0296436a204c24504be150c00080950d264bcc16882cb05b24fdc41b90b921b6052c27691ed21aa418c7b7902f2126100480380f329da1d640324335a9ea542ca7f425f82620254000825f0a9a1acc13792d504e24362137d2f3059650942a2425f848a04c412f85570c721bacb9a425f800209141b48131012a0cfc34992f305a20b2c9fb88372172436c0a584d90cf21c1c864839f04be40bc175832a84bf2cac5ab8b3b092e2bba122c131012a0dbc00082a9288a0a5485581b995c62bca098c0010d2609bc1b485590262186c2ad8433066a0b4416591ed0372097c40c41b98866150c1cb81b90b5e2bfc20686211056182443687f9048a448c755829515c644d2122c48b048a191a19ac26f000204c42ad809525e6035c2ac8e991292117430d83690d260644164844d090d04c62a2826f00020da42ac86eb02620b2c16c84e7089a0cd2098c26f0dd6025497980d71d3202acb5f80ad2e6a0094011806b00da522c0988327a41e001a137c09500021a4c1b782a90ab247b42a4819109da0c9c2a340e988aa53f407485ff04de1442193c43f0986156c27384631ee106468f684ed25e6035c066ce9908ba262c86c40c38a1a14143db409580021a4c06682d105960b6406190d323da02540cb81950322154419383691dae10242a1892929a910262a284e721923dbc8178fad2172424c86d90cf21aa344c80381f723f50dae215915a864f02540618001019a0b4416581970a9e065434991ed09da15242a384e7098610fc2338664859f40c40fb8980812b030c066800105a2025435993bf02da498c14a891c812b00047bd832706de033407c809500020b2c34980c323da139ca34854928ce156c48c953f0911030e06680f900020b2c34980c306d6151c1b4843d059d0dae06680c329aa01ac996807100e603e400082d90d26151c1b486eb0bf615142aa824f2bf247d423d85cb01fa05f2193c0cd29aa00041688f351251030e06680f900020b2c349832701860da426c82cf8dd619e438295f881870b3c1938197257a065400080cd023650bc16c82cb05a21a4c1b7832d134e20dc27385490cf20434382953d06d60e1c85c8c3904ea0b9c2e1840901861cb43a08ecf052a3dbc7d6824311a9119e74f8ece864f000406680f905961a4c193836909b21bac2aa8679216257e2193c2cf032a065c00080cd023650bc16c82cb05a21a4c1b78555106e139c2a48919064e3bf47674327a17209d42aa846305ce3b3c14a8f6f1f5a424c46682430d490b3e0008f7b059d09c6138864e859f156406680f9012a000416c833f0d260dbc79a92bd134e15247c894670aae043448c87050912170c1f085b10ff903360008693019a0c9c16780d7010e3bf4b41932d08ba53ac036806b285e119c2a3836902da54a40cb88ef1d1208b2233d32d04f601bc82180d71dfa306cb41854309d63cd433492bd264e0f6a193c5510d6605b43db8369096e151a167c0cd00020b3c2a3852f06d205b41278197032a154c00b92bd07f2436c7d690d50ede5434212846508ce222a167c0cd00020b3c1b4854302da093c0cb81950aa6005c95e83f9093a43244648063118e0de428d90db270218a4a8c827b18ce0a7474442cf898603340008693056a0dbc79a8549059e06540c890c9205e3fd47b78fad027603bc08a87470e7a1d4c46a837d024d0b3e2ab947727ae18e4334858308b613ac0ead5192a022542066c15b00021a4c2748197032a) (ReplayFast.packedGroup 6 0x60340298efd0261014e33a856f0aea0004a4d82e48077004c2f785f700760694aeb8ead29f5004e09a80fd1dca179c2f795e5026a03f40a780910cc207343768053077e17dc2b785752bc60404795960d034a4a9c8e880131d5a39fc0ae831101f6051c0d740fd826a0244af281cd01fa050a0e6c0070dce57fa048c717012106be2b7857105e616dc2dd8c1c81f715c42ba81e9062e3c52048d5e5026a3cc47938f452ba603ec048414380a60efc2b78142826b06bc2b785710b86073c33a856f0aea04d40e641cf8cea0b9400095e91e0a3c8c7758eb10466281a0d7d5e5000e5f8caff4135826a0b820ccc20f292505765a48053077e15bc2b88e8102ba3c8c5408de483233c34500834713d905961768ef482bb014c77185791e45052e7668ec707363b220a3c233046e39f2048c053077e15bc04841439d823c24c0f82f281ef014c2b780f68273155c1c7855482633b242fb8675067604c209ac053077e179c2ba820b23a104c617289c68213000c0d240fdaba6582207bcec11d9239ec11c8ed8819b0accb60930881873b2473d81791d75028631e8910812b018402d84a68117007402e811e80e305b4a649206800f01c4c1b80710116053cb05800700e200040458053077e17d42f392a7034a1944772818d08c223dc08c854481233bb474382f28117001c2b780710cea15d4000808b01f60242045c6670ce619d43368693254e022a048c2e302020722045c1a50ca2063447c4071800e00ee79886e71db500a603080f6800f01c400380010d264a9c0d286511e5604040c5818d031e022427685510a9e364438a8f6b278e00ec16582d9029e47b4b1c808b2a9a54dc35a802b0052172c0f280fd04e6028480686410fd60924199408b85b20b2c38a95b50b9602441b4808a81230dbc2a181cf16f641ec8c5809b2e2e018a01dc00702024f1c0d280890a9e3cac7b585510e2a3644276818f031a062c32892a70002024401d97692906050c04a80df0e5e4e8c0618e2b01421b841b481250c8a11e45d6837b042d025638a8138812304046c881a5031e4a9ca3981388077150c1b78e2b00764a5c084822b0a120f2a044c007034a063c0c6818b02023cac32892a70002544400b8d91278e0244772814f2c7202542a997e31d124af40f383f7019a0da4044816501420c6c03140958aaa000400381a5031e04046c893c70e2a5444953801729063cac3288091029e58e40d58ee505b20b2c0c68693019a0da404a85432a9a3c04a8686b70926098c04d40958e2a520c06686eb0a8a136427386790b261adc2498fe1012a098c09840cd9c56151c2a484e70b5502460038101278e36440d280172a22063c0c6818b1e564a9c00080cd0aa63dac04880df28e61cbc9d180c31c56186c45686ff0113150ca418089014102460038f2b034a04049e38d912a22063c95397e3257a172c04840cd800e04049e38d91034a005ca88818f031a062c79592a700021c54a4180cd01be51cc39793a3018638ac22580a106d2150c0928f0104c62eb2066c007034a063c0808d910e2a4a9c066413197124ca2066c101278e04e2048c0912905030e3dc8e7903c1026e7c690f9046a44d204ad18f0d764562048c71f0cbd001e00380718d9e4b2201dc69306de38ac15488fa800f001c000803b06d21c5a01dce83000f000434980950076001c024819d0332035c038855125e6432416882cb05b220dc86d91ed01160da404897112ced024606b90c921724bcc27383871d9e344c8318f6f205e424c86a90cf0af603cc03e82eb075e06bc84d408b86de151c71592970232139c4994071800e035c01d8199033a0254000801700e214bc97990c921b60b4416c950d1fe642e48318f6f205e424c018809b008603cc0fb80a30eb2149c94740718076001c06b8199033a025400092f321920b4416c84e709be436c85c83871fe601c42a1891520c623347b7902f21b2424c069804301e60bac09381f7269501c600080d725e60b440cc819d1c5613d47674007807602540008693000e066c03884ed01861434282850b0cf20b2c161808b25e603342a2408b86de150c97996bf1d9d01c601d800703360254000801700e25e84b0992f321923a6486c90db0a8e0da42e38f010aa602262128491286d01c6003809500e2150cae492f3015602b4011806b026901c601d819b00960254000869306de38ac03889032b924bcc0ae84db06e101c601d819b012a1634ae492f2800f00ec04a80010d26067c03882e7011213b42a8808b02620da430d8e9908ba113c00382d105960b6441b91ed072a09748318fab2172306c04882750f2a0b3c4b8871d01e603a63a98064800f01c404580010262113c22e8e990c360da401d80890aa20b9c04a819f0d260ad4003839504ba064460d82c9058607d4459400780e2022c00081311d32186c1b480e9007602242a88095033e1a4c86993b927ca0aac16188ad241e0e5413380068263151c074c08b007602242a7855100e202540cf80010a860dbc192838b0b3218fca9e40919fae466c8d28b2d2341022e01d80890a9e15441738071012a067c000869325e60b4416582d9106e42e48f682750116151c1b4861b072a090c0488f6f1f5a434484993810d490246224813101d1022603880950076067c0008693011202441c783910e0e1c241b7861b0a86)) (q (ReplayFast.packedGroup 6 0x2f6c4cb8553051e0a245bb8997063e056c1908bb505ba0ddc5d04321ae52000c506431f851e0a245bb822d17b6265c2a880c7072218ec13f831f176a48949138bd1015e2f2c2578623085a150440087d908da12445e9431f851e08b45ed899717420ddc2a982dd851e2f4c1168bdb05122ddc4cb855100d2031c1c88bcb093a124428d9188845b0a3c506828f045a2ed41bd83451742141c0af8bd0845b0a3c1168a0d17b20d7c5d0837f051908b61478a0d05ba0da41478ba1045a21ac3f286ef114e4f7c17942dd80062ba2041c55f101e202c3fc92510e325bf202ac6a10a661b2c34084ab24a21f8c041853b00aa0a8c2ee883c810712ac92887e30a7a14ecb70808301e65c74b0342b786865c92104cfe52c860824563428d8cfa1a748e9424785f60d6434482690746173ca0487ac829b0d4c8d6821b2f9e0c7c92e97bc818f2ce40638dd1029a1a7454280030a920da4b5c8c5d0702348443887250ec62f3a063cb39150a031c5e7835b000e003486141cbafee43220bdc4ad1211031e38b8a851b9e000c0bd8d61071e5abc1b480c718ba1f3414a912106fa345a0bdcdcf1a2e5ba45e740c786b62f3a05cd489252101ee02b8a252f0a288a02bca31144a1b3435c8a23054e569451686af00ae146c2048a3500d23d0c51784af06123e5c41e8a271466211c3ee4057ab4a28d40348a31145a146c51289cf14461ae402b8a2f095e5d4a02bc7031e51015625785330a2a015c2674041848e1fac3b0848d17ca0a0c633400d82f6000c0c7818727de1a5c080818b031a36445c08545001a010405c80c700aa1374231807b222e072c7dc9067206a04f480a407b80f61f0481d901f1f3607ec0ba824d20c23f7c26f84d680f701ec1cf906c80f700c40ba839f200a3f0c26f84e72cbe453441391490e821d1422191e70f7a5344146849880ab452c1cf91268083063c0c68003030e4fbc0bd81011b22003445e892f12565f12006c5451702000c0c7818702023644a39817b0d2e3cac0c5818d00824fbc0808d9128e61c540064041898601047c2903f20e63f247e7912122da451c01880c701e604f426f84e703f645bc413879f22d24b7439688a10bf21d4c03d916b075a0154032400d917a0034495892f1f1a05e483d417b8006063c0c381010aa2154c00b85490a8a0adc9e381011b2205ea15bc1011b2251cc15b93c72a2204046c894730d2e3cac16e84e72e9e17345f18ffd118e146c2e0914c856f2e0414982b7059a0c8215bc6d10d26091437d87b2852719dc26c82e081730404a398f851eae3d2c7ae8f7f01e60e7c03f80a31eea1d6490580e505261d0c0a782432c3602e40678463056e201a0bdd47302f612c40bc839b07423dda258c39b098105eea39817b0962053c0d584e9073a4192274c179073a3dca26bc145027a411a260c3a120d112c67c0817920dd125e124913489271a9c92084af2421121e2b384af0d960cfc2438a7b06d2293c9ec8a66890f12bc6a98a6685cb179430b86e50d320b9200acef30029002e06784650015120653f837714d511ee0fc90f488f30f8c4e044738d265932142c6250509119e07c8067295a0b821ecc3d91afd11865bf971a88b32aa452d861f154d07360e68a6c88ab181c30a8a1a889f194c6068760889b0c44468444b851226fa006c33f27a60032224c15b275d10f65068a3f2c7a295a21dc8031d4510764de8176881b29643388a6e881328ac512856d14450fce559861f14b90f6e33e92688367057c5984013802606ca091c0130245022600980888777004c22c43b580262c2a1d3c0131fd90e1e0098f6086e3004cb9a43498026552a199c0131dbd0c9e009881c864b004c4dc431b802657e218bc013123d04de00981368627004c240430f8026236a171c01311d90b5e009841c85a3004c26b42cf80265f02165c013103d0b2600985648587004c16b42ab80261eda13dc0132c9108ee009823a84eb004cb2a426f80265092135c0132a99099e009920884bf004c8f6425d802617fa122c0130cf108ce0ad9728845b2f5c9378ba0842f10ec52f41f5895a4e820f4c2a9275e591c46041d786a6075a0e7c3812ad507364258a56835f004c36886fd1d2d066621684b082cb0f3c0e4415d80261b447a7414bab8a0fca0a3c35f2da5050e1da8e5c826b03e4a334131a4c628da07ecaab2e8e29aa055c0ad2d7e01b405540fb86f6295207bd26f161d02ee9d88a5a8157519405580ad04e6009405d40db8c4218b454c40cd86820d22061c37d236d003600689c6812318dc187405987fe0162029c6cb137500a63038656802700a432880128053004c02e805b003601847988029258a14dc29c8543014e266c029854f2ef60242014c01300b6006c053802900a7004c02e805b00be01842fb8675000e033406140299d5e00a4027804b0ade15c4447889b00a62272048c049009e26a4014856f0ae2226c44e888d0b6e3a12029c5b701b500ee05e80b51699004e009805301ca0b6c3da95d7007657942b7857101220004a5780f71496293451d85b71e2a059475c40f78f6a5844754405380a600ec00980fd01f66034af2867505be255407b40fb81f600ecaf280fd2bfe2d740a540fd80a600ec00986750cc2574c0cc40fb8002024601d80130cea15bc2ba86612936066416f4053802600ecaf2980d01ee) (q (ReplayFast.packedGroup 6 0x222a0f2c80110da110429d4019986e193400c41dd89ce11746d241db885228ea0d4c5430352076c4f68faf024e27fc4f789f70a9a27c431189e5051e086c01441db824e076c0d28543035207742a682dd093a09c40f2833f068a1a345908b23165e0b1c30386231d160ae20f2c007217907761cb8eab20ba267c0e5834516522c843958b2e83b7150c0d481f30dce1c54000854d093a069413889ed13d20d0485e41c7855e0314479889b10f621fc34388a4835306a425b86b3055615342a181a5038e5b4424e829500020c2c74689fe838f12dc0d486b305560b74373832328a20a5437386de83531b3c2ad81a905620abc0e386e706461bac0ed830f0ae610e20edc2a900020ca41898323055e379c914838300f60a5424b41c783520abc15882a90cd6156c0f281c70c6a0fbc93294211bce221c0ee96cf087209b40ed85cd0842448a0f2c30b034a5aac38a90b8838f06a41548001055e0ac4335855b2f561a740e3807b03b61bd40f2886b149a28ec52587e52b2907960ed97ab0d3a1bd443587e513fe2b445e141db896e1a4430b96912552136c4858438838f150c1218399067217b4be241a9a75e1b9c1b481f2817b03ac0938551159e1a740d480bd0186150c5438acf14c237041bf8a17038e5aa42cc838b15962b24177807a838f2984181837f1b822924185924f214a45620e1c31f024d06b61858e9a8353049c7af80b4825b0da4a3f412796c227e44698b17024e3ecc00080070d2604b415484d116020a2430f8b5f2396240c9038703027b0a5401a412d93f2001c0938b17165605b441f8377068a41e43819072824f2c5c5b08b6513f21ab4577412586f60ada075c0b513f102fe5c38034816728a4089405180a23f1c051c05d00be0c42028c04d00963e7402e805b06b2028c02880b31f322f543aa8749022202dc7a681751f5a54847d040b780ba016c05b40b380b602cc02e80b780c2017cc1140b3809e3f4c7a6808b0166194401880a3009a012c1ac8fb703e23e7409e82e7200e4a3c3ac812c81670ff42008fd109c63f5a028c01f00be0ad402881c71f61014615a80508147012c7ce804f1fa613bc7eb84ed2f6502460c781a880a3017400e850e806f0a6c01ad0ab000a0692007c59f0906544a002d0ab306e40e40c3818d031e41ac7e0913501e60014883827304a20bc400787410eae1dcc0519607016e447c80190e905a6000c03d400fb06e40e40c6818720d6063c89a800f000a441c01a914302ae3f0412884ed2c360494b2c913e806b0bc47e0825109da04fc277812722761d6c3ac87770e86586c028812503b644fc2ca91fe800b003c27698372072061c83580f3031e44d40c68fc10086141402680b31d1200dc01681ad252e02440db81b104f202fc87483f9006a44ec277914302ae27140028077227e14c42f884dc806f003c276803701d654248a140eb801e60dc81c84ef227613b428280b50a32145409f818f031a02cc1218fc1030e41ac02181e529c614a48a28227122e59e489f8f7d024a00c446a87410e9641048f394d3223e07e4801815509ae54c201bc0b30486003cc1b9039030e41ac0c68fc1031e010c28283fb01d6450c277913b0826105c208913f228a44dc09280372c361d0482091e7223e07e43b390e91a1a09e2075c18d0a0a061c8358fc1083e106c20a913f226e44ec1d7968b042502ce28281e1030e063c94b80b2800b01fc20f841b227e44dc00283af269d02ce0c791350a0a079c95e892e801f061c835818d1f8201fcc1b903901e6063c89a800f228601943ac874301d644fc09280052c8a586c059913b220e090c231890d030e41acc1b903901e6003c8a180650eb21d0c0c68fc101d644fc092818f226a01fcb2291072c36090c8a294530f7243a2075c18720d6003c0759142801f60dc81c8187031e44d40c68fc10a0a055c1e4800f01ce070a007c187031a0f240ab906b031e60dc81c8505227e13a4027800f09ee537c6468f7d099e44dc22180c70b56150cb998e2b117a44b2267c4f7099e250c3a08775200513a60c6913f024a60dc81c81871f8244ec32084f507fe3eec27443c9883e106c20a8640838731ac03b910704e609440a840ebb06e40e407980650eaa1d24073815b0a263cac77280eb20060f240e197948a0b040485544f5831a1e82274c5232005064e23e875c81d75474075418383fe064a07fc0ff03064ef226bc2d321d1133eb0f938d1f8204942319498857703bca7682bb2f2513060af95de89630dec9d9449986b60d541f28a50881318ec385412781e60bc409343bb8c7a18dc90643a3859605aa1accfb705da3e72190c45f07765afa16ec4b70d220b8a061c99306b236040618e2905ba2d34551838f00060c8400b438986aa58ec981879c85bb2fac713835d074631bc141882d10c61c94b6e8d2c81872d3416e83591b020aa43498b4d074631bc3178993016a10247138d2d06d21aa41c492351c3221a492880c3120e1ad40ad88b705561ee425492650a8210b46f740c3874631bc69683890c5e1aa491a886d0f0e388c0618bea88132fac1d18c6f0d1634b21d1c3a31546000c5a643a38a8e0d646c096af0d260da40e0854486b30d64bd78e2886b30c7c5a643218d66241218fc55101690b760018aa284ab153c2a883152f0a368475b8d2304aa3702116c28f045a) (ReplayFast.packedGroup 6 0x5425e408b802a241203bc0152c71018600a94e480bf005442d405d802a240a02dc01511fd014600a88fc809f005421a404d802a0a62017c015005d012e00a807680931b44359826f0a8d00de25f83a2804300842a68b12804319f430286d710c21c8c9ce8126803f0d141ad8bb6803b040479585ca80370d141c240158ca2022c024855300ba065c00a8037003a006c00f802101220fbcbf240498092017402583948093022c02e8051006e016c027804d0092017c1c88555053a028202ec04b033e022a025c05f00b6012c14b8015082200d2025c08b00a201341e4846b0aa9005638a805d00b606ac381808b00ba016c02680490096017c03083a905660f2414b84112142005484a81512045022e16a8051002e017402d88dd1196068c045809700d21c0c00380a30a362cd2045c0510ab20b5402880172c7e236404580a91189022e16a8051006e022c02780490bd618e4097800727f9022e16a8051002e025cb1f809511b202a44628639011502a602888cb11ba00dc02782bc812f01442ac40958dfe022e0288037025e1522028c651006e0b5402e805b009e007400d80490096017c0308051011658fc5fb809502e20ea446e88d9119e22fc2dc815f12fa0fe204ac05d00b6017c030808b17ee58fc32883c90aa2013446e88d9116a22ec2dc81d32131022e38a805185aa001c3288095012e02a42a782d500ba016c02f80610162014404582b302ed014602482d500a200dc02789db12c2260c1a9917f08ca45ea058c651012a025c12a80a88117194404a80970152022c2a884128117017400e811f297a12dc0278651012a025c054854f05aa012c1c189d721860d4c04588210a2d02a616a88e1117e0d4c8614097812a025c349805d00b6013c026801d0096017c03086d3055202a408f83c5096e172c17180b111ba238446c88bb11c6181433e85970fda0bc493540b18552017400e811f006e02dc2a484e70b565b02054c095012e017402f844c812f025c16a40958ca20b5402d801b003e017c030887507fa4cd472285e5015217340e48887012a02c401f8de300062d9c46e40b18ca2006c02d8875266a02a405880370092013c1fe85eb00ba007408f811d09b25aa415482e32b6d02c616a805d003a2054a30811c812b006c16a805b10ea4cd4054865108be017402d805f00c20aca045c01d0036007c01089872fca183c4c4403780ba016c01b80b1003a006c04a81a302d6022a01bc03700ba016c0fc81ab033f017402d80490096017c03082b3033d07e616a80370162000c4b981f900b601842a984a483f3006c16a801d02d602c402e805b012a068c003829b0a86047a058c2d500b6018425281f9087211044ef896113b623741a989b308ae057c05885cf2511110602d8061094a07e421c846d13c618844b2844105aa153c4d5897f136d11b616a81f9090611b41b388f089070b541a9846d8882181422bc05b00c2129424582d50a9e25bc00b444180b6018425281f9087200dc24582d500ba0134024805f11c2238c45f86050c420d4c262803d2e1222d221cc2d50aa6153446e88e1117e233c46586050982484caac41f980b60184252848b05aa10e41e4855311ba238445a81f9116110e602d8037009a012402f8713053a09cc01a824911d2246a01bc0372612065c01bc65100360b549e48439006e2d741b7845e81170b5400d93c90a86022a21cc05d00b600740308439023e150c253443985360b5400d93c90dce4bca0a6c15f02990a6e16a881508ae580a01bc2d500b6006c02f80370872000c1c5829b014e104423f83690e2600d221cc03706ea017402d805f00c2238c46e862109163a8c43687f9254a22c201bc38f07921c0c46e80371169005e00b8126883f26d482d408b811635a2209c9e31296212c4b2441191d22404141891a87930e341e443838d660e0a1fec8750dd90fe62a6855111890fbe024804b0aa6067c1c883ee81230124027809127010fbe01b8912879315cc34f82c8872f12448d3412f809e01240978556870712dc485425584aa255a05cd5690d3a02e2087c6f3105e043a16ac3970122220c1f788af0d5221ec1e4839706ea017402f88a524de0a3c304963d10e22df443f87250b66049417a83110d260e0c454805d003a007c02f82d505be047c0e4861709ce162a1f7c3970e06017c02e83110792016c14e8c0a879321ec4418879079222241cb92eb0f461e1c1f7963f072222742ce807a87df21e454b83c9872e0e0c454805d00b6017c030838f07160da4457807b10f6493c43e4397872e007400d865102e25b2443c439780ba016c0d588792d92056c4498397115e1a741e484a311190f26026846b0a9e01ecb25888e872f58fc2a88553113a225c447888d0d56146c23c438390f20e0c45286d5072e01ec3878036872f0e5c4448893114a18141c188af009a11ac92b888c872f22941c188af0c42256443d4383914a19f4b1f889d0b72604c43d403780b6017c1218289006d04de0cd813686b3188cbab434780f627ecacc89fe86471a74acd8ea286371a8c51c4313852a2e2401a42ef8506286a15cc73318ed0ade144807a850b284cb748a7284f3000c53342718a2628e200cc377054e0d1c44c815f003109b617a826e84a31864b52421381f20c6a0fcc367050907ce3118427091e11b20f3c4910c46))))) (q (q (q (ReplayFast.packedGroup 6 0x364c59383910aa6001c95e8d6f093a391428b85c31b1e16dc1cb4221844215442a6812727c621843918789164508866c68b270722154c95e8d6f0a2e20846c9421f887e2d444a98d788173312c05c8c49189a12bc28d86a10ac2242457d880b18ae49449608553188902e605c821f18ad08762a8816d035102e605c8c530c425fb44368c4b043a315462687f92cb6313c3fd810b0442311a05ccc53189a02e42dc8223188e1a0429082630645088e111886d2ad1088e10e8c550b7231343fc822281733134629821d18aa13b462885b32ad221b405c87f9188e088eab982218a86310a10fc55115f508766268c530c0a19f462586d710be215c3fc91ab2ad2315c10e854d1889087633e846910421f6c7d441a3851e04f201dcff90075067e30384952dfa20c492882890c4a10ac01492d70a7e087411084b3096a004202ac7cb00a90496040821f043a004200dc1250036067c00081a283a7112c09e41a39556030c52181a300ae0a2452d845906fa0bfc3d78f692db9068e521861b14223da4304828f0d0e2a9434781a314e20b242198a8d06b220cca558a5a8347068c508419f824a006c0cf8aab1422088cb5781d28447015c12b8a11051e0a5401a80c30d9e1b9c11182a903f20b3c12a869908b1095e358845884ab015c3498a5b08b20c0c1be83d7102e16cc426864b1ff2089e2a88082844728440e9ca7103475ba452d419f833e068c15483690e2a00f4b5781d283f317cc380920683a7112c06181d32ee20d6c57585530aa22f744b68be683a706941c792a7066d068e0d18d891772182414780c303a61ec43fc83592f75074e5dc835b051e0eac1818d028347067cb3e80c3007a1c540af81a303a6154c2a8890f084a4ada0e9c1a502da2dca0d1c49110525e320cfc6930297186c00386ec824b006c30d86ef0c421c540a586932b621bb4ab388710e4a001c508812514e1052e0a586ef0e2a0a3c01a85c52536482c3cd90b8829728440018aea8037371c00d814b18b60a2414a81518e2a00d20a5c14b1b92371c00d8dcb1a2a05445e6963d19720da4b5c8b3682a334540a88869238e357c01e8899150505466e3801b02a2372a0a5cd151b8e006c6e5926f10d21c8430293c51505006e6e38b371a2a052c1c8838f18b6357c00d8a82829734541818b3703a6067c0618dc50346371c38b806922aa0df41bb8c5b1abe5abc0a541d3966e522ca4884a70186067c6e28dc700d208b42a996011b76124489e41a3966e371c0cf8069018637142a98dbb093a1e5a0cfc551166d05469378d14821f1884087414b80062a0a085c42b092a190a01ec03d0346387a01ec3d9154200f470f869d021631b469088710e4a0e043b18be8807b052c01e810b17d20a54230835b213d052e0cf81a4807b2a840a5803d1c3e042c63683691c3a3e8c5f4403d807a0da40a8403d8186386c01e84911bda154c5a5403d9c3a042c63682890c4a0cfc01e41ab88c204f2085cb4b0356387c08587e91c3906ae5508b4b00065ae470d8be9067e10a469541a3833e2d2a085d6af0215067e70d85531bda030c0f38be882a32a840a5c0031695042e0018aa081eb27fc0828a0101ea215c8d580830216280a082c10513d2020c50189e51e5e27fa085d26f13d504160418faf0106280c4f5810513de04b40ad881b13ed04164f281050106280c2eb82f50c420d2c4f5410581063ebc0418a0306d2150c4f989f7020a0dd4bd4935b00f504160418a030892276207ac82d13c9020e07a8083029503d608f81050e0603d2082c12713ca020c50086b313ea27ac33e851b02164d4207ac0830a8e05442a680f513fa020c50089e50c26049c4fb86dd10ba1fc44fa810526ce529207ac1510a9a27d44fb80831402279430986dd10ba12bc36380f50cfa5bc207ac1510a9a27d40418a0113ca184c4fb86dd10ae49fc41a8431085e12bc29e80f5054e27aa07ac0f502b621cc43b89ed002202c415282ab13d105464f8812713ca020c50089ff051e188c248803c823f020c50089e5105a215c4e9811f13da4bac4f5411f823e020c50089f70a9a27d4416885724fe577c0ad88350bb2178442f87870efe184c0a8814b087e118ca2889eb00f60df414182568297052c5004151823e020c500854d13ea27dc4f7861102970d744f2412f8cfa174a08fc9ff13d6047c2d9812f1066020c500867d2dc904be4f88623023e16cc92389e4823f020c2a489f1023e020c500933d13f6049c9d3885f0ff2596c4ff411f8a8e020e4ff8083024d047696d93632375020e4f2808312ee27b2041c083062a04744f4869305ea5abc8e5807b13d6187c4fe411d851e182404186d10d060d5434389fb0d1e185c4f5969f295627f43d7883323965b741ac82af056201ec4f8822500b5020e041863b023d020e4fb807b010627cc25b89f50612150c4f7408389525c440418ef70c36047208fc6d113ee047c4f9975f0ff6186c4f88433061e3c6208fc4b713ea0c244f7861b27ae09741118227009904760938243095204744fa89f70ff627c42a68a03068e506434e8838823b047c35084a90cc6213408e831913f5047e3fc811f02c627ea08fc6a109525bcc406939c823b1f9c4268934802b00540a540b7802a1d42058c015200102a600a8ea6814700547a440a1802a305a04bc0150795025600a83168123) (ReplayFast.packedGroup 6 0x88e3598551035212dc1c3421984aa02aa10bc551015508564538a3a8413109c31186070fa61f643fc85e3088e4c4c1178358813f1b2c2b384270c46181cb968833106220bc3e19251061a1f5496093130c9a027c118857c83e7056c00241db852a36441018eac83a3285400a8ac4834707440d18a9c83a32a4c07a855115220c2454741ad887e1b120d1c015141d05ce2a78a5882df1c540d1410f817a2b3200ac609051e1a7400a810f16fa0dfc1c0816f00f500562dd817303a20cfc1a181ad1c8a005453c41d1885216ec531842902e616cc34e8609051e188491781bb002a03ec91a886d0efe08fc10d8a54802b05cc2dc85bb0b661a7414786ef002a10a45318a65043e48bc9a380532c8610ec42983752f5601ec10496ed0b5900560b985b90b7616cc19f8355035a068c00a80f4835b1bbc38a401587161404b5c935b002a292c5268617271d05ce14786ef0e1e068c01a81ad02e60dfc181960122b2071e1c580f4835b22f421480fb051a29a20b9c28f0dde1c3c01a81ad02e612641b9929b00a645420d6c37514d20d7414641738dde1c3c0d186090c4259cc19f84d514d105beaab8a6914aa1824147869d16fa0dd4bed8609051e1a740b988330fca2f0c51d4125a67a2b52061c51b0cfa13b4061833f289e21743f2940714d5030e061835d143d030e36a8711230629ac0ac865481572ad41428a5c80af2ad45578057157202ac3fc8a130c121e9202bcab5155e12443188a13254a1fe402b83f281070a2409e405794ba020c02b80c3142504862a980f4818721344538ab110be18cc358882d050a2adcb578a452f065cda041ca5d0f621ac412182892dba0cfc509828506aa291415583b901060e3c057c96b002902ae436926f14b90156423805510890206398884512cd004604082190021026e25d82b10489014e18183051475001600d8053000a026c00193ef2f92518204dc0052e56026c1c78adf146e0a2414a80c3143e29ac52982fb06aa13f204dc0052e5628dc2a193ef06720a5410a80bd01362e2456f8ac5151602bc46b8028813702f4ace8295146e154c2a8849d0616026c36282b700d244f47bc9127024208f47fb409b949e286cb168a66800b0da4001800515822b7c1c780b1252e0da40018a671436293c34186a30136185c2a88ad3090e2ad204dc3690006293c3488a6705f6154c54c842d14360cfc36780bd01362b5caae8ad31d7a0314a5583bf15121f4422a848d0889026e0018a670d46293c17d8553153218cc8e5855106522ad412e851b038e1c9c544400586d2000c19f8691000a0e3c1c58a53143e29ac51b82a105f60e2456a8617295633aa002d2970156001404d828f0a0208941b48003067e29ac52986910d9e1a1c3418ad52d3e185c75e83d515b652ac545805b1066301c54e400586d2000c15b829500090486312812114be28ec52c86cb060a10b4324864682430df41819118815f000c2a980ae800b1b9c00240af86165aac74d8a6a81570da40018a07143e282417d809b146e0a5415b81ac81371b9ca284053803604840018053067e026c092838b02de281c50480ab06fe1aa4937827f10da21ac91387d90f32283c97481d104e602bc0f98543087905be090800301360a3c3738543000a10f42e280bd255e482c24a90d8824b026c0908003146e0cfc15b80ab249e076a055c621140e09a4504409b8242000c50d8a4f14ce0dfc17d816f146a0e2c94b86e70a864564055894d2536026a029c12100065cac10b876b0036150c37780530c2e5f12029ca350c5e150c3648a4f113e2b0454488a314ce2b4c004881b00a610ac2b3860d10da12cc25a81250bc505be354816e842f5cac090800300f60e0409080030036150c05e821710da1fe4b15843c842f002410b41218dde030e38a9460803700f400d812106d2088cb5c80c318e20e045f7800910e21c943b18aa88187095c93f8809044604841b48693003638cc1c780c327de481cb6594370ac1095e111812106d2006c01e8e33071e154c9f787a71be1088e00d8b4e8243006c0908aa88443089c54f41d38186074c1c693cf081218a4185879b0d663fe48b2401b8a8a10fc00d421f86d24f7a0d0c433061d049e1b482a912c504860018b4e813b000c560403fae9e139c01f406380c602742a88b2e813b018c04e8553165d02760318d7700c6364c090880b24a20272090c1c30a36470204ed2db1b39018e09080630e2e070c37d843f2ebe068424a86070da2049c10e8563101e1f4c3fc821f06122ef404e88f4843f12543038bbb124e362a0d0c43f2ebe070c01e83091afa1544592412794ea0c2451e8a7304da29c2090c0630e2e10fc15a8121024e29cc10e975f14e1049e15a812103860c2453a4089816a049a031c43f044202241c88553257a145c18f851b09da018c24e88951b4e018c6bb87d71b390226044821e820b0c0c28d90b902b2436a044c105044213b436880891c8a05b411084ed087e068412b82230a2e4af4ba896ef0aae11d413081a5178e2cba0d0c4ed0da25bd47f080ad0112068409396850a36176a12bc1a521b9088e2db85b91b59087e110821f1b3e088c6b88d990cfa146c951421f8446088499c821f1b51088e2a98b3104464ce411042238aa62ca2110c22104461544598843f04ab08742a2422394e636341108d95087e)) (q (ReplayFast.packedGroup 6 0x3160c6966080eb0c040ac9150806301b4018802d22fe011c8258017202603bc09d804300e20ffc202917b22ee13dc26d852e80db01b48614071806653dc94780010e9a0bf2036c02d22fe03240679755031a3f32018c4c3005a011c8258017202601b40398075082a108c8bd803129ae20ea018d18522fe011c8258017202604ec01987550eb21d24038818322a200c4965811080e3034c067811b1f1501b626187692185002e023904b002e404c077813b09da13dc094917b0eb20ffc005403181da1a4c000402d99ea430a00bd0c3002e3b948bf4017818a430c023904b00e241e407f80c901ca036406f80351f9a3e2c0188133230604fc205814908c611948bd938d22ee005c3aa87590e6a1d0c27295270502586a00bc0c500e241e407f80c92186039401a80d91f9a037c7c580310266460c205814908c601bc232917b07e200b4023904b00da03cc03280172c36507412181e1221d005e86180ff01be3e2c062807120f20324072803501b23f3401881332306102c0a4846308ca45ec9c69177088601bc1f883ad1dd21d0439f87bf0e6a078cb348515002d0526023904b01e652643a0875723ce54ac0fe81ef22f605168c29203221d04ce07f806f2589048e23d918481ff583c8614071a186061c86180f9277655dc03840c5a1860694861818720f204cc8bd85090a06011c82580f301fe45dc0629183080e13b4861814f1e4a048c34983b500ca097c87a8759058e454417494ec8267011c83c80c507c2219409984c301d904ce07f9177075e011c82580f3018a460c20384ed218601943fa81a30eaa1d643b887c903c60f1c0f6843f0b6e118c246918522fe039cb5e40c589be031207fd0c301fe138c20d814f0a7103fe07f8f8b230613b48618133028a3bbc83c4145a186011c825814f01e601f403287590e8605149984133a30645fc20584e702650516861814f031a063c7e6917301962354b22824d221e44b4072820318d62fb420c917b2a5e45fa099c0472096430ca6d907901e600c48c1813f09da053c021917f01a601943ac928f03d60c4408540ff83ba430a076c9990a8d031679284f905a1017e7019078808f430c0c587f72186062c023805f1f16034c132917e808f011c7c5805f836e430a023c1ad22a2460c0a280ff03a641e486181490316011c8bd850b02ee0c1c099802b01da404c1d8917f00be01142219177018a042ca7b405f806245448c1814509862afc062961f021659b47e68729087e4112023d1832e2206b48a89183028a1004018804700be4a3c3a680ff20f2430c0c594d327ee404a02fc0ff20f201f40e981ad22a2430c0a4818b03f607fc9fb810b225a46140d4805f22fd03fe07f90c283a7430c0c593f7202641e470181b781be0b6a0d6d0c30316523403691ea835345dc55f8736821745440fb810b21e905f615a800082ef102c03083b122fd04de722854a81a3010c8c2917709de04fc068912d0a264ddc3da90c281a3100c01880d103fa1ca438e87710f8a1be42db83e88237035c7e64117809e5cc2085d15103e207fc88785872309031602382e72c3e45ea03bc5812ab50186200840722f60ecc8bb40458e72534a012d33d02361a541ea80250cde13ec2754025804a01cc0d440258c321a541ea95c3267a01dc0be8045018a009426380a6808b0f5430c933d0d2a570c03b817d01ae046c2a1810d0866130c15a81c500c2253416281a900de0fec211841727464cb410891230912042c19d8639008a1c34a8a8035183605dc861807b1e0609241258287026e2f0408b40778842126c0254061821a071408d85430c321a541ea95c3267a10cc0be80d7035a01dc9ed927b00c2105c9d182110aa62644891810b0e1a0a4c0c78035000e092403d41ad87aa18640be80d7021a071415a811b0a861a54ae1933d0866130c0d4806f07f6108c20b93a3042222e44c891230912042c60d82930c720114003870d00f600d43708117049506a61ea869504a1046e30c869507aa570c99e91c50a86186434a83d52b864cf4086817d0236248c16c82cd098e035c21993a3265a239419d84890c721c3400e88bd2185046e035811b0ef2029a0b2c02d02c9068ea95952309de0fa20bcc4ed002d043e1d9847708a6538c2d281b708e2097205ec1791ecd00e653080bd0e2e285c181810f0cfa2b2c00a969f2aea2b3c01c8ac8824b5b14502410ba4c2568c02d40bb8b6616ec092409f871e03d2046c0151439015e9d88a6a805300a421f85488053068c0d6843f0daa00a4046849d021e042c33f85bb0782596c41987e50176068c36a81ad00520234087843f093a042cb2d88310f9e0e4c2dd84270c0e111c0d48aad00ae027a085c6d5021e10fcbaf81d3061215140858ab1035312dc16e86b30aa208740d281a905560cbc1858ef082171b5408784270c46042c400853f02b610fc07a80050431074e36a810f084e188c55e8643101e215421b408d80524f7c0d186d5021e02340d186d5021e596c41791ab2fda20cc3f288a714d5023635e8ad480531ba4373833f034606b421f849d03a61554046856b2e2200a20e8c015142100a60d6843f093a3cec79f86d5021e068c213862303a2156c104880103ca14fc50f815b051e0014014821b14fd074e36a810f0dce0cfc21f86290ad6146cb88821906d2074c11181e71425) (q (ReplayFast.packedGroup 6 0x3fc0018b1881ff1bbc1b4854303d20d6cb5c979f187503ee261800481e70e7485f40ef9dca5f2a075c1c908e503a607c806704160b82073c165077902862fe822b04520282072c20504020b7a06ec20f128100c6018877c81b30dec50540d386de002a068c0291515033e240837f01f5032e03d81cf06fa29aa064c14701e9031600080f4804f005c147802681872b44af340c1a04e3d54814902d0472408205fd26300ed02ee56080151429015e02b8a150a862b0c01c867d273e217c3fc8613011a2b145608a15051e0d640908a9080af02fc04680c1143e19f49cf885d0fca2b7c33e80bb00ad02fe05f831501860bd4060854300921c5c03b93cf071a511419f92bd02b6513c42b927f0a7a577c3268a1314ba2ad4b4f8ab2818703042a1837307ca1c5c00540c18a86023457080bf0072030c0608ab70a362b7403481a50e2e436a060c543143a023457084b70d660aac047849906e6069406040c3818a154455b40bf811a00e42a180bf15c2030c05580f5018b154c54d896d15b9030e2a180bf011a089c57040bf811a030c26680c3007202fc1a8822701561474a2740bf817e00e450780c5044e284a062c67d025e56ac2d9933d1085030e05f808d141629fc53786130cfa56ac11380aa817f023401c80f50aa6030c2a78ab8816f1884560408d811a02dc3078a66816f023405b860f143502de046861306fe3efa059d741127d02362a18add0a86023204dc15b000a03d204ac5150d4e275424987ef0bb25602047c04714a6293c00a8a06808f293c07a831f011e1c5c1138a450a361bbc0238069012a06949ce8703101a1b9c59a87e505f2192a04ac227148a154c520896d148d023e07a808f0aa62902047c22701d628ec047807b044e2914527849108c6188c04d8a4d012a10b4523409b80f6293c0148a3f044e01a495e838f147a0a24496803514a2094c75285430076469204ac3e309421642047c227148a293c24887a90d6229340cc8a46808f294c2d985bb149628ec0238a3d0ada290c99e8a3f00ff048401440478b66294c2dc8a4d0d6218cc0238a4b2e6e1c5a023ca530aee16ec023807f02621ac418580530b86459a023c04700f601fe0b188330fca0852023c60314a60e34112863b1476229c42688250ff2011c526859b25665b52023ca531476229c4239251109a1fe411287170386596c52080470a9a28fc52292db148d01f614a80be80f301dc1c8811e80ef0a54036803480eb2a24038ca0d002a2a2a036c07b056e0bba032c6a9144101863e682b88043154c010402d805a3c0a02fd6af000101661bf824680971b4c04d40478d9e2242022c35302a5010e36583d08067013c04a403180520732016c02d06a60d3c60f402d978a0d9c6da402793422d6200bcae702be2bb2007c1b316b5002e861800b1e4a3cb47e680cf019645fc7c583a71e561b02005c02d22a200c40059183001e145486180271f9a011c8258017202603bc3da80351092061c0c7806520f245cc3ac807f049a3c5a016c0170016003c55f803123061454016917f0816430c023904b202603bc01982f902160fd4abb9172801f430c023904b002e404c077813b008a002c8c180472096012c277917b09da00b48bf840b002e404c09d803300863c943a6928f00b2454415d81f103f607fc87a910f225a46140d885a5129e003c03b91a904b6097202cc0472096010c00b9013006604ec0059183005a45fc205874d251e012c277917b09da430c3da803503fa07bc0a2404b8016460c023904b002e404c077804b01d21d1a025c0472096005c809813b01de430c022c113022a0ad4084402da18600b448b917a805b00b40059183008e412c00b901301de04ec021840109de012c038805901ce01148bb805f093a10fc0be833480bf011c8258017202603bc09d9539016610fc2de96bd2309016600b9013008e412c20e8b828097122c0059183002e404c2618abf0996114409b8160805b009c7e6800b2306011c82580172026118c01684751fce45ea016c0310016460c00b9013008e412c28c851f005a2e0a022c4190095009e0059183004e0fec205819322fd009e02f917b00c245fc861818d254e036483c802708c6035c7c5806d008a00c40059183002e404c023904b009603bc09d8033008605d403e94f700ea0eb402c402781b2002c8c180472096005c80993f5296a009c03c8f8b1c0606a40368075009707ac0858155009501d6077813b0066010c8f3810280db036493c40618016460c023904b09de005c06e847d00c20634a5a81931f1610642108abf01a1018600580172026011c825841d17062afc228849e80bf430c02f848501b207640c6894727ea4c647c5946f20f2023c1d280472096005c80980ef0276010c792917f008a0eec12e845b2cda14d4261857f0b12048ca7b40458016011c8258017202604ec8bb8abf0886011202fd0c3002e404c0ec894700bd00c60188179007100c601c800b2306011c8258017202603bc01687f500165c448c1402d8016460c023904b002e404c077813b0816101c207840100c245fc8bb918522f6107405b9151005a04ac3aa874900624bfc2928f9e80631144a73402d808e412c79282ed021e443a005c03100da00b48bf80472096005c809813b2186055c749917b018a3f3423281a5030e002c83c80750b09) (ReplayFast.packedGroup 6 0xee01d80bb00762854038803909da2b04034828f0a3603f4898403b89da036c01d85430a5d00ee04f80a309da01c405980db007600c404780390a36286c0368057052901b604f80a309da01c405980db007600c404780390a36286c898806d00af5abc0668a7a807701a408e80570075047601c80fd22620a3c03c87fb0242283a07ec5c52416431a06dc09f014602cc038803909da2834544828f00d200c428d9131011e0a54b578a6d019b1b9c1a1916e816700e437b92da81471c5404fc071007213b428d918d2a22075203cc10f141901c601c80b300e101d6377812700ae01d2038c071158a285404f807b050603d41c78a750eda297a038c03909da01c403c80a30a3615542ac818f033606742318295143e01ec141803502b61b9c066852f01f60e52066d1291fb24aec7de875f206d028e038807902b600c404780a3025a267a051c38b305901e63818078813f0e4407a4071895e14f440292b900e2027c50f93b714fd027e04f83910e0601da04fc703285101c604f84af038e01ec0518315095e00e429e88010f0e13b4121862500da0964066801b0272036c455819f0a8601c206dc243052a01b42a981a523990336276813900721454121829500da13b4066855300d2069485340cd848605bc50f40c584ce06d412240a3958206fc56f408586b60d145e440818b6a132202ac2ad0c2e1bac2334009823e10a400440538ad2189c4924031825600c42a982b5000602045488551151e1b2c018812b063e0ad400191bb0a3612bc423925100a620d42ee88c300a9014e018812b063e46ec423925100a600140ad95de810300c4095831f00a6154404291bb108e4944040803102560c7c15a80030aa202148dd884f0e462154560408588c600c4095831f00a60ad40018ab514ba2ab4311849100521fec063801b0c36043c34883550d0e4a9455894ab1065020621692fd03e656f2029c053056a04ac001813314f6020405591bb109e1c8c042885514dd021609585530061020609585510061014e15a812b000600e40298085025600c4b888341060a0a8c3668315056a000c341855100d202ac35084ab0e360202042c12b0ada0ad413c4053860a00c415a812b0006014c04291bb108e471c420807b07220c2c53383771a4a58ba042c31500620ad40958003042d014e018812b0aa60d0434182a3060a0ad40958003062a00c42a880ab2376211c3c682bf03760b0442287cb0a361a84034808500a612bc062810d0079021624e86c50616457a029c3df09e60ddc1f54031856a04ac00180fd0d3a00c45e188452356028c18a97ed00a61a0c35f949d02e60212051c0cf287900c607e80cd056a04ac00180fd006202142a780da810b0ad40958003007203f434180850156295428d8ee0810b0ad4095800301fa18bc03d862d061600e40428a5f14ba296408e878314ad0216317807b07161c54b9d4031856a04ac001803901fa04dcb8880310a3600ec0428aad14ba00140ad881b0a86031a018c2b50256000c07e81372e2216cc01880a30a2e16e453d40a38146153c09541378d3a46e442291ab2acd028e07e869d0de221a492882b50256000c002815b061603f4adb87152e76297c8f78a5880630ad4095800300a603f434e86cf0d6a1bc443587e52372259c2898031000a006c34884b7048a35741f680a28063508415a812b000629c42a1803081fb0ad4095800301fa0ad40958003158a130c2a18a8b085604dc2d98a6b2f0a56ec53f8847000a49440ad853e826f1a4426182b50256000c56286cb060a1a0c1858a6b2f0a0a843518a7f000a04ec9178ad50ace04fc56d8a1f06aa06f409b979121d62ae425486b5070d04fe15a812b000648bc56a83050b6e1c548b3413b856a04ac0018a6b2f0a29fc261800502b60a841828ac50d0606ec09d8adb143e0d54aae82bf15aa1e2c99e927f250e2a2a09dc12b056a000c01c81bb05420c1434182b5143e590c1aa82bf0f1e1e4c3d78851279646ec03d96ed157104de36583050d061a84257865d0e621e4c422879d23763992099c2b50256000c01c412f9d2a00d2095c0f5056a0c2c0d2830506ae5e22094c715001503160628129025e000c095412f8a562c52062c0c503863952095cabd025e2852062c001158a000455e812b018904be3438ac08257154c5608a910aa20e4c556412982522e4c1ab8a1482530d6c1aa808e817702ec562412783a22aa2091c12702462e7a093c30306fe081a091c5bb2b321a7409396b910d649bc5ba411f86b6005208dc6ab08f1034e45e80d2822b0dfc18183dc8227018401a406380c602e2073c54900ae151a057d7c902b60e3c1ba80032d721a4c99a8295062600d434e846106d6113a01fc1a5000600fca3081852d5100fe0d297c9034a000c15481012b8a03ac0d28003240e0aa407793ef0bfa25ac27f95c5015e044402e82ab02021b8c01f83cf23a2039c2d0801c822323042a283cd022d010eb8886810d3a010c25689dd053e4e6c17c82e10fc25c2a087c0571421042eaef87df0ffd02f682e80bd039503464c78038806300c4068877c821339140e441038d3a5c440bd40ffa73a21642ef40099a8e298c07f91ab1632000c004837506f60e046858c3b2ce65ca469f836902b60f0c6a84009801234fa07fc8572ac235444048d3f06c225e46858d1b05e6)))) (q (q (ReplayFast.packedGroup 6 0x3b472285e5043a01540b8800b002e065c385866b01d6037409780378722024a004c011000a007438a86932186005c37686011c8a05b4042834506b6048c0044031849e007476b8087265a522c054401180220a5402b80370c7600c407080288063004402b8053006e00c42e2801d0d261b3c03185430df609d2031c057000a004401891bf258a176c02986e3006e070c2e2801d0d261b3c2a2951f09ce13643dd86fb0e060874b008349076a02f413e85930f8e0304175877b0aa60caa029c005006e0a5431d86cf064100de00e8693000a1c5499a96bf08bd00c600e8005102a30fc4094011802205440088035000a015c23f8659003a1a4c36786fb0dfe00a403586e304ea150c1b84017a8920012008c017000a51240088027800e002a008c031002e00140139449083e057c230971700221b9c01b8e5d2972350201bc3910c7638eca458028802300440024027800a005ca2480370023009c00840378062005c0028da71b3a512406b80371b6e154c2a880071aee364c4a986a10a363e9c23289c0806f00c400b8bc5000a369c1458d9d12be256c06b8e991802512404c801d056a00dc49f925d0e461d9468785610ac60604354873b0816050402980f102fd014e5c592fd259900de00b837f1a1d005e018828f002e00dc5738005126e418a01bc005006e0d14003905a806f0a3c01b9063051201d405c8b73073a3a64371905d00e20e445e4401785120a3c01880050d9e005c01b8053074e018c03a80b90c7a18ec5db85e91791018e00e800501c64b5436783a709160a3c349815f08c218f431d86372a3626946048c0307a60dec717808105e5014e0188005051e005c01b828901ae014c371806300ea02e40388bc90aa615445db896d177501c606b86cf0bd22edc31e83710a8601c47684063800a0a3c1a2815f00c60d9201bcbff177e0c7c01b4053a1b20a3c00280170512014c03a80b9177e124424a8bb7176a154c7688543179201c62a783e1177202545dd4053851e00140af805300c7124424a8bdf17a2154c2a18c090a9e00f42588bf280630014018805708bd00c6002909700e201dc5e28289006201e42a1822d00c61c5203cc6cf11d60b0a018c03100e201d403b8bc505121b9c05c8005177e09f47998e3b07420e445cf8bc924de17a44a28125033a3e9a03bc03100e20a0c05c8715000a0d6c84b801d0722015c71d8f6505a608d48464075977a0a3c6ce4071800a425c018801d068a1c5403884610722015c71d8f6521760b4c8468377046a2ea2038c9390009015e003800480a72ffc1478e50806f00140af8345181e304c18e8baa806300c40028027136900c600280271eb2416c11b8005068a2b9a014c6cf015a029c30d827a803b000400240158d9e084a008cb732851001600880051435004600880050072285407a85530052283c3fd8078802300540028f6d003a00540028a0b0062023c1b4804300f20044504401d800a285200aca1f000b00dc00a800515560074110401580ae00540028adf002a00145359785002a001400e8ab914d629fc2cc8adb043e5a7c33f8ad4802b007400a8543018e01fc55a4015896e1acc155821c800b015c0388037003a00140558aad0a86031c52e80118136206a002c077000a0d0ca5c40058dde02ec01b80750d9e01c400a85d70dde027c34e86f510d61e64436893f24ba01dcada80370c2a4b5c40d865b096612d40ad82f701ea001444285170022014a03bc01514cd01c601b801b14e259f4a5c8a5a806f5d7c30d84c3003a01c40189711011e01dc01b80ab0a5e2a3c1b481a1008601ec55c82830aa6069414a90a6806f03d403b8031011e00e4038975f0c36130c01b95b1081a154c0818b96806f01dc018808f2ebe130c38a8553006e103203bc07100724bf43ff87e50ff65d845334071aebe00745568031011e01c46d780378d661a4c30d86cf06d20aa405f81f9055601442a8803680e31a04b888ac5016e045452f406d8e2a0c4a034c295022500ee1bf8d3680130bcc0048dac803b00ec276806d003a03d40388077006a1e04034828f016501c601d806d003a03d41ba80c3020201c40c68e88818700ec00e837509da00e40ea851b21b502ce56f837b14f501a606c8a1e803b00c404780390a3601b401d84ed003a185c30d86e50e2a032c06185c3019a01a456080b3151103368a0839d2301032e38a86e50c2e179427086930d9e1ac48e582e50d320b5c16780cd01ea12e479585531101007601d8031011e138434984ed019600748e580cf09a614ba067c0cb007600c404784e10d2600748e584a90d6218cc01c806d0a361a84373939d101a1fc43f284f107c216a42d9924b0c950076373806d00760dd4276801d2a22056471d401d8062023c2768039007601b428d80cb003a138435080cd034a3cac077939d0aa620341fb87e5019e0e7c1ce896722f245f40c4854301a1033e0668f2b07ee00c40478693228244a489c913d01860e6c06892cf0a860622066c0f3214d00762d9801d2a2e5ac417c8d010c95032e04f803a814711bc3f9858e813f0dd406580cf00625f6c047406d89da01b42e291bf0a6e482c01d83750072580428d86e7166901b601d837509da171490591bf00da4af4b00921d0a6e4d52036c03b06ea01b4067407180f60de41be8a5500db5aa402bc031011d) (ReplayFast.packedGroup 6 0x8699e810d0d2a0f5400d80210a2602ac2d980110aa20c6c58d4021896e13ac01086d10d660312010c0010ef9006e00d810d267a08341ea86950b9626c416682d9009200b4094401b803604340e284b7267a08341ea86190d6a56d419283b5055a2644048804f000a0f9c01693db014a04a440a855102d9006e368809b00190046020806f0022014404d8361009a006c001805706fe00241c59729030e4322008c0110aa2006a008c05700be01dc00d806b00a201bc1c780790aa60154020842d002e000cbc780290d260aac400880524fe1c94404944b0042012c05884b900ba05a401797b700a618ec008846f03be00fa035c6ef001201dc112801b07161bbc04d837f0aaa18f491381db2191019e94f862710d256b4033862a801f003c0354035802a00d203fc01d289d003e0078015013d003e021816d01ea003c05781a50132416a00cc557014e12dc00c808f002e01fc1558b0680ff023c5a1801900fe2c3c0b38afd071a022a047cb43011e01fcb6d8857235603dc5a3408f8cfa01fa045c63b006d00665918b3f00fe2c3c00c80f48113007403383b68087005c00a92628073146c034400b803a0054005800701e9007600e83e500ee0d741af833f0072043c50a804326ca287c05b8015017d0206155805d014d01de00a800c80e3005c0984067a4a21c8436d4037802a239c38540178d66022401b86b100e2020400b80f514ca154c52f811b14b1005e0388081002e001c01b86b10116154c03b8367012a024c08d8066811701f41b380768103146c01b40778df6002a03ad36b2efd01c6038803701fe0012038c0810aa61c1c38280370d62023c0458007065a02e403a807700e210b4051408b8df619ac04540b9800e01d403b807100f6164490d858e811f1bec3359445013d022e268809e81031bec01b86b3034a041201bc6b300d219ac2688037000e00e201bc6b3011e022c2a98081006e079c02f40b78d66284a047c6b300d219ac26886b10d66023c0038a1315661b6455a4069802a01a2047c6b314ba001c359808f06be02d600a800a813f027c09e4005800a039a059c0050191003e002800e8093001402440af800a0642056c00510cd02ae0028cf8805b001401640a7800a151a04fc005170d026e0028712813300141b74095800a3552049c0051a85023e0028d38811b0014640408b800a2d52042c00518f102060028dfc80ff00145a2407d800a2c7203cc0051cd501de0028ac280eb001456c4071800a2a6a037c00515b901ae0028b7080cf00146934063800a3222030c00518d1017e0028e4680af00146ab4055800a383a029c005191d01460028e76809b00146da4041800a396a01fc0051ce500de0028bfa8063001457a4029800a307a010c0051c61007e002836c803b00142a4401b800a2db200bc01717522b940028bb31762006c5d3801d174a19f42a78ba324b25fb45d088690e423c4c046401d800a2ecc0fa8bb0803700145d98bb12fea2ea200bc00517622ebc0108ba3175225b4b4e4015800a1c5a008c1953051003600280d280130014389807c800b0074004836905520014006946127de0cec2a2805d01f60aac37e947e801b002400a8331001a007415483690d9e065cadb85592c8e0e6431e801704de398410f801101d604d406e80e504ed005e0028544802b003400e89730011003600e800906d200143498545001a17b402e86ed0df60aaa006c009003a0da43679207001a00540fc86e305950056004801d06d2481c1c79647000a1514349801109b20572008c01d00120da4468874f04160422006c009003a0da41c79647000a15141548693009a05ac0d780f900ce03a40844005803a00241b486930d9e186c99a801503f2005c00282cb240e1bf41994005802e002400e8369000a005402f82950a860034114822b1182006c0088df701f253544b4802f0aa64b0c0884011801208a400e83690a86005c460801b002a070c00882a9265a117403795b9268e3054a1d855300820024002801500be0a542a180110a5e0034853401b802e056c00e869300120054002805f0022186c2a1801b00c2042c2304017803a00241b48693266a005438193ee802b0074004869306d20702008c01d0012186c1b485430d264cd415486cf1cc20aac02881070022591c1d188c103f2087a008c01d00120aa4349836900a2022c0578004801b00740048369007e0012004c009034a00342a88030801b001400481a5016a0044795801d0d261b3ca848037254e001c2aa8015001a150c37d86ff04d600a4020886f002e014c248801e80a741fc80b81751f1d0106a1b950d03ce1092014c0df005100de00481a50aa600c638a8015800a069400e8693000e4cd40064011800a002479581a5003a1a4c34b8f6b0aa61c540a54009800a001c0048053002a0a5431d8011003a1a4c36786e300ad005602980050022002401880371bee1b8c37f8014806f014c008816d0012154c0e1801d0d261b3c01b861b0a8601042a880550c76015e37d832680ab1184030896d16f10106004801102da154400b8009038614bca1b90be806f014c008816d0012154c00e86930d9e015400b8037093a01041b24055802205b40048551002205b400481c300a6007434986cf1d2a00de31d803702e21bec11d4053802205b400481c32a52007434986ed266a)) (q (ReplayFast.packedGroup 5 0x2d2009c0170041004600b8081240d002e00a80030486020a001c01b0016154400d800b004a007c00880031c6600a4361854f1be1000e00d800b0026000c56f8003002201fc42b91ab2ace173c0114013802219f400d84b7001600ac15585990d360a44009802d067e019c56f402d8022007409440138522004400e82a90022513c42e885710c21f948d58765253e004433e8d59184201b49d8968f0b6e056c0d380128057006c005877d00223b741af854f004a004436182411aed008e012801124ae153c54c401b8036002e00580108037004403b802b071e005c0128553003a00b401780230dba215c93f801b02b602c415580250022011c55a8f411531008e0088023108500be00f8aa8805b004400e838f002e154c012801f00060aac0168e151be217445f7402d8952009400880b102b614f492e8861278a008c4ba402b804a00440158adf1c92000c00e86110026182c34293a703ae215c6db927f2bbe08cc036402b804a0044bfa8025002200ec0444013803e38cc6f480131ce100960158e371ca2004433e8d41005201d4012402b96b235040168e5d06fe004400e802b003e00f46028613005e00cc672859907b63962019c02d1cba00ac6a080110d120164032827f244e3802017cc051a82397435480112fd231fa016c02b003e00f425b86b305560272015c1430aa22d62012c01f007a004498294311cae004c6ea402380264fca010c0150e15007e26180a6803714fcaef842d1bf5004e00d8021002600140018556802710cc010810d267a083401286350022004c36986d10046007a014c01d0021008e1b1834d06a22e62010c021005a001400d933d0b6600440118e511b4e05346074023802219f4a27885d10ae1f9493f92451c6e01146c940218da6006c99e8619004216fc01185a123ee167c155805d04b9008e010801b021a071499e85b307aa186434a8011005200bc015802302324754b4380a8805f004434a8619021a0f5499e85b300360714010802905521b4c02780a1012e016c12e833b0c6605a42ae40298da60cfc00a8029009e028412e86330c6e0c4c0d597f500d100a602591d50d3609c2010c01b055204340e2933d041a0f542e58ebf004a108420b91d5022e028404b808702720cf200dc10d267a08341ea86190d2a006c01082a9038a166401285cb1d7e27344d8842123aa028404b82d9022e021c19d4021803612dc086933d041a0f5434a802109d600a435a85d50b9500a61ea84b70d2a008427595cf0da64cf49ac804b048a035403982af04a2167c01940218da612dc086933d041a1a5475f86b52722091200dc01b0156008400fc01f0251) (q (ReplayFast.packedGroup 2 0x74013400f80fa003c0188003016610a2005c0430016154c14a81b90069002e00581c30006007400993fb10c21c8c2b08019071e004401c40138c0a12444b7400b8016018c005808d00c21bbc001896d010a154400740118022002c00986ff0a9a154401b4013800e01c2008c0130c760044005807b015a) (ReplayFast.packedGroup 0 0x14001800f002a001c000800d2d72002c004860f00d9003e00a80f5001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34047 : (runProg 6 (evenMask 217) (s34047,get4 s34047 0) p34047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34047 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7112,(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R (R Z4749 u15 15) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R (R Z5166 u86 86) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R (R Z5728 u109 109) u120 120),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z3990 u78 78) u91 91),Z7386,(R u1 Z192 1)⟩,⟨Z1183,(R Z4838 u78 78),Z1183,Z1183⟩,⟨(R u111 Z2018 111),(R Z5290 u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z5990,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4176 u86 86) u120 120),Z7567,(R u65 Z427 65)⟩,⟨(R u32 Z1399 32),(R (R Z4930 u15 15) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2225,(R Z5420 u91 91),Z2225,Z2225⟩,⟨Z3246,Z6466,Z3246,Z3246⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4538 u120 120),Z7761,(R (R Z678 u16 16) u46 46)⟩,⟨(R u32 Z1562 32),(R (R Z5066 u86 86) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2599,(R Z5544 u112 112),Z2599,Z2599⟩,⟨Z3533,Z6830,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R Z7188 u16 16),(R u65 Z27 65)⟩,⟨(R u53 Z1039 53),(R Z4768 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1863 68),(R (R Z5189 u86 86) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2808 53),(R Z5768 u112 112),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R (R Z4034 u78 78) u120 120),(R Z7425 u16 16),Z250⟩,⟨(R u57 Z1239 57),(R (R Z4860 u78 78) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),(R Z5325 u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6094,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4254 u91 91),Z7643,(R Z491 u78 78)⟩,⟨Z1473,(R Z4967 u15 15),Z1473,Z1473⟩,⟨(R u60 Z2254 60),(R (R Z5456 u91 91) u109 109),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3331,Z6550,Z3331,Z3331⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4590 u109 109),(R Z7826 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1617 32),(R (R Z5090 u86 86) u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2647,(R Z5565 u109 109),Z2647,Z2647⟩,⟨Z3593,(R Z6931 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,Z7249,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z4788 u78 78),Z1100,Z1100⟩,⟨Z1931,(R Z5221 u91 91),Z1931,Z1931⟩,⟨Z2878,(R Z5800 u112 112),Z2878,Z2878⟩⟩,⟨⟨Z328,(R Z4074 u15 15),(R Z7451 u16 16),Z328⟩,⟨Z1311,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1311,Z1311⟩,⟨(R Z2131 u109 109),(R Z5359 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6294 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4342 u91 91) u112 112),Z7680,(R u4 Z560 4)⟩,⟨(R u32 Z1501 32),(R (R Z5005 u15 15) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2320 u46 46),(R (R (R Z5484 u91 91) u109 109) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,Z6682,Z3385,Z3385⟩⟩,⟨⟨Z887,(R Z4666 u112 112),Z887,Z887⟩,⟨Z1729,(R Z5109 u86 86),Z1729,Z1729⟩,⟨Z2696,Z5657,Z2696,Z2696⟩,⟨Z3637,(R Z6981 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3878,(R Z7302 u16 16),(R u68 Z163 68)⟩,⟨Z1160,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1160,Z1160⟩,⟨Z1973,(R Z5254 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2932 121),(R Z5838 u112 112),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4116 u15 15),Z7501,(R u68 Z372 68)⟩,⟨Z1337,(R Z4903 u78 78),Z1337,Z1337⟩,⟨Z2176,Z5389,Z2176,Z2176⟩,⟨(R u110 Z3196 110),Z6358,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z618,(R Z4408 u120 120),(R Z7722 u64 64),Z618⟩,⟨Z1517,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1517,Z1517⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z5523,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3446,(R Z6781 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R Z964 u91 91),Z4730,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R (R Z5141 u86 86) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R Z5692 u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3707,(R Z7053 u16 16),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z7126,(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R (R Z5171 u86 86) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),(R Z5736 u112 112),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3996 u78 78),(R Z7399 u16 16),(R u65 Z207 65)⟩,⟨(R u32 Z1191 32),(R (R Z4845 u78 78) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,(R Z5296 u112 112),Z2026,Z2026⟩,⟨(R u57 Z2953 57),Z6030,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,(R Z4194 u91 91),Z7579,Z436⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4945 u15 15) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2232 111),(R (R Z5424 u91 91) u112 112),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u111 Z3257 111),(R Z6490 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z737,Z4552,Z7782,Z737⟩,⟨Z1571,(R Z5072 u86 86),Z1571,Z1571⟩,⟨Z2605,Z5550,Z2605,Z2605⟩,⟨Z3547,Z6843,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R Z7194 u16 16),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4773 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1877 53),(R Z5200 u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2818 53),(R Z5773 u112 112),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4044 u78 78),(R Z7432 u16 16),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),(R (R Z4864 u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5330,Z2083,Z2083⟩,⟨(R u57 Z3012 57),Z6114,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4290,Z7647,(R Z515 u15 15)⟩,⟨Z1478,(R (R Z4971 u15 15) u109 109),Z1478,Z1478⟩,⟨Z2264,(R Z5463 u91 91),Z2264,Z2264⟩,⟨Z3351,Z6581,Z3351,Z3351⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4614,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R (R Z5094 u86 86) u91 91) u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2660,(R Z5570 u112 112),Z2660,Z2660⟩,⟨Z3613,(R Z6940 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,Z7255,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z4792 u78 78) u112 112),Z1134,Z1134⟩,⟨(R u110 Z1952 110),Z5226,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2885 u64 64),(R Z5813 u120 120),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z334,(R Z4086 u15 15),(R (R Z7460 u16 16) u64 64),Z334⟩,⟨Z1319,(R (R Z4884 u78 78) u112 112),Z1319,Z1319⟩,⟨Z2145,(R Z5366 u112 112),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6310 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4362 u91 91),Z7689,(R u68 Z577 68)⟩,⟨Z1505,(R Z5012 u15 15),Z1505,Z1505⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R Z5489 u91 91) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3413,(R Z6716 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R Z913 u86 86),Z4686,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1738,(R Z5114 u86 86),Z1738,Z1738⟩,⟨(R Z2716 u124 124),Z5670,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3645,Z6992,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,Z7334,(R u68 Z167 68)⟩,⟨Z1165,(R (R Z4811 u78 78) u91 91),Z1165,Z1165⟩,⟨(R Z1998 u47 47),Z5266,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),(R Z5845 u112 112),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4124 u86 86),(R Z7511 u64 64),(R u68 Z379 68)⟩,⟨Z1346,(R (R Z4909 u15 15) u86 86),Z1346,Z1346⟩,⟨(R u110 Z2181 110),(R Z5396 u109 109),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u110 Z3203 110),Z6379,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z639,Z4470,Z7733,Z639⟩,⟨Z1533,(R (R Z5043 u15 15) u120 120),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5530,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z6787 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4735 u15 15) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R (R Z5149 u86 86) u109 109),Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R Z5704 u120 120),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3713,(R Z7070 u16 16),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7132,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z4758 u78 78) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R (R Z5176 u86 86) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R Z5749 u120 120),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4018 u78 78) u109 109),(R Z7405 u16 16),(R u65 Z214 65)⟩,⟨Z1205,(R (R Z4851 u78 78) u109 109),Z1205,Z1205⟩,⟨Z2038,(R Z5309 u120 120),Z2038,Z2038⟩,⟨(R u121 Z2978 121),Z6050,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z461,Z4210,(R Z7604 u64 64),Z461⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4956 u15 15) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2239,(R Z5429 u91 91),Z2239,Z2239⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z6502,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4563 u112 112),(R Z7802 u64 64),(R u111 Z744 111)⟩,⟨Z1599,(R Z5079 u86 86),Z1599,Z1599⟩,⟨Z2610,Z5554,Z2610,Z2610⟩,⟨Z3568,(R Z6873 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R Z7214 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R (R Z4777 u78 78) u112 112),Z1082,Z1082⟩,⟨(R u53 Z1891 53),Z5207,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2822 53),(R Z5784 u120 120),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4052 u15 15) u86 86),(R Z7436 u16 16),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R Z4870 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R Z5336 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3036 121),Z6162,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4306,Z7655,(R Z540 u91 91)⟩,⟨Z1487,(R Z4977 u15 15),Z1487,Z1487⟩,⟨(R Z2290 u112 112),(R (R Z5473 u91 91) u109 109),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3357,Z6610,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4634 u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,(R (R Z5100 u86 86) u91 91),Z1680,Z1680⟩,⟨Z2665,Z5579,Z2665,Z2665⟩,⟨Z3617,(R Z6958 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3864,(R Z7277 u64 64),(R u4 Z153 4)⟩,⟨Z1146,(R Z4797 u78 78),Z1146,Z1146⟩,⟨(R u110 Z1961 110),Z5230,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2920 57),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4094 u15 15) u112 112),(R Z7468 u16 16),(R u4 Z346 4)⟩,⟨Z1326,(R Z4889 u78 78),Z1326,Z1326⟩,⟨(R Z2161 u46 46),Z5373,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6322 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4378,(R Z7696 u64 64),(R u68 Z586 68)⟩,⟨Z1509,(R Z5020 u15 15),Z1509,Z1509⟩,⟨(R u111 Z2446 111),(R Z5497 u91 91),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3420,Z6734,Z3420,Z3420⟩⟩,⟨⟨Z917,(R Z4694 u120 120),Z917,Z917⟩,⟨Z1749,(R (R Z5130 u86 86) u109 109),Z1749,Z1749⟩,⟨(R u53 Z2722 53),Z5679,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R Z7015 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R Z7352 u64 64),(R u68 Z171 68)⟩,⟨Z1174,(R Z4816 u78 78),Z1174,Z1174⟩,⟨Z2004,(R Z5273 u120 120),Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R Z5859 u120 120),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4136 u86 86),(R Z7521 u64 64),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z4915 u15 15) u86 86),Z1358,Z1358⟩,⟨(R Z2210 u47 47),(R Z5402 u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6422,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4506,Z7739,(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5056 u15 15),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5534 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4740 u15 15) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R Z5156 u86 86),Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z5713 u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,(R Z7077 u16 16),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7162 u64 64),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),(R (R Z4762 u78 78) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1857 68),(R Z5181 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R (R Z5761 u109 109) u112 112),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4026 u78 78),(R Z7421 u16 16),Z228⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z4855 u78 78) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2053,(R Z5318 u91 91),Z2053,Z2053⟩,⟨(R u121 Z2982 121),Z6070,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z476,(R Z4238 u120 120),Z7634,Z476⟩,⟨Z1469,(R (R Z4960 u15 15) u91 91),Z1469,Z1469⟩,⟨Z2247,(R (R Z5447 u91 91) u112 112),Z2247,Z2247⟩,⟨Z3319,(R Z6530 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u111 Z749 111),Z4570,Z7810,(R u111 Z749 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5084 u86 86) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2634,(R (R Z5559 u109 109) u112 112),Z2634,Z2634⟩,⟨Z3575,(R Z6900 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3832,(R Z7237 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R Z4783 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R (R Z5215 u91 91) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R Z5795 u109 109),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4062 u15 15) u91 91),(R (R Z7443 u16 16) u64 64),(R Z307 u15 15)⟩,⟨Z1300,(R Z4875 u78 78),Z1300,Z1300⟩,⟨(R u121 Z2117 121),Z5353,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u60 Z3066 60),Z6226,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z546,(R Z4322 u91 91),Z7668,Z546⟩,⟨Z1497,(R Z4993 u15 15),Z1497,Z1497⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5479 u91 91),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3376,Z6666,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R Z4650 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5105 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2671 60),Z5586,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3625,Z6972,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,(R Z7296 u16 16),(R u4 Z158 4)⟩,⟨Z1154,(R (R Z4802 u78 78) u91 91),Z1154,Z1154⟩,⟨Z1966,Z5247,Z1966,Z1966⟩,⟨(R u57 Z2927 57),(R (R Z5828 u109 109) u120 120),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4104 u15 15),(R (R Z7478 u16 16) u64 64),(R u68 Z365 68)⟩,⟨Z1331,(R Z4896 u78 78),Z1331,Z1331⟩,⟨(R u110 Z2169 110),(R Z5382 u109 109),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3180 u64 64),(R Z6342 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4398,(R Z7704 u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1513 32),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R Z5505 u91 91) u120 120),(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨Z3427,(R Z6764 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z941,(R Z4714 u120 120),Z941,Z941⟩,⟨Z1761,(R Z5136 u86 86),Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z5687 u112 112),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,(R Z7036 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z175,(R (R Z3976 u15 15) u78 78),(R Z7361 u64 64),Z175⟩,⟨Z1179,(R Z4820 u78 78),Z1179,Z1179⟩,⟨Z2010,Z5283,Z2010,Z2010⟩,⟨(R u121 Z2945 121),Z5954,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4162 u86 86) u112 112),(R Z7538 u64 64),(R u65 Z418 65)⟩,⟨Z1394,(R (R Z4922 u15 15) u91 91),Z1394,Z1394⟩,⟨(R u111 Z2221 111),(R Z5413 u120 120),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3237 u47 47),Z6453,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z660,Z4520,Z7749,Z660⟩,⟨(R u32 Z1555 32),(R Z5062 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z5540,Z2576,Z2576⟩,⟨Z3527,Z6823,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4744 u15 15) u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R (R Z5161 u86 86) u120 120),Z1817,Z1817⟩,⟨(R u117 Z2749 117),Z5720,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3732,Z7087,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7117 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z4750 u15 15) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z5167 u86 86) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R Z5732 u112 112),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z3992 u78 78) u91 91),(R Z7387 u64 64),(R u1 Z193 1)⟩,⟨(R u32 Z1184 32),(R Z4839 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2020 111),(R Z5291 u109 109),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z5998,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u86 86),Z7568,(R u65 Z428 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z4933 u15 15) u120 120),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u111 Z2226 111),(R Z5421 u91 91),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u111 Z3247 111),Z6469,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z732,(R Z4540 u120 120),(R Z7762 u64 64),Z732⟩,⟨Z1564,(R Z5067 u86 86),Z1564,Z1564⟩,⟨Z2600,Z5545,Z2600,Z2600⟩,⟨Z3534,(R Z6838 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R Z7190 u16 16),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5193 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2809 53),(R Z5769 u112 112),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R (R Z4035 u78 78) u120 120),(R Z7426 u16 16),Z251⟩,⟨(R u57 Z1242 57),(R (R Z4861 u78 78) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5326 u91 91),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6098 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z492 u78 78),Z4266,Z7644,(R Z492 u78 78)⟩,⟨Z1474,(R Z4968 u15 15),Z1474,Z1474⟩,⟨Z2255,(R (R Z5457 u91 91) u112 112),Z2255,Z2255⟩,⟨Z3337,Z6562,Z3337,Z3337⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4594 u112 112),Z7835,(R (R Z806 u78 78) u112 112)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5091 u86 86) u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2648,(R Z5566 u112 112),Z2648,Z2648⟩,⟨Z3594,(R Z6933 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,Z7250,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,(R Z4789 u78 78),Z1129,Z1129⟩,⟨Z1937,Z5223,Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R Z5801 u112 112),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z329,(R Z4078 u15 15),(R (R Z7452 u16 16) u64 64),Z329⟩,⟨Z1315,(R (R Z4881 u78 78) u109 109),Z1315,Z1315⟩,⟨Z2136,Z5361,Z2136,Z2136⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6298 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4346 u91 91),(R Z7681 u64 64),(R u4 Z561 4)⟩,⟨(R u32 Z1502 32),(R (R Z5008 u15 15) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u110 Z2391 110),(R (R Z5486 u91 91) u109 109),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3386,(R Z6685 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z888,(R Z4672 u112 112),Z888,Z888⟩,⟨Z1734,(R Z5110 u86 86),Z1734,Z1734⟩,⟨(R (R Z2713 u120 120) u124 124),Z5662,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3641,Z6982,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,(R (R Z7306 u16 16) u64 64),(R u68 Z164 68)⟩,⟨Z1161,(R (R Z4807 u78 78) u91 91),Z1161,Z1161⟩,⟨Z1977,Z5257,Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z5841 u112 112),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4118 u15 15),Z7502,(R u68 Z373 68)⟩,⟨Z1338,(R (R Z4904 u15 15) u86 86),Z1338,Z1338⟩,⟨Z2177,(R (R Z5390 u109 109) u112 112),Z2177,Z2177⟩,⟨(R u110 Z3198 110),Z6362,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z619,Z4414,Z7725,Z619⟩,⟨Z1518,(R (R Z5040 u15 15) u112 112),Z1518,Z1518⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5525 u112 112),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3451,(R Z6782 u16 16),Z3451,Z3451⟩⟩,⟨⟨Z966,Z4732,Z966,Z966⟩,⟨Z1782,(R Z5142 u86 86),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z5693,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3708,Z7057,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R Z7127 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R (R Z5172 u86 86) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z5737 u112 112),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4006 u78 78),(R Z7400 u16 16),(R u65 Z208 65)⟩,⟨(R u32 Z1193 32),(R Z4848 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2030,(R Z5297 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z6034,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R Z4196 u91 91),Z7586,Z440⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4948 u15 15) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2233 111),(R Z5425 u91 91),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3259,(R Z6491 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u111 Z738 111),Z4554,(R Z7786 u64 64),(R u111 Z738 111)⟩,⟨Z1593,(R (R Z5073 u86 86) u91 91),Z1593,Z1593⟩,⟨Z2607,(R Z5551 u109 109),Z2607,Z2607⟩,⟨Z3563,(R Z6847 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7197 u16 16),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4774 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z5201 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z5774,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4045 u78 78),(R (R Z7433 u16 16) u64 64),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R Z4867 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5331,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),Z6126,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,Z4291,Z7650,Z517⟩,⟨Z1479,(R (R Z4972 u15 15) u112 112),Z1479,Z1479⟩,⟨Z2270,(R (R Z5465 u91 91) u109 109),Z2270,Z2270⟩,⟨Z3352,Z6594,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4616,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R (R Z5095 u86 86) u91 91) u112 112),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2661,(R Z5571 u112 112),Z2661,Z2661⟩,⟨Z3614,(R Z6941 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R Z7256 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z4793 u78 78),Z1135,Z1135⟩,⟨Z1954,(R Z5227 u109 109),Z1954,Z1954⟩,⟨(R u57 Z2914 57),Z5816,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4088 u15 15),(R Z7462 u16 16),(R u4 Z335 4)⟩,⟨Z1320,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1320,Z1320⟩,⟨Z2151,(R Z5369 u120 120),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6312 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4364 u91 91),Z7691,(R u68 Z580 68)⟩,⟨Z1506,(R (R Z5013 u15 15) u109 109),Z1506,Z1506⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R (R Z5490 u91 91) u112 112) u120 120),(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,⟨Z3415,Z6721,Z3415,Z3415⟩⟩,⟨⟨Z914,Z4690,Z914,Z914⟩,⟨Z1743,(R Z5127 u86 86),Z1743,Z1743⟩,⟨(R (R Z2717 u120 120) u124 124),Z5671,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3647,Z6995,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R Z7342 u64 64),(R u68 Z168 68)⟩,⟨Z1166,(R (R Z4812 u78 78) u91 91),Z1166,Z1166⟩,⟨Z2000,Z5267,Z2000,Z2000⟩,⟨(R u121 Z2938 121),(R (R Z5848 u112 112) u120 120),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,(R Z4126 u86 86),Z7512,Z384⟩,⟨Z1347,(R (R Z4911 u15 15) u86 86),Z1347,Z1347⟩,⟨Z2186,(R Z5397 u112 112),Z2186,Z2186⟩,⟨(R u110 Z3204 110),Z6394,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4486 u112 112),Z7734,(R (R Z647 u78 78) u109 109)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5047 u15 15) u120 120),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5531,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3491,(R Z6788 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z970,(R (R (R Z4736 u15 15) u78 78) u91 91),Z970,Z970⟩,⟨Z1790,(R (R Z5150 u86 86) u112 112),Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z5708,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3715,(R Z7071 u16 16),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7136 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z4759 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R (R Z5177 u86 86) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R Z5754 u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4020 u78 78) u109 109),(R (R Z7410 u16 16) u64 64),(R u65 Z218 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4852 u78 78) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2042,Z5312,Z2042,Z2042⟩,⟨(R u121 Z2979 121),Z6054,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z462,Z4212,(R Z7622 u64 64),Z462⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4957 u15 15) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2242,(R Z5430 u91 91),Z2242,Z2242⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6513,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z745,(R Z4564 u112 112),Z7803,Z745⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5080 u86 86) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2611,(R Z5555 u120 120),Z2611,Z2611⟩,⟨Z3570,Z6876,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R Z7226 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R Z4778 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1900 117),(R Z5208 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),(R Z5785 u120 120),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4054 u15 15),(R Z7438 u16 16),(R Z303 u15 15)⟩,⟨(R Z1282 u91 91),(R Z4871 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2100 57),Z5338,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3037 121),(R Z6166 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,Z4307,Z7658,Z541⟩,⟨Z1490,(R Z4978 u15 15),Z1490,Z1490⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5474 u91 91) u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,Z6622,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4636 u109 109) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5101 u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z5580,Z2666,Z2666⟩,⟨Z3618,Z6964,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3866,(R Z7282 u64 64),(R u4 Z155 4)⟩,⟨Z1151,(R Z4798 u78 78),Z1151,Z1151⟩,⟨Z1962,(R Z5231 u120 120),Z1962,Z1962⟩,⟨(R u57 Z2921 57),(R (R Z5821 u109 109) u112 112),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4096 u15 15) u112 112),(R Z7469 u16 16),(R u4 Z347 4)⟩,⟨Z1328,(R (R Z4890 u78 78) u120 120),Z1328,Z1328⟩,⟨(R u110 Z2163 110),(R Z5374 u109 109),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4382,Z7699,(R u68 Z587 68)⟩,⟨Z1510,(R (R Z5025 u15 15) u120 120),Z1510,Z1510⟩,⟨(R u111 Z2447 111),(R (R Z5499 u91 91) u120 120),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3422,Z6737,Z3422,Z3422⟩⟩,⟨⟨Z935,(R Z4695 u120 120),Z935,Z935⟩,⟨Z1750,(R (R Z5131 u86 86) u112 112),Z1750,Z1750⟩,⟨(R u53 Z2724 53),(R (R Z5680 u109 109) u112 112),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R Z7021 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3973 u15 15) u78 78),Z7353,(R u68 Z172 68)⟩,⟨Z1176,(R Z4817 u78 78),Z1176,Z1176⟩,⟨(R u111 Z2005 111),Z5276,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2942 121),(R Z5864 u120 120),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4142 u86 86),Z7522,(R u1 Z398 1)⟩,⟨Z1363,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1363,Z1363⟩,⟨(R Z2212 u47 47),Z5403,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3233 u64 64),Z6425,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4510,(R Z7740 u64 64),(R Z651 u109 109)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5057 u86 86),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5535 u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z6818,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4741 u15 15) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R (R Z5157 u86 86) u109 109),Z1814,Z1814⟩,⟨(R u117 Z2745 117),Z5716,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,(R Z7080 u16 16),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,Z7165,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5182 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),(R (R Z5764 u109 109) u120 120),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z242,(R Z4028 u78 78),(R (R Z7422 u16 16) u64 64),Z242⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4857 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2060,(R (R Z5319 u91 91) u109 109),Z2060,Z2060⟩,⟨Z2999,Z6074,Z2999,Z2999⟩⟩,⟨⟨Z482,(R Z4240 u120 120),Z7637,Z482⟩,⟨Z1470,(R (R (R Z4962 u15 15) u91 91) u120 120),Z1470,Z1470⟩,⟨(R u60 Z2248 60),(R Z5448 u91 91),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3322,Z6538,Z3322,Z3322⟩⟩,⟨⟨(R u111 Z750 111),(R Z4574 u120 120),(R Z7811 u64 64),(R u111 Z750 111)⟩,⟨(R u32 Z1607 32),(R Z5086 u86 86),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,(R Z5561 u109 109),Z2635,Z2635⟩,⟨Z3577,Z6907,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,Z7238,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,(R (R Z4784 u78 78) u91 91),Z1095,Z1095⟩,⟨(R u117 Z1913 117),(R Z5216 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),(R Z5796 u112 112),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z310,(R (R Z4064 u15 15) u91 91),(R Z7444 u16 16),Z310⟩,⟨Z1302,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1302,Z1302⟩,⟨(R u121 Z2119 121),Z5354,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u60 Z3072 60),(R Z6234 u16 16),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4326 u91 91),(R Z7672 u64 64),(R u4 Z548 4)⟩,⟨Z1498,(R (R Z4995 u15 15) u112 112),Z1498,Z1498⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5480 u91 91),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3380,(R Z6669 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z4654 u112 112),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5106 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 Z2677 60),Z5653,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,(R Z7297 u16 16),(R u68 Z160 68)⟩,⟨Z1156,(R (R Z4803 u78 78) u91 91),Z1156,Z1156⟩,⟨(R u110 Z1967 110),Z5248,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2928 57),(R (R Z5833 u109 109) u120 120),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4106 u15 15) u120 120),(R (R Z7482 u16 16) u64 64),(R u68 Z366 68)⟩,⟨Z1334,(R Z4897 u78 78),Z1334,Z1334⟩,⟨(R u110 Z2173 110),(R Z5383 u112 112),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6346 u16 16) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4405 u120 120),(R Z7711 u64 64),Z599⟩,⟨(R u32 Z1514 32),(R (R Z5034 u15 15) u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),(R Z5508 u91 91),(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨Z3428,Z6768,Z3428,Z3428⟩⟩,⟨⟨Z942,(R Z4716 u120 120),Z942,Z942⟩,⟨Z1762,(R Z5137 u86 86),Z1762,Z1762⟩,⟨(R u53 Z2729 53),(R Z5688 u112 112),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,(R Z7038 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z3980 u78 78) u86 86),(R Z7369 u64 64),(R u1 Z176 1)⟩,⟨Z1180,(R (R Z4822 u78 78) u120 120),Z1180,Z1180⟩,⟨(R u111 Z2011 111),Z5284,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2946,(R Z5970 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4164 u86 86) u112 112),(R Z7556 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1395 32),(R Z4923 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2222 111),(R Z5414 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u111 Z3243 111),Z6454,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z669,(R Z4522 u109 109),(R Z7753 u64 64),Z669⟩,⟨(R u32 Z1557 32),(R Z5063 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z5541,Z2581,Z2581⟩,⟨Z3528,Z6827,Z3528,Z3528⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4745 u15 15) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R Z5163 u86 86),Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R Z5721 u120 120),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3733,(R Z7106 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7118,(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z5733 u112 112),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3993 u78 78),(R Z7391 u64 64),(R u65 Z202 65)⟩,⟨Z1186,(R Z4840 u78 78),Z1186,Z1186⟩,⟨(R u111 Z2021 111),(R Z5293 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2951 57),Z6010,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4186 u86 86),Z7576,(R u65 Z430 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z4937 u15 15) u91 91),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u111 Z2228 111),(R Z5422 u91 91),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u111 Z3254 111),Z6486,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z734,Z4546,(R Z7768 u64 64),Z734⟩,⟨Z1566,(R (R Z5069 u86 86) u120 120),Z1566,Z1566⟩,⟨Z2601,Z5546,Z2601,Z2601⟩,⟨Z3538,Z6839,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7191 u16 16),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z4770 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z5197,Z1871,Z1871⟩,⟨(R u53 Z2810 53),(R (R Z5770 u112 112) u120 120),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z258,(R (R Z4036 u78 78) u120 120),(R Z7428 u16 16),Z258⟩,⟨(R u57 Z1244 57),(R Z4862 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2081 u112 112) u120 120),Z5328,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z6100 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,Z4274,Z7645,Z493⟩,⟨Z1475,(R Z4969 u15 15),Z1475,Z1475⟩,⟨(R u60 Z2256 60),(R (R Z5460 u91 91) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,(R Z6568 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4598,(R Z7836 u64 64),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5092 u86 86) u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2649,(R Z5567 u112 112),Z2649,Z2649⟩,⟨Z3595,(R Z6934 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,Z7251,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,(R Z4790 u78 78),Z1130,Z1130⟩,⟨(R Z1945 u46 46),Z5224,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2881 u64 64),(R Z5807 u120 120),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,(R Z4080 u15 15),(R Z7455 u16 16),Z330⟩,⟨Z1316,(R (R Z4882 u78 78) u109 109),Z1316,Z1316⟩,⟨Z2138,Z5362,Z2138,Z2138⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6302 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4350 u91 91),(R Z7687 u64 64),(R u4 Z566 4)⟩,⟨(R u32 Z1503 32),(R Z5010 u15 15),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R Z5487 u91 91) u109 109),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,⟨Z3390,(R Z6686 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z899,Z4674,Z899,Z899⟩,⟨Z1735,(R (R Z5111 u86 86) u120 120),Z1735,Z1735⟩,⟨(R (R Z2714 u120 120) u124 124),Z5663,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3642,Z6986,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,Z7332,(R u68 Z165 68)⟩,⟨Z1163,(R (R Z4808 u78 78) u91 91),Z1163,Z1163⟩,⟨Z1984,(R Z5261 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R Z5842 u112 112),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4120 u15 15),Z7506,(R u68 Z377 68)⟩,⟨Z1339,(R (R (R Z4906 u15 15) u86 86) u91 91),Z1339,Z1339⟩,⟨Z2178,(R (R Z5393 u109 109) u120 120),Z2178,Z2178⟩,⟨Z3199,Z6370,Z3199,Z3199⟩⟩,⟨⟨(R Z620 u15 15),Z4416,(R Z7726 u64 64),(R Z620 u15 15)⟩,⟨Z1519,(R (R Z5041 u15 15) u112 112),Z1519,Z1519⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5527,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3456,(R Z6783 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4733 u15 15) u78 78) u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R (R Z5144 u86 86) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z5694 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3710,Z7058,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7128,(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R Z4756 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R (R Z5173 u86 86) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R Z5743 u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4008 u78 78),(R Z7401 u16 16),(R u65 Z212 65)⟩,⟨Z1195,(R Z4849 u78 78),Z1195,Z1195⟩,⟨Z2032,(R Z5303 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2956 57),Z6038,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z453,Z4198,(R Z7587 u64 64),Z453⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z4952 u15 15) u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2234 111),(R Z5426 u91 91),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z6493,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4561 u112 112),(R Z7790 u64 64),(R u111 Z740 111)⟩,⟨Z1594,(R Z5074 u86 86),Z1594,Z1594⟩,⟨Z2608,(R Z5552 u112 112),Z2608,Z2608⟩,⟨Z3564,(R Z6855 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z7200 u16 16),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),(R Z4775 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u53 Z1885 53),(R Z5204 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),Z5778,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4046 u78 78),(R Z7434 u16 16),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R (R Z4868 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z5332 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),Z6130,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4298 u120 120),(R Z7651 u64 64),(R Z518 u15 15)⟩,⟨Z1481,(R Z4974 u15 15),Z1481,Z1481⟩,⟨Z2272,(R (R Z5466 u91 91) u112 112),Z2272,Z2272⟩,⟨Z3353,Z6602,Z3353,Z3353⟩⟩,⟨⟨Z811,(R (R Z4622 u109 109) u112 112),Z811,Z811⟩,⟨Z1659,(R (R Z5096 u86 86) u91 91),Z1659,Z1659⟩,⟨Z2662,(R Z5573 u120 120),Z2662,Z2662⟩,⟨Z3615,(R (R Z6945 u16 16) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R Z7264 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R Z4794 u78 78),Z1137,Z1137⟩,⟨(R u110 Z1955 110),(R Z5228 u112 112),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2917 57),(R (R Z5817 u109 109) u112 112),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4090 u15 15) u109 109),(R Z7463 u16 16),(R u4 Z340 4)⟩,⟨Z1322,(R (R Z4887 u78 78) u112 112),Z1322,Z1322⟩,⟨(R Z2157 u46 46),Z5371,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6314 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4366 u91 91),Z7692,(R u68 Z581 68)⟩,⟨Z1507,(R (R Z5014 u15 15) u112 112),Z1507,Z1507⟩,⟨(R u111 Z2444 111),(R (R Z5492 u91 91) u112 112),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3417,(R Z6730 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z915 u86 86),Z4692,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1744,(R Z5128 u86 86),Z1744,Z1744⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5673 u112 112),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3651,(R Z7000 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,Z7343,(R u68 Z169 68)⟩,⟨Z1172,(R Z4814 u78 78),Z1172,Z1172⟩,⟨(R Z2001 u47 47),(R Z5269 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z5849 u112 112) u120 120),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R (R Z4130 u86 86) u91 91),Z7513,Z387⟩,⟨Z1349,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1349,Z1349⟩,⟨Z2189,(R (R Z5399 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3206,(R Z6398 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4490,Z7735,(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5052 u15 15) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5532,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3493,(R Z6791 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4737 u15 15) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5151 u86 86),Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z5709 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3716,(R Z7072 u16 16),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7144 u64 64),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z5178 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z5757 u120 120),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4022 u78 78) u112 112),(R Z7411 u16 16),(R u65 Z219 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4853 u78 78),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2044,(R Z5316 u91 91),Z2044,Z2044⟩,⟨(R u121 Z2980 121),Z6058,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z464,Z4230,(R Z7632 u64 64),Z464⟩,⟨Z1447,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1447,Z1447⟩,⟨Z2243,(R Z5444 u91 91),Z2243,Z2243⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z6526,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z746 111),Z4566,Z7806,(R u111 Z746 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5081 u86 86) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,Z5557,Z2613,Z2613⟩,⟨Z3572,(R Z6883 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,Z7228,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R Z4780 u78 78) u120 120),Z1088,Z1088⟩,⟨(R u117 Z1903 117),(R Z5213 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R (R Z5789 u109 109) u112 112),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,(R Z4056 u15 15),(R Z7439 u16 16),Z304⟩,⟨Z1288,(R (R Z4872 u78 78) u120 120),Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z5339,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R Z6174 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4310,(R Z7659 u64 64),(R Z543 u91 91)⟩,⟨Z1495,(R Z4991 u15 15),Z1495,Z1495⟩,⟨(R Z2292 u124 124),(R Z5475 u91 91),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3373,(R Z6626 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4642 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5103 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z5582 u120 120),Z2667,Z2667⟩,⟨Z3619,Z6965,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,(R Z7292 u64 64),(R u4 Z156 4)⟩,⟨Z1152,(R (R Z4799 u78 78) u91 91),Z1152,Z1152⟩,⟨(R u110 Z1964 110),Z5233,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2922 57),(R (R Z5822 u109 109) u112 112),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4098 u15 15),(R (R Z7473 u16 16) u64 64),(R u4 Z353 4)⟩,⟨Z1329,(R Z4893 u78 78),Z1329,Z1329⟩,⟨Z2164,(R Z5375 u112 112),Z2164,Z2164⟩,⟨Z3158,(R Z6329 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),Z4386,Z7700,(R u68 Z589 68)⟩,⟨(R u32 Z1511 32),(R Z5027 u15 15),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),(R Z5501 u91 91),(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3424,(R Z6749 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z938,(R Z4696 u120 120),Z938,Z938⟩,⟨Z1755,(R Z5132 u86 86),Z1755,Z1755⟩,⟨(R u53 Z2725 53),(R (R Z5683 u109 109) u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,(R Z7026 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3974 u15 15) u78 78),Z7356,(R u68 Z173 68)⟩,⟨Z1177,(R (R Z4818 u78 78) u109 109),Z1177,Z1177⟩,⟨(R u111 Z2008 111),(R Z5278 u112 112),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2943 121),(R Z5865 u120 120),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4146 u86 86),(R Z7530 u64 64),(R u1 Z404 1)⟩,⟨Z1364,(R (R Z4919 u15 15) u86 86),Z1364,Z1364⟩,⟨(R u111 Z2216 111),(R Z5404 u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6442,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z657,Z4514,Z7743,Z657⟩,⟨Z1553,(R (R Z5058 u86 86) u91 91),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5537,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z6819,Z3503,Z3503⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4742 u15 15) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R (R Z5158 u86 86) u112 112),Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z5718 u112 112),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R (R Z7081 u16 16) u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7172 u64 64),(R u65 Z25 65)⟩,⟨(R u53 Z1036 53),(R (R Z4766 u78 78) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),(R (R Z5183 u86 86) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,(R Z5766 u109 109),Z2806,Z2806⟩⟩,⟨⟨Z248,(R Z4032 u78 78),(R Z7423 u16 16),Z248⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z4858 u78 78),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5320 u91 91) u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6077,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z487 u78 78),Z4246,Z7641,(R Z487 u78 78)⟩,⟨Z1471,(R (R Z4964 u15 15) u91 91),Z1471,Z1471⟩,⟨Z2249,(R Z5453 u91 91),Z2249,Z2249⟩,⟨Z3323,Z6546,Z3323,Z3323⟩⟩,⟨⟨(R u111 Z751 111),Z4582,(R Z7817 u64 64),(R u111 Z751 111)⟩,⟨(R u32 Z1608 32),(R Z5087 u86 86),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,(R (R Z5562 u109 109) u120 120),Z2639,Z2639⟩,⟨Z3589,(R Z6916 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R Z7247 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1096,(R Z4785 u78 78),Z1096,Z1096⟩,⟨(R Z1919 u109 109),(R (R Z5218 u91 91) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2848 117),(R Z5797 u112 112),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z315,(R Z4066 u15 15),(R Z7447 u16 16),Z315⟩,⟨Z1305,(R (R Z4877 u78 78) u109 109),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z5355 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6262,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4330 u91 91),Z7673,(R u4 Z554 4)⟩,⟨Z1499,(R (R Z4998 u15 15) u120 120),Z1499,Z1499⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3382,(R Z6670 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z882,(R Z4656 u112 112),Z882,Z882⟩,⟨Z1706,(R (R Z5107 u86 86) u109 109),Z1706,Z1706⟩,⟨(R u60 Z2681 60),Z5654,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3633,Z6977,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R Z7298 u16 16),(R u68 Z161 68)⟩,⟨Z1157,(R (R Z4804 u78 78) u91 91),Z1157,Z1157⟩,⟨(R u110 Z1968 110),Z5249,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2929 57),(R (R Z5834 u109 109) u120 120),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4108 u15 15) u120 120),(R (R Z7488 u16 16) u64 64),(R u68 Z367 68)⟩,⟨Z1335,(R (R Z4899 u78 78) u120 120),Z1335,Z1335⟩,⟨(R u110 Z2174 110),(R Z5386 u120 120),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6348 u16 16) u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z606,(R Z4406 u120 120),(R Z7717 u64 64),Z606⟩,⟨(R u32 Z1515 32),(R (R Z5035 u15 15) u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z5521,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3430,Z6769,Z3430,Z3430⟩⟩,⟨⟨Z950,(R Z4718 u120 120),Z950,Z950⟩,⟨Z1763,(R Z5138 u86 86),Z1763,Z1763⟩,⟨(R u53 Z2731 53),(R (R Z5689 u112 112) u120 120),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3691,Z7042,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3986 u78 78),Z7381,(R u1 Z180 1)⟩,⟨Z1181,(R Z4824 u78 78),Z1181,Z1181⟩,⟨(R u111 Z2012 111),(R (R Z5285 u109 109) u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z5974,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4166 u86 86),Z7559,(R u65 Z422 65)⟩,⟨Z1396,(R Z4926 u15 15),Z1396,Z1396⟩,⟨Z2223,Z5417,Z2223,Z2223⟩,⟨Z3244,Z6456,Z3244,Z3244⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4526 u112 112),Z7754,(R (R Z675 u16 16) u46 46)⟩,⟨(R u32 Z1558 32),(R Z5064 u86 86),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2582,Z5542,Z2582,Z2582⟩,⟨Z3530,(R Z6828 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4746 u15 15) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5164 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z5723,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3735,Z7107,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7119,(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z4752 u78 78) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R (R Z5170 u86 86) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R (R Z5734 u112 112) u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3994 u78 78),(R Z7397 u64 64),(R u65 Z206 65)⟩,⟨Z1189,(R (R Z4842 u78 78) u112 112),Z1189,Z1189⟩,⟨(R u111 Z2023 111),(R (R Z5294 u112 112) u120 120),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2952 57),(R Z6026 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4190,(R Z7577 u64 64),(R u65 Z431 65)⟩,⟨(R u60 Z1409 60),(R Z4941 u15 15),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2230,(R (R Z5423 u91 91) u109 109),Z2230,Z2230⟩,⟨(R u111 Z3256 111),(R Z6489 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u111 Z735 111),Z4548,(R Z7781 u64 64),(R u111 Z735 111)⟩,⟨Z1568,(R Z5071 u86 86),Z1568,Z1568⟩,⟨Z2602,(R Z5547 u120 120),Z2602,Z2602⟩,⟨Z3540,Z6842,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7192 u16 16),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z4772 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z5199,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),(R Z5772 u112 112),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4042 u78 78),(R Z7429 u16 16),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z4863 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5329,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z6110 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4282 u109 109),Z7646,(R Z514 u15 15)⟩,⟨Z1476,(R Z4970 u15 15),Z1476,Z1476⟩,⟨(R u60 Z2259 60),(R Z5462 u91 91),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3341,Z6570,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4606 u120 120),(R Z7842 u64 64),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5093 u86 86) u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2659,(R (R Z5568 u112 112) u120 120),Z2659,Z2659⟩,⟨Z3596,(R Z6936 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,Z7252,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,(R (R Z4791 u78 78) u109 109),Z1132,Z1132⟩,⟨(R Z1948 u46 46),Z5225,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2883 u64 64),(R Z5812 u120 120),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z332,(R Z4082 u15 15),(R Z7456 u16 16),Z332⟩,⟨Z1317,(R (R Z4883 u78 78) u112 112),Z1317,Z1317⟩,⟨Z2140,Z5364,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6306 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4354 u91 91) u120 120),Z7688,(R u68 Z574 68)⟩,⟨(R u32 Z1504 32),(R Z5011 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R Z5488 u91 91) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,⟨Z3412,(R Z6710 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z911 u86 86),(R Z4678 u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1736,(R Z5113 u86 86),Z1736,Z1736⟩,⟨(R Z2715 u120 120),(R Z5668 u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3644,(R Z6991 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,Z7333,(R u68 Z166 68)⟩,⟨Z1164,(R (R (R Z4809 u78 78) u91 91) u120 120),Z1164,Z1164⟩,⟨Z1996,(R Z5264 u120 120),Z1996,Z1996⟩,⟨(R u121 Z2936 121),(R (R Z5843 u112 112) u120 120),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4122 u86 86),Z7510,(R u68 Z378 68)⟩,⟨Z1340,(R (R Z4907 u15 15) u86 86),Z1340,Z1340⟩,⟨(R u110 Z2180 110),(R Z5395 u109 109),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u110 Z3200 110),Z6377,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z637,Z4418,(R Z7732 u64 64),Z637⟩,⟨Z1520,(R Z5042 u15 15),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5528 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,(R Z6784 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4734 u15 15) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,(R Z5148 u86 86),Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z5698 u120 120),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3712,(R Z7068 u16 16),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,Z7131,(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),(R (R Z4757 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5174 u86 86) u112 112) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R Z5748 u120 120),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4016 u78 78),(R Z7403 u16 16),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),(R Z4850 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2033,(R Z5308 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2977 121),(R Z6042 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z459,Z4206,(R Z7596 u64 64),Z459⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4955 u15 15) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2235,(R (R Z5427 u91 91) u120 120),Z2235,Z2235⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6494,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z741 111),(R Z4562 u112 112),(R Z7796 u64 64),(R u111 Z741 111)⟩,⟨Z1595,(R Z5077 u86 86),Z1595,Z1595⟩,⟨Z2609,Z5553,Z2609,Z2609⟩,⟨Z3566,Z6869,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7201 u16 16) u64 64),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z4776 u78 78) u109 109),Z1079,Z1079⟩,⟨(R u53 Z1888 53),Z5206,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2821 53),(R Z5779 u120 120),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R Z4048 u78 78),(R Z7435 u16 16),Z281⟩,⟨(R u121 Z1279 121),(R (R Z4869 u78 78) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5333 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),Z6138,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,Z4305,Z7654,Z532⟩,⟨Z1485,(R (R Z4975 u15 15) u120 120),Z1485,Z1485⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5472 u91 91),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3355,Z6606,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R Z4626 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z5577 u120 120),Z2663,Z2663⟩,⟨Z3616,Z6953,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R Z7271 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1143,(R (R Z4795 u78 78) u120 120),Z1143,Z1143⟩,⟨(R u110 Z1959 110),Z5229,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2918 57),(R (R Z5818 u109 109) u112 112),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4092 u15 15) u109 109),(R (R Z7467 u16 16) u64 64),(R u4 Z341 4)⟩,⟨Z1325,(R (R Z4888 u78 78) u112 112),Z1325,Z1325⟩,⟨(R Z2159 u46 46),Z5372,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6318 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,Z7695,(R u68 Z583 68)⟩,⟨Z1508,(R (R Z5017 u15 15) u120 120),Z1508,Z1508⟩,⟨(R u111 Z2445 111),(R (R Z5493 u91 91) u112 112),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3418,(R Z6733 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R Z916 u86 86),(R Z4693 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1746,(R Z5129 u86 86),Z1746,Z1746⟩,⟨(R u53 Z2721 53),(R Z5676 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,(R Z7008 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,Z7344,(R u68 Z170 68)⟩,⟨Z1173,(R Z4815 u78 78),Z1173,Z1173⟩,⟨(R Z2003 u47 47),(R Z5270 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),(R Z5852 u112 112),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4134 u86 86),Z7520,(R u1 Z389 1)⟩,⟨Z1355,(R (R (R Z4914 u15 15) u86 86) u112 112),Z1355,Z1355⟩,⟨Z2198,(R Z5401 u112 112),Z2198,Z2198⟩,⟨Z3211,Z6418,Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4498 u120 120),Z7736,(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5053 u15 15) u120 120),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5533,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R (R Z6792 u16 16) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4739 u15 15) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,(R (R Z5153 u86 86) u120 120),Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z5710 u112 112),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,(R Z7076 u16 16),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7158,(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R (R Z5179 u86 86) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z5760,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R (R Z4024 u78 78) u112 112),(R Z7418 u16 16),Z225⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4854 u78 78),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2052,(R Z5317 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2981 121),Z6066,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z466,Z4234,Z7633,Z466⟩,⟨Z1450,(R (R (R Z4959 u15 15) u91 91) u112 112),Z1450,Z1450⟩,⟨(R u60 Z2245 60),(R Z5445 u91 91),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z6529 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z747 111),Z4567,(R Z7807 u64 64),(R u111 Z747 111)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5082 u86 86),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2623,Z5558,Z2623,Z2623⟩,⟨Z3574,Z6895,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,Z7233,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R Z4782 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R (R Z5214 u91 91) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),(R (R Z5792 u109 109) u120 120),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4058 u15 15),(R Z7442 u16 16),(R Z306 u15 15)⟩,⟨Z1299,(R Z4874 u78 78),Z1299,Z1299⟩,⟨(R u121 Z2112 121),Z5352,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6202,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4314 u91 91),(R Z7666 u64 64),(R Z544 u91 91)⟩,⟨Z1496,(R Z4992 u15 15),Z1496,Z1496⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5477 u91 91) u120 120),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3375,Z6646,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R Z4644 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5104 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2668 60),(R Z5583 u120 120),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3620,(R Z6970 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3873,(R Z7295 u16 16),(R u4 Z157 4)⟩,⟨Z1153,(R (R Z4801 u78 78) u91 91),Z1153,Z1153⟩,⟨(R u110 Z1965 110),Z5234,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2926 57),(R (R Z5824 u109 109) u120 120),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4102 u15 15),(R Z7474 u16 16),(R u68 Z361 68)⟩,⟨Z1330,(R (R Z4894 u78 78) u120 120),Z1330,Z1330⟩,⟨Z2166,Z5381,Z2166,Z2166⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6330 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4396 u112 112),Z7703,(R u68 Z590 68)⟩,⟨(R u32 Z1512 32),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R Z5504 u91 91) u120 120),(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨Z3425,Z6754,Z3425,Z3425⟩⟩,⟨⟨Z940,Z4702,Z940,Z940⟩,⟨Z1760,(R (R Z5134 u86 86) u120 120),Z1760,Z1760⟩,⟨(R u53 Z2726 53),(R Z5686 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3683,(R Z7030 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3975 u15 15) u78 78),Z7357,(R u68 Z174 68)⟩,⟨Z1178,(R (R Z4819 u78 78) u112 112),Z1178,Z1178⟩,⟨Z2009,(R Z5281 u120 120),Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R Z5871 u120 120),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4150 u86 86),Z7533,(R u65 Z415 65)⟩,⟨Z1367,(R (R Z4920 u15 15) u86 86),Z1367,Z1367⟩,⟨(R u111 Z2220 111),(R Z5408 u120 120),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6449,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z658,Z4518,(R Z7747 u64 64),Z658⟩,⟨(R u32 Z1554 32),(R Z5061 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2560,(R Z5538 u120 120),Z2560,Z2560⟩,⟨Z3505,Z6820,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R Z5159 u86 86),Z1816,Z1816⟩,⟨(R u117 Z2748 117),Z5719,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3729,Z7084,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,Z7178,(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R (R Z4767 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R (R Z5188 u86 86) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2807 53),(R Z5767 u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,(R (R Z4033 u78 78) u120 120),(R Z7424 u16 16),Z249⟩,⟨Z1235,(R Z4859 u78 78),Z1235,Z1235⟩,⟨(R Z2078 u112 112),(R (R Z5323 u91 91) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6078,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z488 u78 78),Z4250,(R Z7642 u64 64),(R Z488 u78 78)⟩,⟨Z1472,(R (R Z4965 u15 15) u91 91),Z1472,Z1472⟩,⟨Z2253,(R Z5455 u91 91),Z2253,Z2253⟩,⟨Z3325,Z6549,Z3325,Z3325⟩⟩,⟨⟨Z752,Z4586,(R Z7822 u64 64),Z752⟩,⟨(R u32 Z1611 32),(R (R Z5088 u86 86) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2645,(R Z5564 u109 109),Z2645,Z2645⟩,⟨Z3591,Z6930,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,Z7248,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z4787 u78 78),Z1098,Z1098⟩,⟨Z1924,(R Z5220 u91 91),Z1924,Z1924⟩,⟨(R Z2857 u120 120),(R (R Z5798 u112 112) u120 120),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z327,(R Z4068 u15 15),(R Z7448 u16 16),Z327⟩,⟨Z1310,(R (R Z4878 u78 78) u109 109),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R Z5356 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6286,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4334 u91 91),(R Z7677 u64 64),(R u4 Z555 4)⟩,⟨Z1500,(R (R Z5004 u15 15) u109 109),Z1500,Z1500⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5482 u91 91) u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3384,(R Z6671 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z885,(R (R Z4658 u112 112) u120 120),Z885,Z885⟩,⟨Z1712,(R (R Z5108 u86 86) u112 112),Z1712,Z1712⟩,⟨Z2695,(R Z5656 u112 112),Z2695,Z2695⟩,⟨Z3635,Z6980,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,(R Z7301 u16 16),(R u68 Z162 68)⟩,⟨Z1158,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1158,Z1158⟩,⟨(R u110 Z1970 110),(R Z5251 u112 112),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z2930 121),(R Z5837 u109 109),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4114 u15 15),Z7495,(R u68 Z371 68)⟩,⟨Z1336,(R (R Z4900 u78 78) u120 120),Z1336,Z1336⟩,⟨(R u110 Z2175 110),Z5388,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z3183 u46 46),Z6354,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z609,(R Z4407 u120 120),Z7718,Z609⟩,⟨(R u32 Z1516 32),(R (R Z5037 u15 15) u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5522,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3443,(R Z6779 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z956,(R Z4720 u120 120),Z956,Z956⟩,⟨Z1764,(R (R Z5140 u86 86) u109 109),Z1764,Z1764⟩,⟨(R u53 Z2732 53),(R Z5691 u112 112),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,Z7043,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z3988 u78 78),Z7383,(R u1 Z186 1)⟩,⟨Z1182,(R Z4825 u78 78),Z1182,Z1182⟩,⟨(R u111 Z2014 111),(R (R Z5288 u109 109) u120 120),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z5982,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4174 u86 86) u120 120),(R Z7566 u64 64),(R u65 Z424 65)⟩,⟨(R u60 Z1398 60),(R Z4927 u15 15),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2224,(R Z5419 u91 91),Z2224,Z2224⟩,⟨(R u111 Z3245 111),Z6462,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4530,(R Z7758 u64 64),(R (R Z676 u16 16) u46 46)⟩,⟨(R u32 Z1560 32),(R (R Z5065 u86 86) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2598,(R Z5543 u109 109),Z2598,Z2598⟩,⟨Z3531,Z6829,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R (R (R Z5165 u86 86) u109 109) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R (R Z5725 u109 109) u112 112),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3737,Z7108,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34047 ok34047)
