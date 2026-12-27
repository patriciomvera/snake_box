import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s35796 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473723) (lf 1153040262600785952) (lf 155653)) (node (lf 11068532859376786292772) (lf 136347495727132) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132458639373) (lf 9372063008604333998182) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 8117288045344570212364) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476787339) (lf 3457387) (lf 8117459206319666413624) (lf 11476787339)) (node (lf 132503030849709) (lf 138552156323916) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810649) (lf 1130491477735243802) (lf 1810649) (lf 1810649)) (node (lf 2023635) (lf 8191075022739054264334) (lf 2023635) (lf 2023635))) (node (node (lf 1482905) (lf 737285) (lf 140753058463824) (lf 1482905)) (node (lf 66524279119913) (lf 9371756733043346669614) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 1044959919126413348) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024123) (lf 8117396137233185439766) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 12080021532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 927853680135880780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 140752723623998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326217) (lf 1153030366593335322) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3162439) (lf 140748629082150) (lf 1597587)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784587) (lf 124803965648908) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175194343) (lf 1153018271025725452) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891648401546) (lf 3424633) (lf 990899682778251332) (lf 918828891648401546)) (node (lf 3959840787) (lf 139652339056726) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038389123694614) (lf 137999044706330) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980582645) (lf 140750105985038) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253527) (lf 17046683653) (lf 1253527) (lf 1253527)) (node (lf 11585104749883086422042) (lf 8855401021365870575662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587351) (lf 138001327194160) (lf 17114587351) (lf 17114587351)) (node (lf 139104127525053) (lf 140747555340310) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745419427) (lf 1135002771930857500) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 1144026463994675276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 124809065988176) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293463) (lf 8117315077937450762272) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3178841) (lf 140750106263600) (lf 335879)) (node (lf 91277957943850287122169894) (lf 131953073193006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770998051014) (lf 1022418280012775438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577312605488510795824) (lf 7305793435686459179020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 3441023) (lf 1044957171957956702) (lf 1140973581)) (node (lf 12416622771) (lf 136355548954736) (lf 12416622771) (lf 12416622771)) (node (lf 9076770979996205891734) (lf 1130504672277626912) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040055) (lf 8191345238716696985614) (lf 2040055) (lf 2040055))) (node (node (lf 12483518610) (lf 927853682484691020) (lf 12483518610) (lf 12483518610)) (node (lf 1135011022429913260) (lf 9298276001523035996206) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1153043565163249824) (lf 1022425979412856888) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 141304358887615) (lf 1153009475872096282) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342766245) (lf 927853678659469340) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1035941170838798414) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1044959922884509788) (lf 909355) (lf 909355)) (node (lf 3309861) (lf 855787294031331360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646737) (lf 3318163) (lf 8191345257408394657840) (lf 1646737)) (node (lf 8781505959783715618958) (lf 113262180548666) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1130491477466808342) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 5682272792713718054926) (lf 958515) (lf 958515))) (node (node (lf 792721505079378060) (lf 136347495137285) (lf 972886377069412422) (lf 792721505079378060)) (node (lf 16577405095) (lf 9371783753541599313964) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 1130531060557086752) (lf 16711885015) (lf 16711885015)) (node (lf 141303956299961) (lf 7969714098252183502870) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805772432) (lf 136347495645189) (lf 10805772432) (lf 10805772432)) (node (lf 4228259873) (lf 918836585276473402) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076771388835266596) (lf 15235252304) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249050865) (lf 1153022670011826202) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959775243) (lf 1144027563506122780) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 9298239994716249522262) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 8191029985643268849676) (lf 2056395) (lf 2056395)) (node (lf 3408175) (lf 8117450185926272122912) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8560289137286418513952) (lf 155659)) (node (lf 97318390292645) (lf 1135033558256893980) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1022395190134030348) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 846766899294666764) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 140749837041720) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 13825245262) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810629) (lf 1022413882771505178) (lf 1810629) (lf 1810629)) (node (lf 2056371) (lf 846767998940528654) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 1106020) (lf 1153043565162250332) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 8855274920576303972398) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846287601692) (lf 103365233893414) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 2072827) (lf 882808891124514838) (lf 2072827) (lf 2072827))) (node (node (lf 810742502202319010) (lf 14362001436) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953940559313576148996) (lf 9298086866831360507980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 1022438074846249028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260685) (lf 8117540254620284813338) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3342663) (lf 8117396151526836600880) (lf 565253)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 1022439170599796748) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 8117396131735627300876) (lf 17114718439) (lf 17114718439))) (node (node (lf 43433863553039) (lf 3187075) (lf 999907981544636486) (lf 43433863553039)) (node (lf 12148170899) (lf 16643981402) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1130524463084568602) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 8191237152325639897102) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319065) (lf 1035922479140667399) (lf 1319065) (lf 1319065)) (node (lf 103916399648923) (lf 1116988373153300526) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967087321) (lf 124806381568048) (lf 14967087321) (lf 14967087321)) (node (lf 9335178535360133824700) (lf 1153042460952985622) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486285992611741450374) (lf 98962086723612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 9372026965513663807564) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117024664621465800) (lf 138003608223824) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375389) (lf 8117360113933724549152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335889) (lf 3293529) (lf 8560145030894435418160) (lf 335889)) (node (lf 97318524477583) (lf 102266661453876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998018190) (lf 1022425976594284558) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303419347177) (lf 8191246158425383026700) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214731789) (lf 1105925) (lf 1153042463637340222) (lf 2214731789)) (node (lf 12685090997) (lf 139654620758136) (lf 12685090997) (lf 12685090997)) (node (lf 66526426882121) (lf 1022421579755667488) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 5903651740395191353366) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1035940073541779532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8486421107193269551156) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1130524465097834552) (lf 827491) (lf 827491)) (node (lf 9445881521099734106334) (lf 6789194537325686030362) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879653541) (lf 1035940071326973980) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1144027563506303054) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 140752723886174) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227943) (lf 972880884343177248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900812294652559494) (lf 3424613) (lf 1153049059767681072) (lf 900812294652559494)) (node (lf 3288719405) (lf 126456320278586) (lf 3288719405) (lf 3288719405)) (node (lf 6107586579) (lf 124807187447830) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 8191029986742780477454) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 11677319173) (lf 140750776565830) (lf 3422773267)) (node (lf 16577454247) (lf 9371873825534146887724) (lf 16577454247) (lf 16577454247)) (node (lf 2040025) (lf 1022413883442593828) (lf 2040025) (lf 2040025)) (node (lf 141303956283577) (lf 1153009475603660822) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11208532131) (lf 131950455947364) (lf 11208532131) (lf 11208532131)) (node (lf 175926021586976) (lf 9298122885732774887482) (lf 175926021586976) (lf 175926021586976)) (node (lf 108203214782563847118798886) (lf 124809335242844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195139) (lf 990895282450038810) (lf 3195139) (lf 3195139))) (node (node (lf 12550774955) (lf 1080981565829988380) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 139646433263706) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 846761401736445964) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 891800692518862880) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 1153018272636338212) (lf 548883)) (node (lf 103915460059277) (lf 1135043453861691420) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 1022405085738827788) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 8117315066942334484492) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 8191345261806441168952) (lf 81000833945388945089052676)) (node (lf 1080961229026328720) (lf 138552290541646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 103364428587034) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 846773496498749454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 16107044869) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280873) (lf 918829988206706734) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980353229) (lf 124805710479398) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 8191210135125922136086) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98967590600869) (lf 16107044892) (lf 98967590600869) (lf 98967590600869)) (node (lf 112163609419970) (lf 112156897656908) (lf 112163609419970) (lf 112163609419970)) (node (lf 66528037642341) (lf 140754334285892) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211535) (lf 8560280126788628873242) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3440975) (lf 855787295105073200) (lf 319495)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 1022399588314824718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 891816089708183564) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593105863934074886) (lf 3416479) (lf 127555966140496) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 16107044964) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 140752723329050) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 1153030365788028942) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1116988373153382446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967054497) (lf 1022439173015715888) (lf 14967054497) (lf 14967054497)) (node (lf 14093884496544902529118) (lf 6789122479731647971354) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825541159) (lf 1144013269854748700) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 963883576666538062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 1022438076188426328) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211553) (lf 846777895753285664) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3440987) (lf 8191237171017337569328) (lf 598057)) (node (lf 96218744414351) (lf 12080332852) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 1130524462279262222) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837160) (lf 8117540246923703418892) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5436088337) (lf 131950455947269) (lf 8560181070686570725444) (lf 5436088337)) (node (lf 16443154597) (lf 783720899202629676) (lf 16443154597) (lf 16443154597)) (node (lf 1549304248486510616) (lf 137999447359520) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66527500640313) (lf 7969687076654419230742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279072873855819802) (lf 963883579015348302) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 69823216705583) (lf 1116991671688183860) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 140752723574840) (lf 1892579) (lf 1892579)) (node (lf 9408965512754617893054) (lf 8191147086930162090010) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637815465) (lf 1144026463994478620) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1080981565830021206) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 6789041407241773760524) (lf 1941707) (lf 1941707)) (node (lf 3162411) (lf 140750106132512) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033271307) (lf 3359079) (lf 140750106329144) (lf 5033271307)) (node (lf 7583703087) (lf 139650460008506) (lf 7583703087) (lf 7583703087)) (node (lf 14430134467) (lf 1022435872735952918) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 8117261024846317568014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1728659) (lf 12482723845) (lf 1153049061244076102) (lf 1728659)) (node (lf 1107989974287270054) (lf 1144008871808630828) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711884953) (lf 1022424878559035428) (lf 16711884953) (lf 16711884953)) (node (lf 141303956054201) (lf 6789194535126662774806) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1135009369001066554) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 138003608993886) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 8117423161029972967450) (lf 3514795) (lf 3514795))) (node (node (lf 11745452171) (lf 6711623708) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 1144050653250650202) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 8191048000041778364428) (lf 7584194605) (lf 7584194605)) (node (lf 3178809) (lf 1153030366995988512) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 846773498109362214) (lf 1204363)) (node (lf 103915728511117) (lf 98967589650476) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464460) (lf 103363489062924) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 792710505600253964) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552835723) (lf 3424627) (lf 1044939579771912254) (lf 112711552835723)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1130511268944838682) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 1153022669206519822) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 16644104312) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 8486430111093989425198) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451407) (lf 140752723427366) (lf 69825364451407) (lf 69825364451407)) (node (lf 14020088513050675347548) (lf 8117459187627968741398) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144904496058220550) (lf 918828887084204060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687883331) (lf 1035940071327170636) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 1022439174492110918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162391) (lf 1153049058291286042) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3244369) (lf 972880885416919088) (lf 1368199)) (node (lf 34637904994343) (lf 117659421818926) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439694991) (lf 1130491476929937422) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695761) (lf 999902480765272076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 140751985410136) (lf 7600842263877932630150)) (node (lf 11363716797751741530148) (lf 131956831289446) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804116066455) (lf 1022408385615937568) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 140747018469390) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 1116991671687872517) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021045) (lf 9150620984139798331438) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248788641) (lf 103366441852984) (lf 17248788641) (lf 17248788641)) (node (lf 115457101795695841518534718) (lf 7969714100451206758426) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766629) (lf 102261292744732) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1080977167783510094) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 140752723837016) (lf 1007725) (lf 1007725)) (node (lf 3178789) (lf 8117396142730743578656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3195229) (lf 999895880608383024) (lf 1384583)) (node (lf 7010555477762724118670) (lf 136351522422836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 140754333843470) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153054011597586608) (lf 8560280119092047478796) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11879456911) (lf 113258757996572) (lf 140750642348100) (lf 11879456911)) (node (lf 12819308711) (lf 9371729710346070769708) (lf 12819308711) (lf 12819308711)) (node (lf 1777879) (lf 1130524463487221792) (lf 1777879) (lf 1777879)) (node (lf 13872496543862660726840) (lf 6493974572352735019030) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1318945) (lf 1080981567373705302) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1144013269855141940) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 124807724630084) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067257) (lf 828746999200677914) (lf 17249067257) (lf 17249067257))) (node (node (lf 3020251171) (lf 1035941170838618140) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 1135024762163855446) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 1152999579327774732) (lf 1958091) (lf 1958091)) (node (lf 3457325) (lf 1153025968949411872) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3309929) (lf 8560145035292481929272) (lf 10403029131)) (node (lf 7583703081) (lf 13691027532) (lf 7583703081) (lf 7583703081)) (node (lf 1777875) (lf 1044959918186889238) (lf 1777875) (lf 1777875)) (node (lf 2007251) (lf 846764700405596174) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 13825064965) (lf 1044956066809086032) (lf 12013756563)) (node (lf 1107989973884518550) (lf 9372026947921477763116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 104576584825608357357895706) (lf 1022438072698765348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812229816) (lf 1153018271696814102) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 55528894308389) (lf 1144050653250650119) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 9298239979323086733370) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 17181728956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211529) (lf 1153029267081691162) (lf 3211529) (lf 3211529))) (node (node (lf 26941055131685) (lf 138546787336220) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 1135033558256894052) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 6789122472035066576908) (lf 8389501005) (lf 8389501005)) (node (lf 3326265) (lf 1044923081460154400) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 8191345248612301635616) (lf 548869)) (node (lf 90673421184014633310388236) (lf 139646433263644) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947140) (lf 9372081023002843512934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 8191075021639542636556) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624270987) (lf 3539307) (lf 8191246182614638837816) (lf 13624270987)) (node (lf 132503030849705) (lf 139651667968076) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443449541) (lf 1022407285701640218) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 8560009904213916385294) (lf 2023603) (lf 2023603))) (node (node (lf 12080840850) (lf 737287) (lf 8191345279398627213400) (lf 12080840850)) (node (lf 8120639529) (lf 7896044228741662457902) (lf 8120639529) (lf 8120639529)) (node (lf 51133398229021) (lf 140752723410980) (lf 51133398229021) (lf 51133398229021)) (node (lf 1040507) (lf 8191183113528157863958) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044227608580) (lf 12482723868) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 8486430127586663841868) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1022425980218163268) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 990876586591518746) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873787397950750854) (lf 3227975) (lf 1153042462026727462) (lf 873787397950750854)) (node (lf 130303739076749) (lf 11543461932) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 1022435872064864268) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734831) (lf 846777894411108364) (lf 17114734831) (lf 17114734831))) (node (node (lf 112161729912970) (lf 3449251) (lf 999906882033008708) (lf 112161729912970)) (node (lf 1482931) (lf 819290) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 1022435873004388378) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040053) (lf 1153025967741452302) (lf 2040053) (lf 2040053))) (node (node (lf 10805780631) (lf 17046683655) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 9150548926545760272430) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114587343) (lf 1022421580829409328) (lf 17114587343) (lf 17114587343)) (node (lf 9445872513900345131228) (lf 8117540252421261557782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005338427555) (lf 837768490630152220) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 8855473095452583051340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404841) (lf 124809334456400) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326231) (lf 6789194540624220913696) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3211609) (lf 855780691592855600) (lf 598023)) (node (lf 91277957943850287122169870) (lf 136351119769646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999912930287337614) (lf 103363623280654) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312604388730732592) (lf 8191237151226128269324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731791) (lf 3473791) (lf 140752388063326) (lf 2214731791)) (node (lf 12685058227) (lf 138554572243056) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002144061472918) (lf 103364831240224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 1153042460416114702) (lf 17114783975) (lf 17114783975))) (node (node (lf 12483518602) (lf 112156897542149) (lf 12483518602) (lf 12483518602)) (node (lf 138551150198964) (lf 9372062977818008420398) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752388325536) (lf 124806918438968) (lf 140752388325536) (lf 140752388325536)) (node (lf 141304358756543) (lf 8117306067439661121562) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11879653543) (lf 963882476215304220) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1080977167783592014) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 140752723869788) (lf 811083) (lf 811083)) (node (lf 3326245) (lf 882808891795603488) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384601) (lf 3514795) (lf 8560280138883256778800) (lf 1384601)) (node (lf 8781505959233624260750) (lf 117660227125306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1022407285433204758) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 846759202847375374) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 136347495137287) (lf 990900775847329862) (lf 1204243)) (node (lf 16577405079) (lf 8855355984270085161004) (lf 16577405079) (lf 16577405079)) (node (lf 136903762043081) (lf 140752723378208) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 8117288050842128351254) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2617548835) (lf 126452897726564) (lf 2617548835) (lf 2617548835)) (node (lf 3825606689) (lf 9150503897146556252218) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 118759873077336) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 882808891392950298) (lf 17249018097) (lf 17249018097))) (node (node (lf 90067113590792198824411146) (lf 117653784674332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107553867) (lf 9372062999808240975958) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 1153003977374351372) (lf 2056363) (lf 2056363)) (node (lf 3457327) (lf 8191237162221244547104) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 1153049058693939232) (lf 286731)) (node (lf 103915728511147) (lf 1144040757645852700) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 1022399588180606988) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3441009) (lf 8117540271112959230008) (lf 1155085)) (node (lf 797232803100295312) (lf 126457662455886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 2007261) (lf 1130500273828397082) (lf 2007261) (lf 2007261)) (node (lf 1859795) (lf 7969741115451901263886) (lf 1859795) (lf 1859795))) (node (node (lf 1252047977019793414) (lf 15435874309) (lf 1153049062720471132) (lf 1252047977019793414)) (node (lf 16711622837) (lf 9150422825756193669166) (lf 16711622837) (lf 16711622837)) (node (lf 1810637) (lf 124807187578918) (lf 1810637) (lf 1810637)) (node (lf 2089211) (lf 990895282181603350) (lf 2089211) (lf 2089211))) (node (node (lf 94569275629730) (lf 737308) (lf 94569275629730) (lf 94569275629730)) (node (lf 11953940561512800755716) (lf 963882476483821644) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243913) (lf 1022439174357893188) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293453) (lf 8191327230915257237530) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3457357) (lf 8191183127821809025072) (lf 1105927)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534031) (lf 1044959917515800588) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040911055) (lf 8191183108030599725068) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 140750777450566) (lf 9961448974183116652550)) (node (lf 1532083) (lf 16912449626) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1022439171539320858) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 1153029266276384782) (lf 2007221) (lf 2007221))) (node (node (lf 1515673) (lf 1080958476085460999) (lf 1515673) (lf 1515673)) (node (lf 103916399583387) (lf 1144009971320176686) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248805085) (lf 1022435874480783408) (lf 17248805085) (lf 17248805085)) (node (lf 2089087) (lf 8560289131788860375062) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 98962757812252) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 9298276018015710412876) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621465768) (lf 127558583386192) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490077) (lf 8191147090228696973344) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598033) (lf 3342681) (lf 1153025970023153712) (lf 598033)) (node (lf 131403519221927) (lf 112162266251316) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 124804099866638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856689) (lf 990868890010124300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473613) (lf 113258757996549) (lf 891820483728162884) (lf 3288473613)) (node (lf 12416622757) (lf 139654889193596) (lf 12416622757) (lf 12416622757)) (node (lf 66526426882073) (lf 1022424878290599968) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023655) (lf 6493947550754970746902) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521691) (lf 1080976068271767557) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341807) (lf 8855364995867386429492) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 1022439173552586808) (lf 843875) (lf 843875)) (node (lf 9445881521099734106302) (lf 846773497304055834) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416524453) (lf 1080976068271767580) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9371981930616901648462) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 140754334498910) (lf 1958125) (lf 1958125)) (node (lf 3260711) (lf 990895282852692000) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3457381) (lf 855787295641944120) (lf 1138699)) (node (lf 62125695688749) (lf 131953878499386) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 1022424877619511318) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 1153003977508569102) (lf 811091) (lf 811091))) (node (node (lf 1237139) (lf 11677319175) (lf 8117540278809540624454) (lf 1237139)) (node (lf 16577454231) (lf 1080958476085837868) (lf 16577454231) (lf 16577454231)) (node (lf 1777817) (lf 1022418281489170468) (lf 1777817) (lf 1777817)) (node (lf 136905641238713) (lf 8117306065240637866006) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476967587) (lf 136347495727109) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969377509408) (lf 102261293006906) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108202919607636519910162470) (lf 138003474776156) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3227907) (lf 999902481704796186) (lf 3227907) (lf 3227907))) (node (node (lf 11611234443) (lf 1117010363385823260) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 1135033558256894042) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 693631313797922828) (lf 7584194661) (lf 7584194661)) (node (lf 3391797) (lf 7969885240535582031904) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 140750106165284) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 1144050653250650140) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097464516) (lf 1022407284762116108) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 6789194529629104635916) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 8560280143281303289912) (lf 81000834017446539126980612)) (node (lf 1080961229026295952) (lf 139651802185806) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587207) (lf 124807187480602) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 792711605111881742) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 8855355985369596788782) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 1022438072832983078) (lf 1826911) (lf 1826911)) (node (lf 1711436586065756268) (lf 8191237156723686408214) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1368103) (lf 16643981340) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1080976068271882316) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 124807857963078) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244303) (lf 1153042461221421082) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3457359) (lf 882808892869345328) (lf 581639)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1022401787338113038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 103363488907276) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198697611) (lf 3441021) (lf 17181409360) (lf 113811198697611)) (node (lf 12550824083) (lf 16643981412) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 140754333941786) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 990869989521752078) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139161) (lf 1116988373152940039) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1135002771931299886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248805025) (lf 1044959919931719728) (lf 17248805025) (lf 17248805025)) (node (lf 14093884496544902529086) (lf 846764701210902554) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046766631) (lf 918836583665713180) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 8855401038958056620110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621220008) (lf 1022439175700070488) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3244321) (lf 7305739403486046912544) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 1153029268558086192) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 12080414772) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434513) (lf 1022439170734014478) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587504) (lf 8191327223218675843084) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436219409) (lf 229381) (lf 990899676335702084) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 8855220876281263800364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 1022435873407041568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164312) (lf 8117261029244364079126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164982626875817996) (lf 117654455762951) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819325103) (lf 1144013269855060020) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 104466221916222) (lf 1859779) (lf 1859779)) (node (lf 141304359002361) (lf 8560081968405024210970) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1117010363385856086) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 846754804666581004) (lf 1941675) (lf 1941675)) (node (lf 3375405) (lf 855771895499833376) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812062219) (lf 3408231) (lf 855785089639366712) (lf 1812062219)) (node (lf 3288703017) (lf 113263388508236) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 1022438071759241238) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8191048001141289992206) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 12482723847) (lf 990910671452045392) (lf 10403111059)) (node (lf 1107989974287270038) (lf 8855473077860397006892) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52233044189211) (lf 1022425978070679588) (lf 52233044189211) (lf 52233044189211)) (node (lf 136904835801273) (lf 846773497035620374) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528357404707) (lf 1135033558256893959) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033746499) (lf 1144016568390025274) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 127555966140515) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 12550758563) (lf 126450683035676) (lf 12550758563) (lf 12550758563)) (node (lf 927853687049044106) (lf 1144052852273938522) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 8559982881516640485388) (lf 8389501029) (lf 8389501029)) (node (lf 3211577) (lf 972865486348484640) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1153018272770555942) (lf 1335435)) (node (lf 130304812916909) (lf 102266124582956) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062970472097415308) (lf 124807187365900) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735119) (lf 8117360102938608271372) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552868493) (lf 3252619) (lf 140750240579646) (lf 112711552868493)) (node (lf 3557187619) (lf 131955757547606) (lf 3557187619) (lf 3557187619)) (node (lf 65426915254295) (lf 1022425977399590938) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566565) (lf 855787292823371790) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 16912449541) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 963865983809404974) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 1022418282294476848) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304224719037) (lf 8191246163922941165590) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10847144907794593103878) (lf 1035922479140667420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1080976068271964236) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 1044959921408114758) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211543) (lf 846766900636844064) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3260753) (lf 990895283926433840) (lf 1630343)) (node (lf 26941189316623) (lf 11677679662) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 1022407284896333838) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 1044938477039058956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927837190414786694) (lf 3359103) (lf 999920076172542044) (lf 927837190414786694)) (node (lf 1387172460663054386) (lf 136354877866086) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9076798002144061571270) (lf 1022413883174158368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 8117540248023215046670) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738707979) (lf 1144013270459334708) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100906021037) (lf 9371981913024715604014) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248755873) (lf 124807187726392) (lf 17248755873) (lf 17248755873)) (node (lf 141304358953183) (lf 8117288053041151606810) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825606697) (lf 1116994970222805020) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1117005965339344974) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 140754334449752) (lf 893003) (lf 893003)) (node (lf 3195173) (lf 8191183119025716002848) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3244381) (lf 140749300170800) (lf 1646727)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540220432) (lf 1022401787874983958) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974965) (lf 1153042460281896972) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 117656804573212) (lf 8117540277710028996676) (lf 10805715085)) (node (lf 12819308695) (lf 8486313016404165951532) (lf 12819308695) (lf 12819308695)) (node (lf 14564384969) (lf 1022439171941974048) (lf 14564384969) (lf 14564384969)) (node (lf 13872496542763149099064) (lf 6789122477532624715798) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214830105) (lf 1117010364392734806) (lf 2214830105) (lf 2214830105)) (node (lf 139650796044462) (lf 9371981916323250487348) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 108864268427334) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067249) (lf 7969822186842263846938) (lf 17249067249) (lf 17249067249))) (node (node (lf 3959791659) (lf 1080977167783411740) (lf 3959791659) (lf 3959791659)) (node (lf 1044953874296258756) (lf 1144031961552814166) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958059) (lf 5682272791614206427148) (lf 1958059) (lf 1958059)) (node (lf 3506477) (lf 7305793446681575456800) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11476770955) (lf 3342697) (lf 1153025970560024632) (lf 11476770955)) (node (lf 7583703057) (lf 126457528238156) (lf 7583703057) (lf 7583703057)) (node (lf 1810643) (lf 140752723296278) (lf 1810643) (lf 1810643)) (node (lf 2007219) (lf 7305631307199385174030) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 13825064967) (lf 140752253059152) (lf 14161240211)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 1130524463755657252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9187586568371679461560) (lf 7305739397988488773654) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528894341157) (lf 1144050653854679160) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 9372026955618059157562) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 17181925564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227913) (lf 8117459189826991996954) (lf 3227913) (lf 3227913))) (node (node (lf 24741897609229) (lf 139646433181724) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1144040757645852772) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 846764700271378444) (lf 8389500973) (lf 8389500973)) (node (lf 3359035) (lf 140748226428960) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 8560280130087163756576) (lf 90119)) (node (lf 11068532859376786292748) (lf 1080990361923141660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114947084) (lf 9372081032898448162936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 8560009903114404757516) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476885643) (lf 3285391) (lf 972878680488017976) (lf 11476885643)) (node (lf 132503030849681) (lf 117661569302606) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777861) (lf 1130493676758532122) (lf 1777861) (lf 1777861)) (node (lf 2056419) (lf 1153009475066789902) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 1106010) (lf 1153042465382170712) (lf 1237015)) (node (lf 8120639513) (lf 837765194242801710) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 1022413883576811558) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007707) (lf 8560117995003019984918) (lf 1007707) (lf 1007707))) (node (node (lf 99517413499043) (lf 13690830876) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 8855365009061525962828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 124807723745348) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195149) (lf 999883785980477466) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3260743) (lf 846777896827027504) (lf 106501)) (node (lf 130304812884109) (lf 11543543852) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 1022438071088152588) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194319) (lf 7010591487311040937996) (lf 16175194319) (lf 16175194319))) (node (node (lf 112161729937549) (lf 3473785) (lf 140750643232836) (lf 112161729937549)) (node (lf 12550840499) (lf 15435874394) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1130522264061280282) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114357) (lf 7305793436785970806798) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 95664223240238) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699579599) (lf 1022424879364341808) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445872513900345131196) (lf 1153040261929697302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503515811) (lf 918833285130780700) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 9150621000632472748108) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 138003473989712) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162395) (lf 846773497706709024) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204805) (lf 3227993) (lf 8117423173124600873008) (lf 204805)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071970524325265550) (lf 124807187382286) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363561) (lf 1153029266142167052) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473615) (lf 3506559) (lf 140753059151976) (lf 3288473615)) (node (lf 12148170917) (lf 139654083887216) (lf 12148170917) (lf 12148170917)) (node (lf 9076798001593970114710) (lf 124807187529760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 1153043559927758862) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 112156897542151) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 9372080992216517935150) (lf 138551150198956) (lf 138551150198956)) (node (lf 140752388292768) (lf 1022435875017654328) (lf 140752388292768) (lf 140752388292768)) (node (lf 140204310257855) (lf 8117315074638915878938) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416524455) (lf 112156226453532) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1117005965339426894) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 140754334482524) (lf 811051) (lf 811051)) (node (lf 3162407) (lf 891816091050360864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646745) (lf 3375461) (lf 1153042462697816112) (lf 1646745)) (node (lf 1450033) (lf 12482986042) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1022418280549646358) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 7305586271203111387150) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 11543085061) (lf 999907975236288582) (lf 1812127763)) (node (lf 12013854871) (lf 9150503889449974857772) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043033) (lf 140754333990944) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283625) (lf 8191075027137100775446) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2886000675) (lf 131948912345093) (lf 2886000675) (lf 2886000675)) (node (lf 175926021652528) (lf 9150512904345811009594) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731273252903) (lf 124809066807384) (lf 57731273252903) (lf 57731273252903)) (node (lf 1157564759124410608) (lf 103364428431386) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11745468587) (lf 117654455762972) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 9372081014206750490710) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 6493947545257412608012) (lf 1663147) (lf 1663147)) (node (lf 3211569) (lf 8560172043696106668064) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 1153012775078117412) (lf 548875)) (node (lf 97318390292621) (lf 1117024657037197340) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1022401787203895308) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 8117306059743079727116) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217805837) (lf 3457393) (lf 8191327247407931654200) (lf 42334217805837)) (node (lf 1080961229026328744) (lf 131955220676686) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2007237) (lf 1022418280818081818) (lf 2007237) (lf 2007237)) (node (lf 1859763) (lf 1153012773601722382) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 15435874311) (lf 1153049062854688862) (lf 14429659287)) (node (lf 16711622825) (lf 9297996778346138517550) (lf 16711622825) (lf 16711622825)) (node (lf 2072797) (lf 1022424878693253158) (lf 2072797) (lf 2072797)) (node (lf 2056379) (lf 999902481436360726) (lf 2056379) (lf 2056379))) (node (node (lf 98967322140834) (lf 819228) (lf 98967322140834) (lf 98967322140834)) (node (lf 13758931139) (lf 8855401037858544992332) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243881) (lf 1044959921273897028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326221) (lf 1153040262198132762) (lf 3326221) (lf 3326221)))) (node (node (node (lf 122887) (lf 3490125) (lf 8560118009296671146032) (lf 122887)) (node (lf 8707709976289488486540) (lf 138550008840236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 140752723214348) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 1153022669072302092) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 120958896275536) (lf 9961593089371192508422)) (node (lf 1466531) (lf 17046683738) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1130525562596212762) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 7969885230639977381902) (lf 2023543) (lf 2023543))) (node (node (lf 1777817) (lf 1116987273641295877) (lf 1777817) (lf 1777817)) (node (lf 9224227824150620029098) (lf 1035923578652753966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967087265) (lf 1022438073504071728) (lf 14967087265) (lf 14967087265)) (node (lf 69826975227999) (lf 1153043560464629782) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2751782949) (lf 1035926877187244060) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 9372081008709192351820) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 17181728848) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522845) (lf 8560081971703559094304) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335897) (lf 3359067) (lf 882802289357127728) (lf 335897)) (node (lf 105015240155279) (lf 113261777895476) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 1022435872199081998) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347121) (lf 999876089399083020) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957261) (lf 9060515845) (lf 8117459212916736180292) (lf 5435957261)) (node (lf 16443187381) (lf 6641611587432091074604) (lf 16443187381) (lf 16443187381)) (node (lf 1549304248486510664) (lf 1022425977802244128) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2023639) (lf 846761402407534614) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 1080976068271767559) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 9298086853637220974644) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 1130525564609478712) (lf 811075) (lf 811075)) (node (lf 9445881521099733975230) (lf 7010555466210603302938) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637749925) (lf 1117004865827602460) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 9372062995410194464846) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 140753059471464) (lf 1941731) (lf 1941731)) (node (lf 3309863) (lf 999902482107449376) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006739467) (lf 3506533) (lf 990895284463304760) (lf 1006739467)) (node (lf 3288719401) (lf 136351925076026) (lf 3288719401) (lf 3288719401)) (node (lf 1728707) (lf 1022425977131155478) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 6789095451536813932558) (lf 811059) (lf 811059))) (node (node (lf 1269907) (lf 11678048302) (lf 8191345269503022563398) (lf 1269907)) (node (lf 16577257623) (lf 1144008871808548908) (lf 16577257623) (lf 16577257623)) (node (lf 16711885001) (lf 103365099675684) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 8191093041535610290198) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11476983971) (lf 136347495727111) (lf 11476983971) (lf 11476983971)) (node (lf 175925618933792) (lf 1144016568389943354) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563297027211302) (lf 122058407960670) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293443) (lf 1044938477978583066) (lf 3293443) (lf 3293443))) (node (node (lf 11745452195) (lf 1135024762163740700) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 1135039055815114842) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 7969687071156861091852) (lf 8389533805) (lf 8389533805)) (node (lf 3424565) (lf 8117459193125526880288) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1153042461892509732) (lf 1138823)) (node (lf 97318390243469) (lf 1144052852273938460) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 1022413881831981068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735143) (lf 846773496364531724) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136398098436) (lf 3359091) (lf 1153042463234687032) (lf 81000834017453136398098436)) (node (lf 1080961228892078224) (lf 14362034262) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 138001327013914) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 1153018271159943182) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 16107233392) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 7896134300734210031662) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938767) (lf 1130524463889874982) (lf 52232909938767) (lf 52232909938767)) (node (lf 1711436586065756252) (lf 1153029266813255702) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10846892702916925472774) (lf 16912449564) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630151028807) (lf 1117004865827717196) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 1022435875957178438) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260687) (lf 8560289133987883630618) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3178833) (lf 891816092124102704) (lf 1171591)) (node (lf 34637904994347) (lf 112161863598126) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439695047) (lf 1130488178395004942) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 972880883000999948) (lf 1974385) (lf 1974385))) (node (node (lf 783705509597364358) (lf 3473789) (lf 990910677894529112) (lf 783705509597364358)) (node (lf 1482805) (lf 16912449636) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1022407286104293408) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 999877188910710798) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1144009971320258606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248788697) (lf 140752723509296) (lf 17248788697) (lf 17248788697)) (node (lf 14093884496544902398014) (lf 7231844337501482516506) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288670245) (lf 963872580610506780) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 9150548944137946316878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 1130525566756962392) (lf 909421) (lf 909421)) (node (lf 3277089) (lf 828750297735561248) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3490139) (lf 1153030368069730352) (lf 1187975)) (node (lf 105015105872015) (lf 126455917625396) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 1044959917650018318) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837104) (lf 1153040261258608652) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9731956877) (lf 229383) (lf 999906875724660804) (lf 9731956877)) (node (lf 12819308723) (lf 9150368781461153497132) (lf 12819308723) (lf 12819308723)) (node (lf 12691900403601495359512) (lf 1130522264463933472) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 8191048005539336503318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1279072873654468620) (lf 117656804687958) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325179) (lf 1080962874132430900) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 124807321976894) (lf 1859747) (lf 1859747)) (node (lf 17249067261) (lf 1153018271965249562) (lf 17249067261) (lf 17249067261))) (node (node (lf 1400875) (lf 113255738097692) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1135024762163773526) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 639588118269378572) (lf 1958115) (lf 1958115)) (node (lf 3391789) (lf 8117423164328507850784) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033287691) (lf 3424615) (lf 8117423177522647384120) (lf 5033287691)) (node (lf 62125695672361) (lf 117661435084876) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832836819) (lf 1022439171270885398) (lf 14832836819) (lf 14832836819)) (node (lf 2056437) (lf 1153006176531857422) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 12483354682) (lf 140751984590928) (lf 12013723795)) (node (lf 1107986675349635222) (lf 9150620983040286703660) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825608357357961290) (lf 124805576261668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812360920) (lf 8117360108436166410262) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 55528894275619) (lf 1144040758250029158) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570617411) (lf 9150620990736868098106) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288167) (lf 127558584074344) (lf 135805324288167) (lf 135805324288167)) (node (lf 3383707) (lf 8560145018799807512602) (lf 3383707) (lf 3383707))) (node (node (lf 12550758539) (lf 131948912263196) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1080990361923141732) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1153006176397639692) (lf 7315693645) (lf 7315693645)) (node (lf 3277113) (lf 990879885126402080) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 855787294433984550) (lf 1597579)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1022424876948422668) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 8191147079233580695564) (lf 8523735087) (lf 8523735087))) (node (node (lf 94567664820362) (lf 3375481) (lf 107764756643908) (lf 94567664820362)) (node (lf 3557187603) (lf 136353804124246) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1130512368456482842) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 990895281644732430) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 16912449543) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 963865984480493614) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576329145188302926) (lf 103365904982064) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 141304224653501) (lf 990874387568263190) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745435815) (lf 1144008871808172060) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 1117004865827799116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 140752723689542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227927) (lf 7231862355198526914592) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3342673) (lf 999902483181191216) (lf 139271)) (node (lf 34637904994319) (lf 11677761582) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1022408384407977998) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 140750105968652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927837190347636870) (lf 3383707) (lf 1044956072446328924) (lf 927837190347636870)) (node (lf 1387172460663054372) (lf 138553901154406) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 8191327264458147414166) (lf 1130500274231050272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8191327224318187470862) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404368996933625331722) (lf 1116994970222804997) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 139100905971885) (lf 9298239972726016966702) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752388325592) (lf 1022421581366280248) (lf 140752388325592) (lf 140752388325592)) (node (lf 141304358953151) (lf 8191075029336124031002) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7046832169) (lf 1135009369000722460) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1135020364117262414) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1022439175968505948) (lf 892971) (lf 892971)) (node (lf 3227941) (lf 8560118000500578123808) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3277149) (lf 8117540266714912718896) (lf 1253521)) (node (lf 8781442908838841073806) (lf 139650057355316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540187664) (lf 1130488178931875862) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958563) (lf 1153043559793541132) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 6711115781) (lf 8191345268403510935620) (lf 11879456909)) (node (lf 16577454265) (lf 8855247897879028072492) (lf 16577454265) (lf 16577454265)) (node (lf 16711885015) (lf 1130525562998865952) (lf 16711885015) (lf 16711885015)) (node (lf 141303956300009) (lf 846764700942467094) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214830097) (lf 6711623685) (lf 2214830097) (lf 2214830097)) (node (lf 4228325425) (lf 9372062981116543303732) (lf 4228325425) (lf 4228325425)) (node (lf 107598382910851810972958756) (lf 124807858847814) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304224751857) (lf 8117396139432208695322) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 3959808043) (lf 1117005965339246620) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 8855473100950141190230) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 846759202713157644) (lf 1859787) (lf 1859787)) (node (lf 3522861) (lf 882793493264105504) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13624254603) (lf 3359083) (lf 8117450199120411656248) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 131955086458956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728709) (lf 140754333909014) (lf 1728709) (lf 1728709)) (node (lf 2056439) (lf 720654011073822734) (lf 2056439) (lf 2056439))) (node (node (lf 1253523) (lf 13825531982) (lf 1044957166320730192) (lf 1253523)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825607806998102042) (lf 1022439172210409508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302006923448) (lf 828744800177422358) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88253503491431971867082756) (lf 11543085084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9372080998813587701818) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1130524465500487742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260681) (lf 8191246166121964421146) (lf 3260681) (lf 3260681))) (node (node (lf 26941055082509) (lf 126450683117596) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625501773) (lf 1144050653250650212) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315497005) (lf 720652911562194956) (lf 7315497005) (lf 7315497005)) (node (lf 3391803) (lf 8117540257918819696672) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1153042461624074272) (lf 548871)) (node (lf 11068532859376786243596) (lf 1117019159478976540) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 16845865059) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 1153009474932572172) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 3375473) (lf 990893079265935416) (lf 13624369291)) (node (lf 132503030833321) (lf 13825163342) (lf 132503030833321) (lf 132503030833321)) (node (lf 2007257) (lf 1130494776270176282) (lf 2007257) (lf 2007257)) (node (lf 2056403) (lf 1153011674090078222) (lf 2056403) (lf 2056403))) (node (node (lf 1252013892092182534) (lf 819205) (lf 1153043564893814872) (lf 1252013892092182534)) (node (lf 11511308765289616048152) (lf 837765194913890350) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 1022418281623388198) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007675) (lf 1153022669743390742) (lf 1007675) (lf 1007675))) (node (node (lf 99517413531813) (lf 13825064988) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 9150512914241415659596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 1022435875822960708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244301) (lf 140747823775770) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3293511) (lf 828759093828583472) (lf 303109)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1130524462145044492) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 828739302619283468) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3539321) (lf 990900782289879110) (lf 1171471)) (node (lf 12148170915) (lf 16107044954) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022438072027676698) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072821) (lf 882783597659455502) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 918828887084204039) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 1080959575597465646) (lf 105016045559963) (lf 105016045559963)) (node (lf 139652943757518) (lf 1022425978875985968) (lf 139652943757518) (lf 139652943757518)) (node (lf 9445872513900345000124) (lf 8191345243114743496726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503581351) (lf 963869282075574300) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 9298194953222417596492) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 124809468690512) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244315) (lf 792721500716531744) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204817) (lf 3277145) (lf 8191210149419573297200) (lf 204817)) (node (lf 105015240155303) (lf 139649654702126) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770998050958) (lf 1022424877082640398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303419363505) (lf 8117459182130410602508) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5435957263) (lf 3539327) (lf 8117540274411494113342) (lf 5435957263)) (node (lf 103916265447589) (lf 138555109113976) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 138001327063072) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 1153049057485979662) (lf 2089207) (lf 2089207))) (node (node (lf 102264984453258) (lf 112159246549068) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150149804) (lf 918833286741590068) (lf 138551150149804) (lf 138551150149804)) (node (lf 140752254075040) (lf 1022438074040942648) (lf 140752254075040) (lf 140752254075040)) (node (lf 140203773386943) (lf 1153012774407028762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15637749927) (lf 112156897542172) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1135020364117344334) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 1044959923018727518) (lf 614443) (lf 614443)) (node (lf 3211559) (lf 103364831084576) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646761) (lf 3391845) (lf 1153043562209460272) (lf 1646761)) (node (lf 26941189365801) (lf 12483067962) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586627) (lf 103364160151574) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 8117243010447808053262) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 11543830572) (lf 1044943972181082182) (lf 5570224147)) (node (lf 12819161239) (lf 9371864818334892130348) (lf 12819161239) (lf 12819161239)) (node (lf 1777865) (lf 1022408385884373028) (lf 1777865) (lf 1777865)) (node (lf 141303956283609) (lf 8560009908611962896406) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422871587) (lf 131948912345095) (lf 3422871587) (lf 3422871587)) (node (lf 175926021652512) (lf 9298086856935755857978) (lf 175926021652512) (lf 175926021652512)) (node (lf 108203214782563847118798918) (lf 120958896332892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162371) (lf 972880883940524058) (lf 3162371) (lf 3162371))) (node (node (lf 11611234467) (lf 1035945568885194780) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 138546787418202) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 6789095450437302304780) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309873) (lf 1153029267484344352) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 846773497975144484) (lf 286739)) (node (lf 103915460059301) (lf 1144046255204073500) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1130488178260787212) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 8191093036038052151308) (lf 8523751535) (lf 8523751535))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 1153040264211398712) (lf 80999653353768227677749252)) (node (lf 8855234388183685070992) (lf 136353267253326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854691524) (lf 1130504671874973722) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1728691) (lf 6789194530728616263694) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 15436144742) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 9371783754641110941742) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1022425978204897318) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 140750106050582) (lf 2072701) (lf 2072701))) (node (node (lf 98967590576290) (lf 15435874332) (lf 98967590576290) (lf 98967590576290)) (node (lf 13758963909) (lf 9298122895628379537484) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 140752723673156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162383) (lf 8191345245313766752282) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3408207) (lf 1153022671488221232) (lf 188423)) (node (lf 8707709974640019669132) (lf 139649520484396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 140754333827084) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 882808890453426188) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 122058407919696) (lf 81605370723237347941498886)) (node (lf 1466515) (lf 15435874404) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 1044959918455324698) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 8117459183229922230286) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458905) (lf 1144008871808172039) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1080959575597547566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248805081) (lf 1130524464560963632) (lf 17248805081) (lf 17248805081)) (node (lf 69826975096895) (lf 6493974574551758274586) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288670247) (lf 1080962874132037660) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 963883575995449422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 17181925456) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178785) (lf 1153018272367902752) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3391835) (lf 8117450194722365145136) (lf 598041)) (node (lf 131403519221903) (lf 117659824472116) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 1022438071222370318) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314353) (lf 140746884251660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288604689) (lf 126452897726469) (lf 8191246189211708604484) (lf 3288604689)) (node (lf 12685058213) (lf 7895990184446622285868) (lf 12685058213) (lf 12685058213)) (node (lf 1549287205854838808) (lf 124805307826208) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2039929) (lf 693636811356061718) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 1117004866834595916) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 9150548929844295155764) (lf 8523341871) (lf 8523341871)) (node (lf 811043) (lf 1044959920468590648) (lf 811043) (lf 811043)) (node (lf 9445881521099197104318) (lf 8117360110635189665818) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416589993) (lf 1135019264605519900) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 9372081009808703979598) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 5903597691702104670220) (lf 2056429) (lf 2056429)) (node (lf 3326247) (lf 1044938478381236256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1812045835) (lf 3539301) (lf 1044938479991849016) (lf 1812045835)) (node (lf 3288719377) (lf 138550948364346) (lf 3288719377) (lf 3288719377)) (node (lf 1728659) (lf 124804636737558) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 846761401870663694) (lf 679987) (lf 679987))) (node (node (lf 1466515) (lf 12080021509) (lf 1153043563685855302) (lf 1466515)) (node (lf 855785096216887446) (lf 1080958476085919788) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711884953) (lf 124807187562532) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185273) (lf 8191102048734865047574) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8338730055520019054755) (lf 139647037456484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1116994970223149114) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 124809469460574) (lf 131407277777095) (lf 131407277777095)) (node (lf 3416479) (lf 140750106083354) (lf 3416479) (lf 3416479))) (node (node (lf 12550791339) (lf 1144031961552699420) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 1135043453861691482) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 8117261023746805940236) (lf 7584194637) (lf 7584194637)) (node (lf 3473717) (lf 8191246169420499304480) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1153043561404153892) (lf 1204359)) (node (lf 130304007577765) (lf 95669054717996) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 1022418279878557708) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787531) (lf 3391859) (lf 1153043562746331192) (lf 112709673787531)) (node (lf 1466419) (lf 14362116182) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022424877887946778) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131109) (lf 8117396132835138928654) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 16643981317) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 927837186790375470) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1044959919260631078) (lf 69825364451415) (lf 69825364451415)) (node (lf 1711436586065690716) (lf 891795194960723990) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88859811084653856798556166) (lf 17046683676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990211) (lf 1144026463994593356) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500738633) (lf 1022438074980466758) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326223) (lf 1153043560733065242) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3211601) (lf 103365904826416) (lf 1237127)) (node (lf 26941189349391) (lf 113261375242286) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 1022405085873045518) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 990895281510514700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927820697673220230) (lf 3506557) (lf 999917877149286488) (lf 927820697673220230)) (node (lf 31339638579237) (lf 17046683748) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 1130493677161185312) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 1044913185855504398) (lf 8523800663) (lf 8523800663))) (node (node (lf 50029725442059) (lf 1080962874132037637) (lf 50029725442059) (lf 50029725442059)) (node (lf 103916399665325) (lf 8855473078959908634670) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836769) (lf 140754334122032) (lf 14832836769) (lf 14832836769)) (node (lf 14093884496544365527102) (lf 720660608143589402) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825541157) (lf 102260621656092) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 9298122896727891165262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 1044959922616074328) (lf 893027) (lf 893027)) (node (lf 3326241) (lf 7969822190140798730272) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1253511) (lf 3539291) (lf 990888681219424304) (lf 1253511)) (node (lf 131403384938639) (lf 131953475846196) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540220488) (lf 140752723230734) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153054011731804336) (lf 8191345237617185357836) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805715087) (lf 1105948) (lf 1044942872669454404) (lf 10805715087)) (node (lf 12416606359) (lf 9297942734051098345516) (lf 12416606359) (lf 12416606359)) (node (lf 1549304248486395928) (lf 1022438072430329888) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496543863466033208) (lf 1153006177068728342) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1279072873855819788) (lf 1035945571099918422) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 140200551866543) (lf 1116991671688265780) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 107764756799556) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358969585) (lf 7010591495007622332442) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 3154485291) (lf 113256409186332) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1035945568885309526) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 8190993956846249820172) (lf 2056431) (lf 2056431)) (node (lf 3440941) (lf 8191210140623480274976) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597722763) (lf 3457383) (lf 8191210153817619808312) (lf 9597722763)) (node (lf 7583703085) (lf 13690945612) (lf 7583703085) (lf 7583703085)) (node (lf 14564352197) (lf 1130525562327777302) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 6493974567954688507918) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 13691314252) (lf 999920069864292432) (lf 14161207443)) (node (lf 1107989974287171734) (lf 9371981911925203976236) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825608357357961242) (lf 1022435873675477028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 8191147084731138834454) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528357437477) (lf 1144050653250650117) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 9150666026733141884986) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 17181409379) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 8117450182627737239578) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 136347495645212) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1117019159478976612) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 6493974566855176880140) (lf 7315693613) (lf 7315693613)) (node (lf 3309881) (lf 999887084515360800) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 140750106181670) (lf 1335443)) (node (lf 103915460010125) (lf 113261241024556) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 1022425976460066828) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 8560081960708442816524) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159850864778) (lf 3408249) (lf 972885284268736580) (lf 112159850864778)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 124804905173018) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 1044938477173276686) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 16912539772) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957843482) (lf 8486466139891008454702) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967038159) (lf 124807187660848) (lf 14967038159) (lf 14967038159)) (node (lf 141304224522429) (lf 999881586957221910) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503532199) (lf 927837185984806940) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1135019264605716556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 140754334302278) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277079) (lf 8117306070738196004896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3424599) (lf 1044938479454978096) (lf 204807)) (node (lf 34637770711055) (lf 126455514972206) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 1022413881966198798) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 8117423153333391573004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 3408255) (lf 140752253845596) (lf 1187857)) (node (lf 103916265447603) (lf 139653412798566) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 1022418281220735008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1153040261392826382) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403070090) (lf 1116994970222804999) (lf 10403070090) (lf 10403070090)) (node (lf 103916332548268) (lf 9372026949020989390894) (lf 103916332548268) (lf 103916332548268)) (node (lf 122060556402848) (lf 1022424879901212728) (lf 122060556402848) (lf 122060556402848)) (node (lf 141304358887647) (lf 8560009910810986151962) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7046897705) (lf 1144016568389681180) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1144027563506221134) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1130525567025397852) (lf 909387) (lf 909387)) (node (lf 3260709) (lf 1153022670414479392) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384593) (lf 3277151) (lf 1153040263674527792) (lf 1384593)) (node (lf 8781505959783715651726) (lf 112162668904506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226405969936) (lf 1022405086409916438) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 1153049057351761932) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 131948911755269) (lf 1153042464039993412) (lf 11879587985)) (node (lf 12416508055) (lf 9371756731943835041836) (lf 12416508055) (lf 12416508055)) (node (lf 14564384921) (lf 1044959918857977888) (lf 14564384921) (lf 14564384921)) (node (lf 141303956299993) (lf 720658409120333846) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1297054836503805968) (lf 131948912263173) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4228325409) (lf 9372080995515052818484) (lf 4228325409) (lf 4228325409)) (node (lf 107598678058756990325784612) (lf 12617277520) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 17249050873) (lf 8191183115727181119514) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959775267) (lf 1135020364117164060) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 9150621006130030886998) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 8117243009348296425484) (lf 1859755) (lf 1859755)) (node (lf 3359023) (lf 7969876233336327274528) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403045515) (lf 3391851) (lf 7969885253729721565240) (lf 10403045515)) (node (lf 97318524526761) (lf 136353133035596) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836805) (lf 1022405086678351898) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 8117288046444081840142) (lf 2023651) (lf 2023651))) (node (node (lf 1482899) (lf 14362402902) (lf 140752387293264) (lf 1482899)) (node (lf 8120639541) (lf 810743596478529582) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 1130525563267301412) (lf 1810525) (lf 1810525)) (node (lf 9445854496202495295672) (lf 7969822184643240591382) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88255274378863047984037892) (lf 11677319196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 927853679464792140) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1044959920871243838) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293449) (lf 8560181047596826542106) (lf 3293449) (lf 3293449))) (node (node (lf 11068262641749675245580) (lf 131948912345116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132727140365) (lf 1144052852273938532) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980517101) (lf 7969714092754625363980) (lf 16980517101) (lf 16980517101)) (node (lf 3440955) (lf 8560262115688654241824) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p35796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca5ead28524b22f52942c5170a362ef2941c8ab0f094a06098927f81be01a293ec34905e149ee01b803905e949e62eb92778b4a194293ac4ef0df12ec628b8519176149ce3dd8778a33f014c8cf8846a4e30b241a1526f8a161062936c05308be499e933877aa4d70f2408e84d708be49a64229267913620e2932c28900d11df6029877d110a498e42384d6a4c3175c32847bd91361ef292fc96f00d1497688e8364a4b704cc034414389ba12fa0a0c1430032050292cc519176d495e10c8344a4ab0a04313825ea49b0c7c92684fca4a70be417880f3024a0442928c37d06ee123a927c5fb0e2d4936402881310ad492e38586c30c521d2a8d6c709235920fe451883ea2ab1c1c09c850322a94926409880490ef223c43b524784d2090a45dc8bb0ff61cce38187330cd20c6a922d14d1159490e31f826504b546d62a591b4a4831ad430a8730a47f069c12e523d81b202da91dc39b0acd476e8ab91daa473161431f52378b5648d60e78314a46712d417c523184d20da2917c3e9082548b61eb80688f4b22a43d2522ba33e014a3fbc8610fed48a626c915a8e9f1c341ab874ea44f15dc2d752258c021942426c60f1099488e3ba8730a443183c39848819102172290fc6230e9148763628748a4370e6c87748af8e021adc39a476f8ede22ba8d7c44f0c811dd62828705117622fc3ba876f115a213c8d785bb0e2d48660a58368a3931c141f085f92391485e0f785e6909b1c148ab884d23b5456e23584be909b213439887750cb6456a90ac8bd1099476e38284f909ee16fc8ed47378e061cda909c3ad222948461b4920f915e22c440551578e0222ec45f87750ede22b44279156a2671c348995127869e449a906c46d08de008a905d1a70fbd0a460e8828a851b0a4402f828ca4131c341aa9110a40f1c341aa8750a40b136425e52038c060d1a261c6cd05f112f626186810979480631285e6a3ff0fc41f780228e231c0c38891fda37e47ee38186b50c2a1cca2b6c54b0ad947e62a8862b075a1b242c051f787d2472a8fac3590e9547ce2a88555035121f63ba887d0b9147c638c917f8b9222b445e887c90ab180c8bf8229050206a23b8c77110a947be2fc850123db146438191eb0e2222b43ba884d117645128f5c51907c6186c381865b0cbe1cc48a584f4a3d322c442751e787da0fac011514ba296213a8f2c021027d0dfe043837f01f6008a8f1c2470525478613b863ea3bf16142b451dda37623028edc6670e6147662a985550045475e35b851b0e6120ae447882aa3ab17c422783df011a10128e9c63f23a322bc4588888a39f446c44351cd88d613028e5c60922f1472645f876f109e22ec3ba88ad0a021c4432f84f4a38f183c8e2c7030e65470e13b8640a38307bc12f51bfa34e22ea8dec775115a1c4a8d8c703236146ee4518874a373077412051b783ae09ac120487f90fe17228dac39b0ad946ce06e8292a363075c1a782690e72469412051af8e0a141427a865f0e291cc63818730a35b14343538722a35707741388240a35321348d3c8bd11591f8e44787e2a34b1f8c44788c2a34702f405d801900ba04428d0d1950205467e442877ca33b0abc34880f705e515c61bb83b0849700e42b8824b0351466e0e081690319466610c809ca32f22ac3d8519581e203bc3485193854a0cb28c8c6cd0221463e31380a5013a180403e81f10bcd463615182f2a3170a8c1578102a22b1b2c88a51898a6619527f5cfe91fd60ef47f95187a30e3e8c0df8faca30f06ec0de8fbc9fff461c7ff83cb1fe5461e1e683c91ff13fa61df83c91fd1461609580688af315442bc85e6a30705a40c5518180760dec1f483aea2ff070c0e082289fcb45fc7f283c31ff13f6e7ed83bd07763f727edcfe907863f6a8bfc3cb078e3f728bdd17b22fa0ecc1bb8412a2fb0f3c209517b886a444a8bcc70d03d2179a8bbc62b07d2179a8bac039038a01a28b9c0ed020545c6076916f8256040a256c4b3095a1a428b6c12f02c145ae01d83d300d145a6805863b1ff5459e10c8294a2cb03ec09f51638aa21c2c3618690a2c303b41658102a2bf036c0b047bb91561eea713c0db1c4d20864548820a2bb1c048ac84f9063a2134330877522b722b438c51598e021fec40187750ee222b442a915789ee13e432f85bb0e314556190866f09f5454e06e809ea2a316dc38c914f915a1dd43fd88950636171433845b78b6e16f4338831b1132228c3ff44e38d7e138c25d514d917a1fea8a5c76f117d44c62a4869f0bee44c28a4c6cd0d21451e1328204a28b1c0c30d83e30e62199c27a514383b60c7a408c8c706d21dce3b98810a2830aac348513f8e2e16f418d513d8d3a17ec389513b8e1a0aac19651398e061cd439b865b0b6a1c4a896c31d0cc244b289bc8bf0ffb22c43fe513585320c6a899c2ab03de0cb2898c17b0ac144be17f8366a25b0c7c2de8712a2571c0c426884f0eea1dbc45688bf0e2216d439851298f1e22a441a51278e061cd445f876f109e0f842fe91270cd613d2893c7030c3a075c39991258b9222fc43fc8b110fd448e34a85f90e25448634c82ff0dad447e134861d069e0d94399911d9012446e45e88baa2331a9c3945117811a054a88ac5510c5a069c2c0511386f60eda888c6c70ea1443e3068611178116ae02e8063052916a62d480670b55) (ReplayFast.packedGroup 6 0x22a62a592dc91471c2c8fa48a18e1a4aa244dc707226922562a58c7c848f00e4123488f839e465a446c703234d2216383914291071c0492748818c2646da43dc037234521e6095916090e301e48b2486781ba459a2b5c54b0ad50c7e383831e8ab315242ac45678a96159a0bfc02702fd0606013818082fb009c0be438780520e1a1c2c02907090e26014838881270094049408f804a023a048c025012102560128094821300bc084410b805e042a083c02f020d02ae01680aa815f00b405740b1805a02c20cbc031032d06660188198832b00c40ca419b8062066a1c5c0290715060e0138182873f00cc1cf43a180660e821cec03307390e8e01983a28e6b1c0c39a45698a9615a23eac8b10fa9218e45888668ce322f4338483b917a21c240dc88510351f2e44287ca8f7f22143df4789910a1e223cac8850f292096442883a90472214412476b91361daa40cc89b10311f2644d87c88f3b226c3ce48139136208a3eec8130fb91eb640987ac905b218c41647ab90c61eaa434c88f11012186447888c90b3228c45047ed91461fb240fc8a310d1201e403881e9097201c43d483d900e212a414c8071079205e40388288fcf218443c47d190c21f9a3e6c8610f991f0643087c08ed322ac3b447c5915621623c0c8ab102d078e45481e28ecf22a43b3477f91521f12338c8950ce1172644185c883c71f440f140538f02014a3bcc77f00a51dde3bc80528edb1ddc02940138eda004a3b5c76b00251da63b48012a3bf18342a591de909f22c442784fc86371c1c18d431d8e0e0c72190c70706411c6638087188e2f1c0438b51238e02448a39cc7030e7113e638284f889fb1c1427e44f58e0a13d227bc70509ed13ee38284fa8ab715242ad455f8a92157a2aec5490ab915862a48560a5b700d496d52cd8c064b32952c70b254948f601a923ca547154495152ef8c024ae2278c70909e149560f29254a43f1c2c90f474f8c621d3a90ec70b2439464601b91908497070c125519981ba466288cc709223115c601d8570a3af186c8eb51938e1a464a8c1c1c1230506a601c81a8876700ec1d943b780760eda1d8c03b07610ebe01d83ae876b00ec1da51138076444a3a6c70b0e991d2e385874a8e931c2c3a447518e161d42888c70b22210cd638683348e4f1c24393416f8aaa05ba1c0c553070102e601a80b8817b00d405e45818aa21602088c037022102ee01a80ba816b00d405a40b7806a02da2bfc5510afd15f62a8857c865b1c34196432f8e1a0cba198c70d06610cce3868332a27b1c0489e47298e121ca2392c7090e491c8e3848722a5a71c0496951f3807247ca3b3c76700254bb61de8844a5d702d404092e98106179a973c3b30aa60df434852e58bbe07d40f9869125c711c42398022a5c3177c2ee808923b14b7e7e8907106c6410296ec6150ad14b6e04180b6a5b307bc1a9825ea5af00d401c825ca5ab17dc0bd8200a5a71c143818bf2a5a315542ef92cf831a08aa93ac6a324e94b3614492b8a58b0c3c96246ff8d7e1a8c26e86f88dfb1bf433986fea597049c09286f8a5931894963c3e9088d4b161868068a587005400b813e90d71a8c27686f4900b2014409886a8ff71c043fd4865a236219245dc70111754b0634d85f30e271c0438952bb8aa24aea3ecc88f0fb14afe34d85f323f94af688e83668e2b1c0438a513583ba44d295dc59f0d7a4a8a105c20b0bcd4ae63128654a34f118c28b84f691771c4c8d388ba9067223c41951bd8a2e1cc23fdd1bd0ff54ade45c877306c947f638091fd0e254ace0bd92b2a56b0a6415c486b918e47ea3f7c2b910d6223c3f752b38d3e15242fb826903ae156c100886911461f5a94ec26925394ac62ed8654a55f1c1c0ee831b04861f8c40052ad868608ba3efc8bd0fbd4aae0d68d16a5234a4402952a9848a093419a52a78c4e07bc1a98262a54b188c3a552a38c4215fa950d14d10114a7e3128650a53b075c12052938d7e49e627086f4a4e713a437a487590ea228c418526785560bc2930c4dd09751e3e447886a815b00b4454878f015936ee385870d049a0d6a6c8c02d015931f630a85668ef7226c3bd80528f6f20f40af88070f6d211622e926700a513c6278927924c2169c2eb865518fa18d44228d91025a01a26d7c05324e605f26cfc869114622ca6c8c2890e1a0d146bd48459b5e19d433e929919ca03443678dbb0792047422e88391136211426b44f18cea19f493c92610b4e175c32a8c7d2532167c31a86cf083a36bc67280d109e21be46dd811d1b220ed46cf80d9252536466d78dbb07921074343867d09221354422889b1072117c6c88d9f0982036494dc12500d136461fa83b10ae200746c883fb22a630ba278cdaf09e2139403480d918b2367c21484a51b9513c620e83b51b3e03642784247848e06a294cd281232e1be294bc8410f3322a43cc44f189e201a293fc87710a5465e097927e98fb175c2f08035007611148cb86f318fa367c94b48979162225c3384d9f9b5e367c2138c58a52f1a1c01b803b0cfa13044a88dbb0932367a63ec03718f94a56213849912a14a4e1878068a4b3057c92c879ca5234a0c3bc5197807200dc33e868905e91e168cb8784a51f00dc01c82f8a51b1a7c44cc8a3113219c23f5c8b10fd54a2e3c9928991362112943c7af250b22a43c752599136)) (q (ReplayFast.packedGroup 6 0x16c2a1cc073015950062f69400a86f17b4a1ac69d0e254ffe15193fea8671b2c31681a70afd50c61b6863f10c2203aa17c5d10bca08a2a16c6070d521ca2a15c0390242067403442f7836e009c017811724550bbe17b868305dd50a60e983d90de616caa13c04700921b4418340f981f21a42a12c2a30d21508e162810285a3073400f919505a20632a10c4ab0221507e17182d70d2150761728690a8371e5442f541980f2027aa0bc085027d50560cc94138efe1ee2a08c79902111e460368d9101224a0c3c8518f855e008a3d3d18f0f2504f6072813d02121e743d347a5827a1e943c1540f80ee035405b4733a2364534399540d901620243fe911b0e65502e346867f05e95026383940910d220044618732a81319943369407a38a501689b831aa80707240c65401a3a61c629ffc6c105e14ff608a93e701ca1e4c3ce8108987303440638c38a64348ac029879f102e0424008839ca4df0f240688844916301dc04e445b90b21b52206c62507d2116c2238601088222c432981d324de03548b5812f081a4c829acc51726b11036206853ea7f716d48e253dd9b3e15628adc669063522c631283e908b6111c300915b27d1116e8ad86010c4a116c32993e90c4a0fa4222860108b622c416e82d92545116e1f486010c4a4f7422288b107d218949ee84450c9e456c1d485730aee116a9fcc0e5020d4fce06280c31f4d4fc609582c906294f9e0398d909cef03440638e76a31f1e74083445b87d21894222803b0e86180422d835b0e1a0b542f381f503e64fc490685e3891a1a4222dc3e90c4a111401d825d03e207b42f18023055e116c237869088b718041f4862504ba07942f1852b08321aac9f3918e88af115c025845aa7bb189421d93dd27df0b649f5c6cb0b014f760e986ef0c020fa49f7515b87d21804312855122b61bbc0e985af07a64fcc220515b8c021894329855107d24fac8ad93dca7ef0f246d553f582c606628adc67f0aa20fa421d80d9049a456c05a917b00ee105a9f5c3e9088a110406c824d016a01dc9f553f38dde074c9f753f18a56104a9f7c52b08264fb61eb85aea7d714ac20c53e981b209346dd9154a7cf017c02e80dd062a1bbc32953e58a1614fa9f1d2e3097d4f8635a91fb23ba22529efc68f097d4f764588446a7b70774121517b879e45ea8adc1cf00760e94034812522b54f6698993d790b22302458c52b0a3e22c29eac16302f94f4e10a818aa7a3093406c828aa79f1c341559148a79b02340ab53b585564ed29e5d1bf0e294f2606d80a4a78f035c05d53c58c56179a9e1c079027d4f0603f813ea77f1fb415d53bd85560bca9ddc1b924554ee634a8714a7430aac1aa93a127454ede02e8292a76b0d4c9d9c1ef06694ec61f08406a75b48ac9d644d3a52e134a3d4d2150f514ebe3578734a75b211c26953ab8c0e0cec39253a9834e0be29d3c5f90e2d4e960798110a7471b1c1aa874aa743176c19a42bd82e20af29c9c6ab0d824e4a9bfc6af26fd4e7e3558690a73b18ac36483ad0af94e6e0bd869f0ab54e6630e873691471b1c31888a2a72f1ac444c5395855a06a29c9c30b0df14e460f2822ca71f079412f538d83ca179a9c5c17b05712bbe2f985fb15dd49ce35d9272a71318c41ab8750a70f0a949729192a70b0f8c30f843286d709b41b5538386521a429c0d1ff0bcd4dfe38c937da37e1cd28acc13922b14dee9728332a6f30fa49a5c62b26954dde35d874ca6eb187459b52f18bf24bc29b9c2a5065d465e30f9196a6e3160c2bf536f8d3a1c52338c67111594db63bd8792a6d746a495453698bca08b28acd15906394d9e1c6848ea6cb0c9c0a05363a37e22ba110c2210bcd054e1fd8152a6c30ce4394535f8c66179a9aec2a50d214d6e3b888c50e694d66357869526854d5e2f9869b0e314d560f49192a6a707cc9a8c1f524194d3e03d809ca69b0614114534b875a11029a4c6c30c521d229a3c13506694d162fd8712a68744ac27a85bb0b7e1c648df8730a683204c41c533f8b6a1cc299ed11b09ea16fc398533b8b060e4c2be5339a37e1c4a99bc62d0af94cd61bb83aea6671c4c922831ca66318a436185810afa071c2d9532f88d6123a7f8c391091d3a167fd8ff1084e3a12996d1950582040a995d1e909e94ca61c98440a64f0e144038052a64b0f441e986f4a6471a5c2ac53218a16104a98fc83b11394c7617d82d2a63701fc05a44ed8d4613b437c53198ede227a8f8c3df23e14c5e285853ca62b074c2d653138d2e161c36a531190b22142987c1ef06594c3697884f8a6170a6418e530980fe02f2983c78107094c162858546a6071814391530180fe02da97fc3e908814bf635d8748a5f718c490e52f98bf21c6297bd1a90e294bd634a92f38bf2140495492f1a3521c62976d245063d4bae317921ca5bb18142888722a553118c280926b87c213d2929c62f249f148c3a451f18e0207748f8524d83a216b291dc3e309e947d60e885b0a36f1aec8d8c62f0e9120c641891a7907e127a8d1c0d90175465e0eb886888871764221517b86ee0eca8b3c03325d94586383924ca2a31c048a8513f8e0244fa8aac03525d545161f09154a2874a3c9294855807221522dcc129234116de2dc85b6a25b1c04896511f8e06447a89ac0d124d531f635c923a917b18748d848b1807645ea455c5192289) (ReplayFast.packedGroup 6 0x19418a52278aaa489aa9dc1592a1254e40a78c230da2305aa9ccd470da236c23f4d14d0fd154de6a18d3f07f6305aa9ac68b0cee123aa99c4850206104ca98c019013d54be2ab8cca93570bfc4d5552d822a0422a95c033005e31b2a94c0190205549e6e68db90da23542a92c551169328142c389fe968f333c66b85dd0826332c1fc82ff0aa22d242c38b46aa471554a90c1cd0319547e23184f6aa3b0a2432a527b8fce1de2252c5510aa612941d94a0d8cfe1a3493d4a078aa228065008a0d0b0a281aa8dc053100e0e2aa8cc551131e26b62c2898c935715444d789ad0b0a26aaa8bc8bf0ffa0c72a8ac55100b601642d655139b82337c0a58eab195e015c8b955118b5a0f5c247550f9a9e0d8c699550da2e63222a85ccd71a8e0d8c6965509aa12335c612814929ea329aa84d5091822052ca7a8c0caa13053c0a694f518fd541e0a5917119453aae6e0814b1d5554160998069039e50760e5822aa64b06a417a52e78cfe19dc9925227839606328cfcce31aa20d8c69a4ec79b3236cc24c8c74853b0a7415d4eab995e37040a78c2b1d4703b474cc07923b13a362a8806500c616b2743c05f01be036c9684c598c1e1abc8e24c5787a6489a4bcc3150d9e134e2698108808700bc0218e6a9267467c267457b879210941ce84eda682116225cc823108d010e02180311d1a315c62c80331d6212e42bd84ed01ea048408144ed80663ac40188e8d097215dc763804305be466c74c89791d0d12e602180311d1a00cc758803718b2315c17682e505be3a6427684ab09621bfc75f919b12663a1c25c8ec689db3a640188e8d00663ac427686a323363a1c4998ec712f312e42438ebe9267071c49944ed80663ac48bd8e9900623a3462c92e707a20f4c2768ebf23363b1c755896d1d0d24ce1e985ae89731a8c4b6848d1d550df60758102808700c474680331d62316462b86ab283a1aac0188e8d00663ac462c8c57008612e4092812706fa3a6475f85770da23b1a25cc6ab00623a3462c8c5705ce0bb416f919d0221010e49980430d5600c474680331d6200dc62c82e705da0b9475192e7034e492c25c4933808600c474680331d62316462b86ab12f21aac25882c10dfd010e0188e8d126600cc75883d31d8e0f4475f82b5007e010c02086d12a070c1c3fc883d09ad489e0e3922692db1b442ab896caa03001c01f8043099e0e2440dc81b108d25e601b82ed05ca0b7c37b857725cd24ce16f8e98897325e41a78932896312c425c8690a83b12c425c941c86fb01941d9837d05da50720c4c169031153fe35392dca9fb037404e54fb847e4062a7cc2ab0d960bcaa7bc2b103e60cb2a7ac12d22e551ce34b9472a9e7037420b46e18dc21ba434854f18c02036c20c54ef8d465342a76c46309f951a6a34889ca9d71544364939f88d64e7a32cc6a70e45195e32c85cb0cad31f62a58c7ca9d3188c9d154e782460442a72d1a909f5538e38c91a92475538643091e0a9bf4d148e891e0a9bb1c64a6dd3190da5481e3178523240d493e3178759249d450636391409fa7159c3698393098e12ea7dacfa71fa60d747da54d9a6321b5aa6bc62f2221535641d88aca9a722d4430863c875b0eb436484baa37b1adc8de54d18d824502a67d3390e6153363b78712a997164436954c98c0a144488c54c78d46531623593cea2ef15448bb54c3870615628a0c70d2281530692488c7238952fe35582d2a97b188c3ad93a2a8eb17dc17f817b28e952ee2c2860d23c152e615187e58d9a0bca13ec27d25061f92a5bd4710da552d636994b3a63e159aa58c28d04ee4102a57d1c50b820c6aa56c6d52957216444554a984ee0802a53c2ff256947862f891e0a94b143439454a38bfe46b2a50c6c7243d527e311921ca93b21f43e9549ba7ae4712a4cc2ff0532225c44f86d4a92f123c340846f22de1be2a4ac68108da1bd41eb8390a9271d8496e54918ec246b2a47c60f069a5022950d2a106c9523638586c7284922464168890a91709dc1b2548983b60c6aa43c58304ca18faa42c6cb0d21520e3aa91aca8cf183c357859128ce47129a8c68f28ba4d44199547fa58251fa98ec8c311821e3c42c855b0daa05c498e54818d060b4aa35d46b118551fea3d947d8a0a2c92a3dc5ed0e2d51e6431888888b7116c46054778b2251d62ad94710da951ce2c88558a8e3218c44f546fa2364712a36c5850ab151ae430863ea31b1b04185918ca8d3446c39853878e1a4e1aa33d1cf0c79169e2d38068a8cb05343c853c587660ebc8c093c481eb03dc07a8690a8c701dc06a809d013e503c05a946187d218cca214011802200242138d91073a205c3cb545f8242040c355919123161a42a2cc62d04b5508606b8160883751643b64415824e5082208c41b0ba21052205c4110816179a3dbc0d10f6e1162a2ec2b103e60ccaa2dc0d11072116420e940e832f15940cb83a3102e1f3aa2cc77f032a08cc05a5457804a03343b654558ae612a41d954538ba6179420c545180a20134213839d0216205c3d1444986e20e12221c44308913c6e019802f1e35513e31487508fa31de43e8827ca89b0e14403878ca76f018c9db400f820e003c0ca544b8d8e1d32a24c3d30769511e31792c6a88b172c2ec8418a3631b1c8d854438c124e32a20c80906cd50fe31d910ca87b1dfc0ca543b8de6))) (q (q (ReplayFast.packedGroup 6 0x1ec40af45758eda1e6408342dd85ba40e2168c6cb0b5d01460758ef325c640940df903f05a20f4c81a83d9207212641eb903306e240dc0308051009a038c00c81090f3e51444118e91073a107405b42d1a5c640940df903f036e403c0d890190356347c69082d10aea1b042d75485803e06a415794849037206c26752e39a42347caeb900f035a406417082af0032007c00b8021037240fcaec85772baa4b8c34886eb18ad576616e903501d63bcc028804d01c640e424c8b46abaf0b2c0d5801f031957561e983b2aba7036c04f55d1816e3a42a0dc0c7085213cc6c8941b0a39573e06683fb012157360378090ab970ef41ce5259822a496408455c98fee1e82ae3c06d01823642ae2c0f50221570e1e883ae85bb0b7481e852f20815706a318e90ab7f0fe41c242dd85ba56f6240903aab6f01dc06a809eab6703ac08842ddab563e94ad980d1206d0b5616e82d50d2156ceade95ab1f4a56ccadb815eab7b56acade8fa4ab6f56ac7d295b72b7b053c0a58e151e9656ee07693c2ab6f56dc81b55b9839a45aaadbc4d92b563e94ad984e72b6e121481955b78f6a20943d8878107860fe43db83852b4a10741b783af206956a694187812b5156d622c8839106a20649428385001a3642ad9d5ab1f4a347c690811b022a409477995b188f2121ca0f55af89e605344c555ad924a01a2ad5c53b208156a6200814f070a003404855a7802e01a2ad2c3bd084a1162ad1c40101210de61bc8390ab43040c3519194ab3f00cc1b89326ab3b074c2d7559b8c5615faaccc2c922dd565e1649170ab2b01ec03e85e6ab2710a46c8418983820622ac8c4271b21563e03683fb01255476301951cab1b1434ac5c6a70e4d56264c3898b0a32265aac3c0d50139561606d8068ab0718bc3a855818696226aa16c6950e254bae1a681db0e65149629292ea867b0cf4a164245886e10f42f34207848a093c2f341ff83fe16f4103557f82c600c43bb87790f761f340be826903290f0601883c10aca1de4abec7cd03314eee0138119005e0f349dd557b822a039492c8106aaf312bc07b8110aaef10ec1d755758352006c05a5573835a058c0c04003904648ac001839c8dd30f3c21d9334859b0b343748314aae300a41e2922aaadf01cc0554d5586be35528a9c22922a608baab6c49918f155ae68f83631a7555a604c91d8aacf01fc8ec53fd81864ff2ab2d5331d31557e2ef955eaac706dc18355618186312aaafc22f280608b2aaec63b199d553e1859226974b16145d2554daa9a36341e18daaa557553c9558d00aab7193c2d4555981aa555e03b80b4aaab324c0a48c1aaaa71b44016877ca8071554a0155518a220e42aa7c1b90366339a678c029004e33c2aa6c3cb078e36126d7c1631b5d552e06480d1184155064e48587138d54fe06c824d052554ee16c938eaa67005402a809eaa1b281c65755058596489a4d5c607135619dca524c3d806200b461e4e87a95618fa4f2c9e51a6606bc68b49e5837a06cc68244a587a212924d5c5dd0bbe181c19e89ab13ca04cca9f871f0de2279c5ef831500b23a1ca825507a4561ed40af53d98f3e0422743c1332a65279630389e523592f7e02f805d06292f7611d8c5493cb26ac19e867f0d1615442a9875f13ca279c1d983b10a3e2f5e1be84be93cf0194033831493cb0cf44d58e870e3e1d7c3b087550cfe1a2ca9d851313ca0df426049e5aa7a541c4f28cdf199a2f7465c856517ae12641be8c5e93cb54f4a8382fb0aa25504a86849917be27ac4f389e513de1ac49ec924097bf54f4a83954109324fc48b89513038a2f7c5eb85651a25552631d8d2caa1b366c50391712a195506a9e9541140e0df463c5541a2e255041be8c72aa83052c1be8c5aaa773a1c38f853eaa4b36f40a58caaaa1b365c0a58c9a97bf0efc019811d244e053c0a58c0d2a26320ca9d80270372033c4994bdd838a4fc25ebc55117ae2f7c2c88bdca8cf17aca334a078aa2281aa83c55119a636c46db9507140d524608a837d18e14a5e0918160935726ac743c33d0c0e3a1c5bbc12902c12d1e0849297099d15ee24a857a9357181ca4889ab197e0cf46a885510e3e1d7c6a385a91a9e2d1c503ca072a4a2dd62c4859113f92d1e0a7814b182e551c64649abaa820cec19e86072a1a338c38f875f0ec255244d586d119a612145a349ab98fe26ac2a88aa902722dd45b7858516ed55261be8c5f022e00bc0df917301da551c02b812d23b23044669807f004a0f3436884d7186e211caa2c0c12455543619e837d2a8206fc303811b2a7e1c7c3af876113565514a86836302ba54eca849549004a053c6398db1005e0f343be5549aa760df46118c0b182a0f341098c1305ee498aa9dc2192a8e3222a86c11b037e54ec368821f0432551ca868ca2aa8f45cc02b8ea2aa1b17742a885530a5e04b427384d922e654cca8683b3190632ac64f80bf1936009c212863b22cd55160a58149184a0864a8549ab9356281aaa1c1492a895506aa08dcd2a82337c08d833d0c0e1c7c3b095132a86551c10c950eaa8f177c0fb822b2a8e30aa1bec12106f9551e0649545195e45cc0768057276e4764119806b00fe023c62a8783250a02aaaa2c0c900de023c3c2c78502bd550e2aa919b031a018c1be940aaa831544a9f875f0ec216a2a9fc607235954f62a881d30b5e) (ReplayFast.packedGroup 6 0xfa430092c92b0210622e4c3e10b9221a49248853228959268de84630a2e4cae99588beac8f01e405156078a1e581a321c5910bd61e3c3ec886128e608141fd8642ac8b074c1e985b2ac87180c32a54818ce652029a6c1e72699590615181852c6558fe0d3961f05f20bc4010963d824a0442b1dc1a70d9650cc178858305f61b52a43c62d04b6521c2bf563984e251aab1bc52125f558d62c895e0ac6707b40d0816eac634b04456914d22361a6c2f99333063e19a42e091c4ac5f17cc34d855aac5b05241b4562b8d5e1a5440588090ede446c9fd8712abc3184caf054a788b63162a35c60f0bd631642c8946a8fd305eca4487e9294d58a613481d725a9589e3ac86bb0e9558963169433034e160c9215611915a1704b08562383d244eab10c1e50c06179ab0fd115286658761e983aea47309c491c561b8036007c09f48118c3a09c44088736a61b0f84280930ca93b09ac0eb949d040952b6a56863eac334f5c62c561783ae09ac89e92d50fba22e299cd33923895856a1a92451135522614c94888b4f16942d3537b8e1a4dea892c70322494c861df9320ab3f0eecacf47a3822e1e8a1e0c1b30781000e0198002a92b11dca4a54758d3e51d2937c11d24dd4b9638692e4abf30f24afc55e18bda578292cc0e524b1506e039941aa90b47cca4250358d5e40d2690c0e51a4156a606495a8a8cb0304a324011818e0042a2fc0eb28bd45662829158a5a317349685605823258129ecc3bf27b157661e695d8a01f031c8075593818e564aac7c0c72b1d0b3609582cca9230474a485613822a550a3c8c0c10f2150ee0e9943aa6271ac498952738eb249cab05c0dd2c1558060e693ecab7b0ce4ade55b3824256ca9eac1ad27a951ce2f59472aabf1734aaf53ff86164ffa63ec61718f94f4e0e493d2a7e7031c9f94e7781a639da577c5ed15dd22a635a88a8912b1ad444a42478386091a433c1cf10cd561e06a9600a5bb1d7c96e54a38ec2528aac0c0772b0d010e0168042a89f1b0ca275335879e4cd2278c5cf09e115c61e78570a24b152c89291faa54309c495052b784e24adca1b54a78d32529a950c34b254256029c8c281272158468a6831aac1f146427c54c1869a04e4a60831eac1b16d42de9406a46744540d39232a4b7073c92d560b8392085414a44d183a216ca266c4cd009e1342b04c3c901a61db2b03c6050e51178e23e85e2ac0b1264b01c0e50211580603b940f0c6602d225cc49527b212e426753d9892a10941ce532180661264990800300024f62affc02f02321dea974c625052502be00680ae84af07c412b92e8abfb174422355fb8c661112afcc42908b157de3018652abb3047caec4007805220643bd8007070957d606e9038abe7030403684292253564c8948458abe34cc42d455ef810e02142f343f3810e0fca04bc097004557b631283e90c02179a201c5f907c21404201481b87860fe440d8384a6bb1c349ae55eb85fe4b0498c931285530a9c15491feabd318041f492c92bcf081caf2c0d922a9578e8e88640abc309c431f52dd8d424b72aefc6790d021be2aeecaa11526145455655db891e1aac8b947a7a7ce03943d34261a50a1e646c88009020d096613085db04b1575e30982428cc7199433185c8ab93152c306887cab8314842918a84ab7b464c354946d8ba61ca2819d03308254b8e2f5946ca4f719ec179503980f2027281bc60103a248b420950358d2a533a819c609013a1042779c6210af9120e25a811080a301440758ef2832f02dc05a841d0466065a028c48300a11e8e18395c9020d0b7693d859c80a3014416e40f981f603e2028c05101da3d2a2bac06d0f4501460288497207a126481a80210aea019c24883af2aee3a4420e95d701c61e9c9f347a381820242028d03700a2120e08c82dc80a300bc02880e3004203bc078848325c604243cf87a328aa20f48198485099e40e2ad5c4252b9556460b18194a8ab00a41e1922aa8a310741d7544d883a4f9a2bac575206d1e163c280908aeb513401490330aea3e940768f4b091240ec0a588d2a89b008407780f1090615d47d280d101d63bcc08a95c0a8230f44034500f80e65642241c3b907960ef481f84832069348601280d1022a5142241cd1f1a420f0c1e49033090640e22bac0f101de005c0108d1f1a4204a481b85752b4e561470a900f07960f0c1e483bd207e40cc81c90350907120ca2a8690a01f03b47a580eb1de6035c748806f004a02fc0178051282240d42139591201e1e4c81d877b0232120481c541181da3d2c0758ef3004a00bc02880e30042504481c81190eda4a143cc93e70212107424883aea82303b47a58531207a10a4ade900f87fe51922bac5752b5640e22bac3b901d63bcc017805101c604648079035079e40cc0149411092e40f4aeb8574a82303ac779811901c62d1a807d037201e40cc0758ef3093204641dc8061005e014400c941128ae38541c7809ea01f03ac77984990772018400c8371289a2084807839ca89b00a40758ef3023200bc0288d1f1a425132a08c0eb1de6038ca0855d98da2135aaebd037019a031c70a8e912ba310eca0752e39a3e348406692e2ab8301440719451805e15d2373c6e70dbe03d2a26c76d28ae4b8e06395c11c2940661fd944d2b9d08c63cf8106844f089c2e98230a01f107421395d08f63)) (q (ReplayFast.packedGroup 6 0x51cca658383098e123aa65c69729955e3e42c9738aedb1c24bb6578d820201a2bc5c6970bea156abc4c4d90a3e14f29c7c633271d5e1e92488c710061dc423185170e725e162df84fcaf0712fc3648570af03079419f577f8b1231f2bbec46b2ef713641d6577982725a0e28196829697186c5a5577787f61e12bbac1e504b9085e10482170bcd5dce51b939d147d4de628f9378aee329849ce8a68aedf583499c576d8c664e32101c1d704d6080abb5c6252bd15da618d92450e315d9e3f682b8acd759ac2c057658bda1c62bb1c1cf23094efe9df88b2a6770f7c31e933b085d07b697c91bf23ad068e0f681a2a96f1644a5b9472aec316242b3575f8d5e4882446c88d2297452c8de53878d520ce49c3575d8c1e46f2b4dc1db0be25a6abadc5510b523732ae9c0792ba5501e1a8861d03ba501a15bc55b056e1b52bacc58726260adc2ad5757814e098ab7fc3e32dfd4a9636392a4a34f469c46057558c0608aaba9c5fb20694fee9fd8718a95f446c8a694aeaea3161c454574f8c0608b22b6c6150ad94bb697687148ce30a643389434ae9b17ac434428f83860a3a8c7c67723060b4a156c2ad231d5d2e85c90c50da241c2ba4d2eb0fa55d1e17f86af223d5d163fe971110fd5d0e88d87d2ae831abc892c34f2e791ee630a912482fb0a8414f87670f7205f2b9fc6250ca5470e2f891c2ae7b18748e252a38d964a8ab8fd71f2e6507060e081a8ae77183c2f69338ae731ffc46094aea79718741a793cb2389485e3139216ae6f01b40608092ac43189cb104471897e12f423883b0ae6b070c145487d8a960f8c43e55e9abd24bbab6dc4bf097a1a1c345847308e200ecb6d52b785fe4adab89d71306690cae19585e6adb75b6c2f357338c025a7ab98c3e9082d588e19d9622a18f431c1b0905c8fdf0bfc3f7572f8c5215f29c6c60713564e32b96c2712ce5593630685890d625932b95c2712e554a8617f92a0ae57184c32057298d8a12eab93c5132d4d3f0e6fd8fc707f63f0ab92c34b148d5c8e0b4822aad7717ec9a2826903ae5aec45a57218a96185c1f18868a72f152c9cb571fab021112b8ec12524695c6e0eb82692d2d5c6606781bd2a0d5c5e8a69710ae2b0f349d6571383d20d1ab4dd69b06415c462e2866d06355c3e2c186a48f170c1c3c58090a90f521c29585331f95521e7e685392175068e0d194868d4b1b04352830b0df55c363c08836ae170cd419882a5068d5c26b6b9028870f155c1c357078c66111a3c5c7f70f155c161e293acae072bc42c28af6ae030f7c43451f18bf2187c8f856ff8c3e21a2b6ed3e702365b72b16c1db04ee2214b16964eadfb00e401d8580a87b179411547cb832a1f2c3cf416782ce50f4b0456898c1a5a22b7dc06703515be6362852127115bde514826914812bae5758269164d5bd61f08404ade75a9c52156f1826a4ed2b6bd6d720895bbe30685890d6215a2b76c35526a9522e9a2920f29155bae87b85391fed4a1e943815eadd304543db478580de03240a48784adcf0d741b18fd4adcb20e440c8386adc7162435886d4adc304d4207c2ab081d5b7e2c495e0aca70d54b2956dd87964db241dcc7d107618fa009c7cd002558ce1569632adb707c40f68022adb304e4b6a56d786be3ea2b6ac34b03ba0c7ab69c38301161042b68c5f70ab15b3e2a5861710d121f630b887cac9b59348f056cd89f65b2e2e3831ead931844b5a56c78d96069c17a486f8b2221bab62d4332c8a4452b61c3631f9d5b060689258ad7f019403185b290df17c42ad886f103e1f7444582012d7b170431f56bb8fb208123f7c5f102f61644a3b855b0cd21fbab5cd03b2cfa38dab5bc5eb0b2218f2b5ac44f0c795ace0ed888504ee20048a687d91012593c0a78368ad63071412c537182722ab2440c6130fc62184440937123c15abe3f18861048218fc9b8c19326e1490e30685910bd64c4c98f88a50326218492156ad8c521b0c2bf56ab8a46560ab54c5d10bca08ba0b7c1ed034605bab53c63106b24442b52c44707ba21a2b51c3f70c81051e00e8146ad4317bc2f58b9ead3f0fa420c569d94de0d2c52241478042051ab4dc66d10d15a665ef916cad2f02342fe8204ad2b018c02e828aad27073c1455691958609c4522568f838a0c52b46c1e9054a0cdc1995355866e4d52b45c3e309f946be30891aead13162431f53b38c5e4822207c355066a176c90444098812103c2f3435786ae4ecab43cf5d1f7205247145685a76e5982a3bc5eb28ed5a0e1f084faad03565404f567fa2a601e411754798bd61644a3994790c7d59f606e80a4acf7172c2ec8412acf344cc14656778c0a48bab3ad13315f151b6a368332ace7184c31f56718d7a15fa899c3532265479600e91e4acdf0f24b36c05310521162b2cc06100ca05829d4cac905fe297257cd3a92cb22be216ec3cb05b959ae01d83ab004559a60e281a8a96752cc36a56678bd61614a5d9479273520ee41d8886accb049c08856638b56598606f8160a8b3069ca2c565f83a20a529d4c27704d22cfa846c6cb275141fe8468eff093a41fab2ec07d0139596e2c48bfa97e3021c03c841897c72fc45e6851517c559661388ad8acaf096c91e8262acab0ac4b0d8334aca744ec2ed9110a63f1ac430685890ad24c7c36a56518b064782b27c5f104095936a5586d2ac97) (q (ReplayFast.packedGroup 6 0x34f46918363199135fe62a8d7f047e345ac3fc5d50bbe067412e587d8baa17740328111074a11125eecbdd1a2d61ee366835530ed61e65098a030b0e282ac3bc5210e9961d65648ac50b122afac39c62725b161c66fa8f41029a381a6fac14b029e37d280bc0df2d25397680b906703fa3972c37c5ed23d9477692091dd0ad961b634a93cab0d717eca165713ae260cbaafec5cb2bf961a61a39132a77f4efc38c58678ebe46b28a4c2ad22914d662319358a9a717e434a858929a64be2876d0f71d82109c87654dd9d7210b487450ef8d2a5372762d0ff21de109c76258658c4a00ec01a984e9b5f186c6d756fd8c521b0cb7e581b8bda1a54c0d942cb0c718b40d3889b271961860eb85fb069e1874381850107c2220c45a88ad10d2446c332973ca48f075c923585f8d425342c2ec03700761312c2dc609245d6166363925287cb0f9427e5857813e02943019594b0ab0ffc2148790827b046409e509b86c2426aa08c03b2821614e3038728af2b0a64bca575783265d5a93fd27f236948ce15581a7276a423491982f130a304949d2584f87d211120c2c185300161360ed83511177187445d584b8b825a5ac24c50125f15a2e231968aae0f0fa4b8357878fda5ce2bb4c2990d3a5da28dac6b923691ce635a8738ad970d3428b86b708c604e427e97872d955d362a4974cb08f036414957178e0e1c4c45a88ad2e2e45728bfc5490be645fc96047fb8ff60c828a8c66b0cba19943369150b08b15442d756f58bf21404b7a5405869a22ee45d98450cc25012c22d1c50cb622eac21c5ed0e2517d62fa869b0a021c62c20c771118a215c924983f869a456a44dc5810afe0decb0e47ff8532226c34e87feb07b07340c541f3856207cc19a582bab2a4662a37c61d246260ac404865b28dd1ea61f087a8a98b1a9ca6247a98a0613e43d49116af0b446c90a84630a2e5e148de583b83fa30428dac61723694d0e23185170d6e4d0ab07c3e32c1d4d6e9ad84f8b07318741a78738aedf19bc333865f2c230d34b06d60d2ede58443895801a3061604c00857eb06f09dc50b58358d8e60ce3ad921ea82b058ca0a93d48f3b00c43ce58318c464892c17c58718f960369a4980cb05b19bc27e4b1b8d660e6c30b8b1ab0574d149079230ad6b1844b5a582987a60ec28cbc549232d4e463019390b04f034cb3651b98b9611027e9c6b11fa5090e30991b9005a090ac12c5e50825608e06c82492e69608698c942cb03f50cc53454b58d5e52d2c0ec587112958661a69338a96b5864a654b1b8b0e52d258bcb1b0a362c5ac0dc60f0d5e22d445988ad10c2216488d863f0daa0d7462c56b58b225ad2c0cd0ff0a763fda99ed21526794df6357834d26f9465e2fb9196a6fb4df4960429181ba0a42c0bc6af2ebe4f5ca655773aee628e29ccc34f2731605635b89eab02746fc39b58118a322a3a8adc7370e6a17048ad515d83ba5bfa3fac50522b91efe3df87f4b01f161455d5631869a58c2c06c5a92219602e3078736b01309acaeb520b88c6538a121c1dd04e24b049058242b00f161463e51f18a0e47c28dcc2710c261c042f585490696077496088b5115a22e43f1886110d245343b991b927b65cacb9696d506ca0da40d980c70846164c9f3811b26d96016b6a92452859600e1e58844b0030f4c0e685b2afff0f0c42257fd8c02485abfdd62b06cd537635885ed0b125372bfcc5ed2dde535438c57f78c36146439857e187c65f8222dc6af08b65d7abfac8b510c25782bf9c4e90d461be2bf8c62f08815fbe1e883b2a35f09c48d757ed8d7e1beabf5c383091d5fa617f8364afcf17e42838716afcb147cad957e385fe1a6436a57e18c365922befc60f2c915f7613b91aeafb71adc9104811869e2042becc6c10df55f5e28297b4afab145c9794daf8d5e1cc23e4c27106d1050e23581428f3b06b46d7400f8f3a1f2400757d3843257d2be8c21303115f3e018922aa5d30364af292e901755f363508722af970cecb9757c987c217f4046840507864ec2be3c12922e541ee1b0907aaf8b028cbde80a4af87037414a57c18c02194abdfc0a32c8e07d419957bd8032017408144b9877e12e2bddc8b30e255ee63089400af6f1894912535f83de4d7abdac4630a2a48ea201c3c50792100a8a3c08b228d4ec628193b0af672d1c0008932af63145497957af8c021952bd6c3e110d1463e346918e90fb1c1443e52178e1a485a1c3c3c7070d59560f99654ac730d3cb1c55f9818e57e2008c3bd00215df628f977c8adb1ad42b657318c025cc29c6c70927195a862f696a0a73717dc9cd543b87b250ea939c6a324e5106e018841a92f304644bc531d8d2e4c720cbc1b3032d55fe013957eaf57017c2d954718b0e51c4989572f8c0e446290ec52124394c0e361972e8b8b214442b88992492171419046a98d524c0a5aac5890b0e2d52a4fc75b293d5ea655e858915855e9e28f853ea93f1484a4f578b83ba0c6a8d7c5ef235d51c6a38978aaf4b367c38c57a3850257dabd0c37707215e7e3128444af3b183c31e579ba73a2a5abccc5f90be6271aa61c6530826160ca6153fb913e22743b7911b27f54e063129380968f04645a3579788a610babc6c6ab091e0e3cbc6579582720c72a90c1692a415c062fc9700af270e0c2b057678d521c9a3ffd7670ffd1f0e41e87c2af23) (ReplayFast.packedGroup 6 0xa0414391f28ad326740bd8a0288ff265c2828aac82eb5e942ac41738aa205cc0ba85a91d1a4c5437981d30dde0c2c1dc83d306fa040c0718db91b3a31ec24c897882eb05cc2b58ac50aa22adc0ba8585157d05d633b867f156e11fc37a875f0bd60c2c2a8817518061fe46ba95e10efe2cea0bad54f156e11fc33b867f0dea1d7c2f5830b05f6177c2e6860d02ea1fc4a5d92390c7e099440b869b0ad21834a1b88b5116621dc3f686f10acd1fc63af867f0d1619dc44587f9103e46ec5af85670d3e1ae42ac8be50706123c2958bd682eb183433b867f156e11fc37a875f0bd60c2c2ea85dd0d1615441c981750c7e222c40f87f916be1a7c2ac8383091e13fc29584bb08821fc23fcc8890ede222c40f868b0cee1a6c9ab855909fe5faa0bad54f1a0219dc33f8ab708fe1bd43af830b05f6177c2e6826504e209dc40b81750ad32b7c3fc8b0082eb05d42b44817aa9e0c2c2ef85cd15fa2d143fcc77f045115a634f827904e236dc30685eb0d1619dca1b88b511661e3c43b88610fda156431e86f107060dc42b4848f032a14ac3e78dc7102e4f62378c669057511fe378847f1b991dfe1a19171276915ae0b982fb158a15442b5877f0eca26ac3fc896f17f62bc4306850d0be209dca188eab14051fe63fc8697158a1dfc3b289ab0ad605cc17d85d50bbe17342a8850d223220ec91b8d3304ee2be457b924306a60cfa41dc5cd0a1a0b2488c47f9958a1dfc3b289ab02e617342a88bfd18022becb33850d22320b245ae47bfaa923702376c17b1a0111fe2b5954f1a060c2c2ee85cd0aa2154c2c2855712ea2d6c6c7817b07aa11fc1c89703258a026c20c417382e61bb42a885a90cfe5fca376c17315d220ec2a885a90d9e3a3456286ed0f7e1d7c29c8b591a56346c65d8d29023e03441e484d7108e1fe42d681ab039a071c6748d05004e5f3a3fcc52b0ebe160c2ea85dd07a611043fc4b598a722f2c5e680cf04f20d8cab58b59179f0b3ca914bcd999e32fc66983c90376047ca814bcb8a720ad4a91827b04f22d641b18cc506fa45cc1a1940b276a2f260e391f296b333ac6a28cbf1a86009c08e83c909ae211c91580330062350468381c722d51efe0b987bf0aa21d7c2d44ae98aa2018402f85ac8f7f05cc41d87bf159615442d486ed0d1619dc574848e95df1a6c30694de95d32bbc2aa983d0aa216a437686cf0b062834562867f0bba1a342e6855307ae0e442d681ab038e0bd407591d915d22be4c3f807708312ba66958d1b19d2341408f816315d2135c42487cd0fee0654183972d23a250da574c3c91a511efe2a881730b521bb441d8a0d158a19fc34585df0d1a17342aa85530cee2d643df8ae904e22f245a24ae9958a05cc41d8b590f7e15440b985a90dda20ec5068ac50cfe1a2c2ef868d0b9a15542a9867704e22ba459a8bc9891e0f5c2d681cd038e61fc11582f500ee03ac0114ae98bda160c345867715d12d662a885a90dda160c345867717f6300c2f58ae98d36123c1c18559103e22cc96047bf9a3615442d486ed1a56047c0fb86cf0b061a2c33b860d15d22ffc2f5863f1116123c40f91bb070615642ae865b0d3e06dc2b483070f7e4f52574c60d1a3615442d486ed1a56160c2f6863f111622248dd876f3086196c2b383bf023e15442d486ed0d9e1a2c33b943709ae21243fb830703565442505c5510aa660a241dc55102e616a42c18ac50cfe17542ee868b0cee09940e8924d312201841e983d707b20a5422286f91356123c3fcc68b0aa213fc29584e30fe22fec5ff8bc9221e2f6c2f6883a8fe31fc46018bcb0d365ee23f8c5eb0c1a18fc445888923761dbc9ab8bcf18fa2f920b9cac50cfe19dc0b986f70eff5d6c2b5c551310105ce56294a531061544c4b8b5930ea05cc6998277145d05ce56298830a1a099456294a53106625c5748b590d16154433b817315ee2f3457d4173b12e529414682330aa22b148cf988315d22d64c3a8d4f1b6e047c68081b702f605cc5058c01060e1834a5d87f10ff2222c3bf883d2376065426b83bf0ad5282e2a88ac5312e5294c418ae916b261d4c498265141a17542ee868b0cee49f42478383141651e4755861119be2f2c2998446a4fb625c56294a5310619dc5748b590d162f3630697eb28f12d6633f868d0b9a154433b8af117fa2fecb2d860d1a9e478417f888b1112224c2868b5923761ff43ea87730e520ce4b778a0316e6064c93e962c95d3625ca528ac50baa1774263853b0a5e6264c49844715d2596c5e48dab1b8e10a462a4ae98baa1774223855130ea36ac6e38c5508522f2c5748bcd0d2e5932c4cc5512aba6264c3a950eb133596ca8757038aa25c0ac4bcac50ebe620ac4ad50f19bd624ec47828cb107624c33f85510cee1bdc6e69881acb661d62c885851801596e2a8965b17f9529633f8677310215444d5876530ea3732a01c0db16ed467e2aa94a5280606340c7805f00c626acc418765233d624ec418764b1230364149988f8cfe1a34126824905e1623607592e0a94b19dc16785cd1af2620ca52588baad63312c44c67f0d1614cc29d84bab10f155410998858392062a69acdcd1a6a18ec6d6519f82c2467aaaeccdf2aba32eac41c67f0cee6202a52d4a50ec9620627486faaf7717cc34d962f103e5eeaab3ccf90aae362269ec0f32acd348e1ec85ac9993))))) (q (q (q (ReplayFast.packedGroup 6 0x35d2186c15502e60db40ab834106160c342d2812b22de569c06e8288868315442b481d32a7a16bc1a093f1059601841ec856b0d16177c2e686770452123c28580a48ad317542e68569039e194a2b4d3f11ae90d062a881d327d90a262ea85cd0ca61bbc32a41cb81ba0864be98341276a5a4a0abc15502ae072c14482cb02aa055c0e5828906120db42a8856927e235d42d783d70dd91ffe60d8d5907f63582376c5dd0b9a105c2a88cef183635646b083fb15ce07f468f856baab635e22b4c15502ae072c14485df0b9a0b24117428982aa0db42ef85cd244e54f495683411ae9072e0ab815506da05ccaa7830d06160c3c144856903ee0d046ba8cef0b4a072c92f817b127515a60ab8155061617342ef954f02e60db414492ad02aa0c2c1b6817312620d040e58d7485130bec2ef85cd0dda0a24115856a8513037c142828906822b645788afd15be2b841a581dd0be65da43ff8c1b198a053c2b446ed83ee15ae1a08d750dde35e20abc15506da055c2b5830b141a05540b9836d02ae15ac3768289145d1bb62ea85cd0ec619522b5c0610aa22f7cace82c91ae9055e4bc815702aa0bec1b685510ad607dcb4986ed12de09a449a8b3492df15442aa8d33182a074c5e4983d0b5e0f4c1eb83d9004a03246828ce90772349c6928d2b006206b46948371023a1ddc1fd9306926b17dc5a28b3b12de2d0a376c15503ee5a4c1b681732a9e0c2c1878af7126a2cd458085a70dd92bde0aa830f061a0db40b9826915ee34cc2d2925e95ef0554185836d02e64acc134893b039634ca506c1f70bbe1a341a39171066515ae51781550bbe17342b58337059608ba2b5c15502ae25e42b582db06da05cc2ef85cd244e557c1158327039e2834a9e85a5061e56b2506cc2b18f2584c657456b82aa0db40b9867f0bbe1a342e6928f066a4d5498d9227045615ac0e782f9024a01a491a85a51afe291a4bcc15502e6177c2e6913312f228bc1408337244e08aa4bcc1f72266055417d8551068e0c2c55b85f715962afc564896fa85a4c64989415782aa055c9da95972265072e18785a682af05541b681730aa2055c0fb81cb00c225bcace830b0dde0d1c66285d50b9a405c32a496f8baa173466f90170ca5072e0fb969303960d1c163916d0de3304465d81fd1969072e8b68cc482af05542ef85cd0aaa055c3f886f1244e072c0c582c704591fc609796608de3177c2e6822b145d055e0aa836d0bbe17342aa8cdf198a074c0ab83372a7a4b3c0aa830f06da337c0b98289124a169a0abc15505f60db42a8834715e22bdc57e830b0be61a6c57d86b130421b520aac5df0b9a25bc3f8815502ae08ac4bc8cbf19761bc4517497992de1fc40aa988b0bbe17340ab822b068a28bc4bc86f106be3054664832716ba05244cb41578fe20554c45808b0f5a28340ab81f7068a4ed45658ab716b2291a506c7f102aa622c3d6836d312a19fc34682b506864ed45e4837d05e91eb65068ea282af28bc3f8815516ba28340b98b5309fe1224556899701161fc40aa896f31160db409c8b5f02ae1eb445c8bad16fa4b045b94bad866e29725afccf12a1e05740ad8bad1a3633ac6a18d3f06c20f0c664879d16be341a5d6ccf106c60d7c6748d291a4a33241e1879d1a0a2d7e0e391f306a629c25aecc89191a0d8c63f4b538baa17742e6950b16a62d745f48bf313f617cc34d92c10a0e22d45cb878f29852d765ae8a150a0603fcab48bac96bb141428089d101fe55a25a9cb5f136214145a94b5b8d6257aa5acc69b2d751bc61b1983b196907ee0e381a882ab0db40b98b590efe05540fd833706f907ee0b9815512de1bc20aac3450efe1fc44b78a0d06da05cc33f868d02aa07ec19382f109b7070c8f941fb81d65a542ef868d0aa60cd40fd84db25c24f448d1806703a25ccc66f8c2b1b820e447558d8d0802274226dc5dd01ba59f481b8cdf1d56265a0fdc0eb0902122467881fb0a1659f20fdc5510aaa091c31a92e127a2468c0d581d1083a337c68b8db7006249bc6d54155a76a1dfc079813502e6623c9538285050628341b683472b6650ac26d987d132e2b2c34581fb02aa28ba0fdc4ff0a0e1414bc68b9682ab154455b85fb0d361c6445a88ad116e1e3c3d5962f02aa07ec55f8a9310fb21f45564b599aea193c6bc47f18fe21dfc091966092f701840b047f192de05cc2ea85dd0aa225ec5ac87f10a7614cc29c8763038e315c2d7988908820f5caee8cf11b6634c46d38dbd1a96362c6cc811f03760fe4069959e96b325ec0b987630d1a19fc17a812302e61fc40b0806100be61124bdc1730baa173432a49799a3633ac0fe8c1692eb06dc0dd8ce892df05c41b68acb2f762ada3f8c5d50b9a194a1b6c1730cfe19dc2c1836d0fe21d8c37b483b8aaa0724932818a895715442a984ab0765205e67385571a191fc655b8551157e161c56446f18cfe1a341408287043247cc37882f086db160c2e681730baa194c40b87f1156e15441b689750b0e25ea1b6c83b039e099417d855127e20b2cc3c92c119de22e42ab87731ab20db42448d690296053c6498ea3183520ee0959234902f05cc2c187630baa173432847f18b0605cc2ea85cd0ca205cc5ff85511806161c3b18c048eff19fc34685510aaa0bcc123940a8de754bc65a46f18bbe1734115828106b515ae2ef85cd0456) (ReplayFast.packedGroup 6 0xf2c0e79185079e333424c81968783097465a8c031972058c06c848519a633a466f8ccf079606e401380350aaa154c1e08c1100ee008c0758c5f0232106a1e0ccb9006212146698cdf199e0f2c65a81b9004e1e4491588470782576465f43c199be32d465c80270f22058c0e79185079e0f046664791890a334c08f8cbf039e46141e78935071e31fc2a8848919ae0ffc0a689c8868332fc66f867f0cee131c36886fb0681097612e8cbf19be19fc33b848519a61bec3688341310e33121a0c5d50b9a55743298ac084bb489c1638cc482e717542e685510b520d0432a40ad839602b40b9825d03961e4424485cd0bba154c1c887b3a80610623c8c551083a15c43c88be50baa17341eb83d50f66281c29986508f6719fc299886a87ab36ac2138d9a84bb154420e8571199a109c6674173815a072c3d98173199a154c1e7839107ea15442b8803b014e17542ee8ccf088e129466983c904ba3a8c6238c7e84bb17742e68489083105ce05381cb0baa17742a88baf014e17542ee844513ae17742ea80a7088a154c0e583d507ae0e4412e81730a162e220b9c1cb07ae15442d688d90aa60e442c185dd245a5614a78817309fe276a12ec0a70baa177c0e881c71a4e343c12e823b133d0f5605385d50bba31ac2228d9b0baa17342a883d498d717542ee8551175d0f564ec83d513ad276e0ba89de8f6702b41c985dd0baa029c222898687ab16142c389db13ba1d8c32841579382029428089ab13bd02b60e587b3015a31fc0ab8ccf018e122466b848519a60f241ea83f5188e33342138459106a4a148074c47818e15442b8841d177b1164a1c883487ab333c05385d50bba154c1c88061079e02942228ccd1356311a0abcc7f182205342448cd6815b1ecc0e594030912029c2a88bbd0ae2055c02d83b907aa4b8407180eb18d614cc5e68c971936327c65584270159325e64b814d1b622d1c6394c9798162d1c6114c6b8b9a177420c86770e4631ac6e1814d1816307c6118c6d89322d1a635cc9b193e329c623c4270af5055e2ee85cd0aa6055a60ec119093224ca60ac1b712652e26345855300ca018c02b805d02622e241c84bbd8bba175405384450bba17342a983cf02ad2ebe2b8917b0a3e111a5c4d78d071e04a4ad381028af715ec5c4850516fd15ee2818507177902b6345867f097617742ea80a7088a328c64d8c9f194e12540638baf0a0615ecafc800d015a20d2602c5331b593006098915e97fb36f46cb849d18e52fc63c88be59b4e109c6cc41758d3617cc0ba4bcd9d8e2f3424a849718d92f366ca849d18e12dce09193a495c300dc0798e988f67029c0e5867f0baa17742e685530cee121407684890f5a334c66b8ccf0f6647647518bf118220e441ff83d7079e331466f8445199a565c2138cbf0df61b445c347b3999e334c05385d50bba00dc01d8d5518be111494a8ccc8f5b12242ee85cd0aa604a4b2c839122be10623c8c429085a364a0e5c67f0baa17742e687b31b122dcc5708c47179a325c07687911b161eb4665853b09b246b46c28413088e1d24214956502aa072c5ea8b7f0a0a27023d6cbcd192e1ecc6c487ad15c2311c3c88d8b01da17742e68d85082661546924791979a325c0768b730f6636242ee85cd0a62332c20987ad2aca1e425e6cb7317ca1ecc6c48bcd1996052c5708c471b1613cc2ee85d51b0a111c21489d48f2330745708c4716e61ecc6c484a51b0a072c6c184270f212b865b98ae11b162f962978d8e95c32f943d985cd0bba104c01a8ae1192e36240a68c0097cb1ecc6c4803515c2325c27985cd0bba104cadb81cb138912ae1e884aa97b7126492c4b73aa6a1ece5fe84811b0e2f943d98c970902361c6748c471992363c2958d8b182a2f6c63580371d463074267928b16e52f6e6c38c1517af133c420879902151ece6028cc90902361c5ed850b006e03ac8ec806b1b16361460a8bd701a2133c4209289250a1eccac9815f188e05246004bdb9b1612046c38c6b17b603946c28d5987922d1a6aac67f0d1634fe01b803b09811eb60a78d59183a565c3d64d3b84560d1a692d565183934669dd92629a1b2aec54e839b151d341607591d89a031544aa04cf1856a0df2674c03515c1332608e84811b0d30566c5849117b656cc6354c058a56363a5fecbfd1995300e0e1824923e53006adb8c1c97af0ee41e483bd17ae361a047c06f0196023a5ffc71f06892ff629c8d8e97f7036c8b64bf381ae45b25f4c7b302bd2f961e48d8497b712442a88553092e12746c397ef1b052f5e2558d82979b1a2c33b8d8f0a7214ec2474bcb849a555a5d6c21f2b012df60e8864f0b592dce03695931b092d7e0d8819496b3355469d4b538b0e16145604afd8c7e4744c214afb8292302a57bc06302c12bc606b8b7695c315542a9807f01da008a56fd371132d28360a593be92f31a342aa867705a64f4cc46493b9276364a49ac935199925be4b783cd079636824b7d3f71b6d24ee6d585651a2124d665c856519bd1bb63768dcc9263360c2ab8cf28ddb34642b28d9c8b4b37346c785571a0515ae8b785698a1654c2144c6ef03a619fc2a88677262a4a64144436d87b20d060e89844861b1554c4241cb983a0ffc6c241738bba17342a9955102af10641c8415582aa528c0b9415582ae05541b6817306820c2c18682890396)) (q (ReplayFast.packedGroup 6 0x1b3c0688159140e14fc2a386350eb6459c1c7c41d0a4d0b4e6cb8c1f029e0ffc680423199d20b4c6cb8c1f04623122169c49109324e946058c73186208c60a7857482af072c2a985cd012e177420c8391079e0f5c1dc80ad1b4230846d58d93023a009406480330382055c49941c1837e06e46a1950519e9055e24884992b6631ba04bc0ad012e03f606880cf0f5a34a403b91991ac1025e04b80ad0baa177407e8ce915c23a8c01d8d552a6611141fa815718aa1bc41ea895082af00ec5708b8b12de055c0e08231105220f422f8da11b2631bc24c84ce846300ac11885870b1e23340294231805615444b188cf0b32014a0e0c5510b2216244b1415780762b845c5896f02ae20a441e84d71b4231346ca842708b1055e2ee85d50076111401c802b15c22e2c4b785cd0aa2055c32989e500a6232c46888cf171224ea0abcae1171615549e997d32556014c0138cee81fb03f40e5809712de02b40e0950502ae52441be810301c633241188ccb0d9e0b4c1c78cae85a725bc05682d317d24a2426b8c7119ee00bc01381b90ef508c6056949112de05640e59513071e052c6d88cf918e64eec118438f8aa2328c6418c5b004e06e40178933092212648bd8c9a82af070405682c902ae324c0a58d6882af17340e082c90d1617740e5809712de02b42ea841b0ca6073c06e8c93071e04745c58da11b6200dc1e091852f1a01dc1e78c4d088a3654213815713a90e3e2ea85cd0396194c06e81cf059254143da8c45006a56dc1c791848837025c3c8841b195d1e460e09505012e0b4c20dc6a5140d0f0601b8d0485a725bc05685550aa636dc3c8811d006e03ac3da802300ee31520e0c09712de02b433f85510aaa154c33b86fb133e2f941e082d31996281c01b80eb195e008c03b8c550f7a1ed411993d31a6607045ee42d3815a267c4b785d50d1a17342aa86770c6a194c9e982d32332086403b967d07ea30fc6238c9687832f9404b80ad0baa1a342e685550cee0f0431a865327a60b4c8cc8219002a59f475583f517b630fc0a58da3226a36c21e0cbe5015a267c04b896f0782052c6d18dc11a8e35a420d81bf059e466410c8cf900ee0a340138c4f046600b49b6956e87832f94056899f0cfe025c33b86fb12de32bc6518c9f191a0f040df8ac1192618ec1678c891906466401380772aa630ca5f2c0ad133e19fc04b86770df603f40e5896f0aaa0df40818cc919962f94678818f043e324a665cccb2a19332600c85d50bbe17342aa8653199246649e994fd071e454a678c0ad133e025c4b7855517ca052c0c7821f1ad1332e50387909993006400b85d50b9a194ca7e80dd050e01a23c8c0ad0396154463c879124b212448bd40fd8396025c4b7868b0aaa154c032806300ae017408983912f1a03f41fa837d22de551c0c6802300ee2f946238caf192f1ed462a4c478cfe19dc37d896f015a281c31a8c3f0f6a312c6268c410da244d261fcca3193e0f0489a4be5815a0564a898bdb17ca052c6518c831a32316a5f2cdb119f234646394bdb8782052ca9c4097839619fc1eb809700c604ac74698450ec649d204bc1cb015a05642a88c47012d2ebe1e4845924d2133a04bc0ad175e154c0e583d707220fd404b8d9317b6074c0e88d4106c6349a04bc1cb07ae02b40ac8551012e30fcc228be50b5930fe0ac805903a607447518b5c812f2ebc056855303960f5c1c883f502b2025c0a58da317b6074c0e8950a97b71544c2285ad0d9e18d489a4097826a02b42a981cb07ae0e441fa85510aaa30fc64b98450b5a1b3c31a8bdb006e03ac04b922c992f074c0e88c6b9a860d8c6944c3f877e00cc056811d0aa6072c1eb839107ea154461f863508be44d441c86cf251216bcb0084cf0356124424c877b2b66009c6314c3f877e00cc08e85510b5a16a40d581cd0d9e135c420884725124a14915945b201e009c61d4baf83960f5c056855118d6365461f9315249a2eba635c0ad02b2072c2a88c478ae25e9c8bd4c3f8c6a072c056815907ae154c1c88c3f1d46328c6d083f50bba0ef422f8835250a403c62680d5245a40dc0e98baf975e34aa61fc0592a2a61145f2c7630a8d2f6e89a8c9f1b262f6c6374baf86c635125c7c8d91856308c609811d037224ca5c5c11d022a31c25c4c63b187e109c6934b7d806600c468749db9b560ffc61549d78e865aaca07457587fe15d24cfc11d126b046c6a248d9804e009460947b5805a02b40e585510f7a057c11987af0f6a4a149f3841d0ae221ac915802719ea403c679486b835647cc95547bda50e55ba3d6c0d12ac11e466578dab18f25b04378cdb72ada366a20dc67f0cee1beca9c87bf15810f066518caf0da23232056c1cb0f5a02b21a0c9c3171e14145c5425d81ca2d1a0cbc55116f902b60e580ad186e154c0cb83d7072200d42ee85cd0aaa12142448cd3199e10641e480d500ee008c07580fd01fe317c9169523023206ac0e381d1196a32e465d802702c6034c20d419799be097465a81b9004e00d466783cb090a334c0cb8cbb2aba0d0406983c10f7a57fc62f80eb23b201dc37882df197233c49ea43c181a620e42448cd708be0fd41ff95b71821065e66780350aaa154c1e080cd182201dc01180eb0efe00d42a98555199e0f040668c1100ee008c0758c5f090a334c12e8cb5180632e40b180d919be) (q (ReplayFast.packedGroup 6 0x494abc941e97570a8c366939e815b00940564aef95de28445f7850317552bbe57785070a0227da1cec79510463644006839c98b7009406687789897058cab985870331311e01280c10ed930fe23586bf24c130ce38682a529d530c6030805f0b6121d63598611073616242b38875085d30b6177939505e5307e28d8a94982f0f0c1e590d09827146cc0b4c0b88c6145428294e2981318444308833089e4cea1efc3df0c2210ba602c6bf0d4649e2100c5f103ae09ac1004be997d23f641ae8fbe97d30d8c83d4be58c1207ac04c822a97bb1b049f84bdb83e202cc0444bcb900649243b888b909f616ec38b4b8f83de096a5c4c03725352bbe4e6850517292b8630086210b4219424f2c02907f60f0c99349db8a460eba4cfd7f5286d25be28a915892cf0ebc9f7494d8d8e5aaa497c6bb249d24ae36392069253118c27d49278d8e0d5493348e38e46181c19f48d985560be2468c69f2715012e0258ea71d52109475248cf8d5652322e4c7050b9123362f5834f0c3a48e48e791fa91970ffc82648bb8532501a3aec2990d5e501a392c5ff0d421d7439248b186a2077445d481ba44246fcbb247cba4ba1cda3e2c60f0c7d024e2ff80928af307bc1a99458887b183c8f042c78d364bca147c6bd0b3e1bd213ec6a309d21d8c37a42578c1e17b4a674251869a5222111d3b50556484c0d386cb228506762a4928c831317e498640b985324cca050c6090455024e3ae97cc81031d7cbe6403d80d2144cb5395ad007600dc289920511fe145c482402b806200b478d8eef1cd20204015803d1bc2024c0508601230601047768f2b03123bdc0fe892b01723c7a0c4c0d9051d028678d82511e3e00c47778093010202848c18eed007a37841fd8927128a07f42ab8ef70c963caa050cf1f012600f46f080311dde3c6c8c180411dda3cac05c8967129a155c2bc97a11e25024e01e8de1010200c47778f1b0c12180c0208f2b012615e478f80b91299024e04086091e365e847898f1f1e3600c477780810c0601047958609007a378405c83fb129900f604080311dde3c6c78f803d0c12088c3018eed00823cac05c825712cd01060e383d30aee16b201ec02d2b0239a2015c02d1cd200ac6f080d5007900ae01581f71e1a00b473480311dde095478882491dee07f47768189058e0d74781403d805607dc01688b11cd100ae7868081005a39a40158de101aa01dc112843d014100ae0188eef033a00b473482551e22092477b82331e36001401e804100560d841ae8ee51e06035c097806922d615e47958f1f012602e413e4579879e3c7c1fd8f12887b00c477781a72d4e02040198609125e477449442578aae09467898245879e5e82040c02d1cd2020406b8ee501b23bdc0188eef048a0b641b18f02848b00b4734808101ae3b9406c8ef706c23c42040c02d1cd200c47778f1b18ee31d41228081087a455205cc7c50c763bda040c0b9003a006c04080830af25bec1d84245805a39a40188eef1e3631dc63a825104ae091405b47c58c6a00c4777802d1cd209240e198468f7b009401695448f6b017c031952901391eb606394548f231c243868342883711e42438690839708349a7404b8096435421390ce809710b421490ca808f011c09480bf02c1011e02380fd017e19fc3468ccf018e034c61b8cbb1806106a023c0470096033407e8ccf0a7636b2025c047019a03f433f868b009612fc6028cce8097072c02380c1019a03f42ea85dd199e31bc6258da10aea14b46d38441009515d604b83832a69012e02580bf09ae4c0464f41cb808e0304066804b0aa2154c1db8c6f1896368421d8da709ae33a464f40479842031c6048047183e072c07e8c11009615d429d8c2c8aeb30a46058c2309ae33a460644d7892e09720e5c0fd1822025c1c1868b0cee1294296848e808f302c07e8c11008e127424c84d71851011e04b8371181630840638c0919d230340728047185210940e5404781fa304402380970a5a309440d84d78a62308a07ec0fd2a95106e5e582f88773058c024957c8397011c02581cb02110b4e1b8839c84631f2c08341cb8f3e208c1ce40978396121404b41579b6e06e467b40ad8eee4a0c0a495cc812f072c2448097015a05640e585dd0b9a15442a9841907220f5c0ab82311b6e36c461183ff029e27244e38d010a8e16144e68763139508c6056815701a2072c2a985cd012e177420c8391079e0f5c1dc806700ca047411884cf1086211c94187c5104a0b4c20d84d7029e052c60f8c0d183600cc8b982cf171d135e6128d97004a05240198ca71ad248acacb81bf1a8d106e41280d109ae106c01283ff1b2e00cc91581bf0372351ca828cf88837155460f803308362e3a26bc5511392271c2c2845e85a702b406881cb0aa617342ee841907220f5c1dc805b0aa23aac6e08c2b13b627244e380950a122bbc22f4231815a055c0e585530b9a025c2ee841907220f3c1eb83b900ce019424882312b661bc2118c5cd0bba106433f8677046206fc0dc82d309ae1bec6a3814f07fe34044e644d7aa0a4aac679849905be318a169cc132a0a305a118c5cd0bba106416985550462009446c841b831a0b3c60d42d3806654ac6cb8c1f05a60df40a786a511c508c6248811d01a217342ee841924561ddc423928309ae1b3c11882d3083655549f88bda8837) (ReplayFast.packedGroup 6 0x295455290cf0e5a1d7c2708763157a1a9455c858329be5004513827126aa0d4c51f50d18d6e1ad454c86af15761ab415a90d10a260df40a150d1826a1ad43578abb154a433e35a8f2b11a31d7c55e472f8d5e1adc35a8abb05561ab4334866706921cbc94790cf0d422a649c392e514aa0cd44c78135154a1d7c1a49623144e234427f85032f9a181453d48d1953213dc42887ed0dfe2abc17d88d0a19f1cbc35a8abd069e28fc9da8135131e2a94795c65b0cce141479542318e2e1c542da865b2445003e15194be801706bc0078793015600240058230a14f496cb58506387c2140c27a431d8cde0c7239cc6150e7125960ed860f04ee5d24b2740b98a2602e44b28abd0d8e413e3aa94830b961d224b2c0b90a265a9c3638a3f30662ae42f6896515761d64497937715160d241aa851514d22a64b0a84e1272629524b2c0b90a261b1cc198ab90d2a5a9c51f9843116a2184b1a8aae92bf0d2cb8b40b98a2602e44b293490c524824b53895f14661d643ad8a6d14d61a54309827113061414a00896b8b22299a4afc96b289e4d24b53895e9b3f04e428292ec92bf118c1a487590eb6257c5208a430bda50b44569215229a25fc09c85052d99257e1a486290d8e257a4b5d44f06924d2431492092dfa5a9c363875b12d628e4531894b153525de1f098490a0253924b5d1f92ef611cc0d291ff2695259605c8513289e0d249a4862924125a9c36387550eb629145378ac32d220774309899502725b5440087e32d5e4f6c2f78961814e4b1c54040b98a2618a490493490aa25a9c38580b90eaa1d643ad8a45152229bc5638ac30a2a4a8454f89399756296a05cc513289e0d249a4862924125a9c36380b91272145451b8a610eb6252c54640b98a26513c1a493490c524824b5386290aa21b1c38587590eb602e45358a3314da2eac95b8a48817315444af8a41148625fc2f68695175604e405c8a3092bf252c4c8813912bb141438f494b83ba184c13885ed2d5e200445a978b12871984c21493994722a1453187590eb62a7454d86950bda5c5a38fd6d524922f2c45c904e8b47418c38f903e833f067c2d192a2802700c40098e98848345440ee87010bda184c1388717116a22b445c87e310c221a48a687732bae0904b95972d2daa0da41b280c7084606ccb6e4937a2f61112496c26b2ce5242e38297ac91cb3f140a590a6870348341c042038be2080a46fc3e12c91157646f855c91c317e486848df9b3e241a46ec615237921b62828716905b1a8c27487590d761be2402c025004e09dc0ff47db869a471445f87fd0ede1c54330913e8ac317cc2b093568abb242c48d855d12c2528c56087db125a09dc012802703fe1f5c40f90cf12d51f6e28686072f960cf4a4188e1127a24e44bb834d100a5e522aec55d0ebe46b430388e48abb528c4a185fd09d21d7c96e87db12ca56342ae886d105a237a2aec027005244c42ae89370b060b2437e47db804a009c13b81ff0fae1f6c40f882d219e17f4012802912ba4ec446e4943a5ba0094013894b04ee07fc3eb8943103e433a46fc0250052252c46f895f223317f49d850cf8bd6433a887d19522dd4346012802907c2140420350cf804e00a42c2855ca0f7143419e50578a0a1c5c8d497b4a09f197c38a4d9f8be64b042b0cd9f004e00a434d8560840700940138202811f032c0d79291011d20c635c839b0c2e14541f18463106210ba826d0e307f6391a81bc70d0281405e2748e178ec64e4a465ce171196415c1fd904e919710044654e179c3638641fc8e169fb30c9c1a14c638d120acc15881e9270122860f7870d2cae098c12d807f01060a0c32688a10d1a318a795d2f709ed3c7ec0998429e3718c431481a89e27045c0834f11823212642138bae9def11aca2f42438696090a3fac1390fe905f6013817c9b0f184c6c34eef8d96618a776c70122fd1e76013879c9dcb17acb5a4b1b8d2e2c6a763c70522b935fe3128d7e9ad317ac6b443df889e0f7a754c70d26bd1eb601687ac93af1cec4eb489b8bb2226a753c1ad28293a9628197c897b71a54bfc42d387760b4a1f8c3f117b5088e1a982229d3306b4ac84db18d8a61da1f2c46707c9365628796769b231aac9ae402b805e00aa6c7c60129853636355931c9b171984bac417d853205f26c4c7072d35361e2f8949c9b0b06d4abf4d83abde04fa6bfc3e92e3d21be34b886e9ad3183491c4d458d9658fa6a1c6112f2d34ce38097009a571a5ca5b4d278e0a5bfa3f7c6990fdd34962f894a89a331a5ca3b4d0fadce5b5a682c6af294d340608c932099f300a4acf49e58cf25252006c3d903a24a02003c2cf2fa100161fd80070f0e0244002800d13c933de355919a99e70854afa431b8ede1ff414c94350b7a0c6a678c6bf273d332e35b961081ef0be417880f72c7933263509393067212043934c9b867244ca64bc60522ed32368c5841a90cb5d7c432947299130fec7f04c838a0e4be263bc11d02361b5a63ad4030a8d31ce97f84432b0e5112637d7b725de18041f486250aa6154404b95d507061114b9894f32aae0a04ac04c63840e4ba2272d7b725de074431283e925921104af480d907a645ac33b868b0cfe611427292cb097d0a2ebdb92ef03a2180431283e92e66104c06e8383012e47dc90b828a887f10fc21c85e682bf04740a5815e97df)))) (q (q (ReplayFast.packedGroup 6 0x83e10782209d073e7479f8ff9200a3a0ca0d90089f7b04b48d04e059f3a38126eac7550c6a131c27584e70a76121c23c84851f7a08641128dd505920b0c8b185a9119e439e7ce98949bab18d4081917306860084077940f2e260ebc8b193192be217742098dd49f7b11e431a90e7059e3ef446785cd0bbe08aa816c6350b523e747f0cfe120593ef631a90e721fa121c23c82c322c603fc16484eb0e16131c10d88cf0baa19fc3a881111f7a4c6c9704e059c0a401480495af1e7d43f619b8140a1cf11e4243853b09d61cac08191730686006407783572e26458c98c80bd2a1216a45038c551b8e32bc6e0941b1b5541ce1b1836120e5435e23b88ce8db7182420c46d98db2196c36d5047881e0d0a5abc6950d361a745ab4fd7a08e0d741b18fd6a08f411c1af8faaa0f309dc962506f86aa4ef27f1c27704e22b3275bc5d128793a3e8158f491d1e506c81443818702008a6fecfcf20de0d8c81f4dd5a6423ada60bcdd51bf92fde5fb8c1721ce0eec86b4fe186c20d8c83c4af58b222bd2041c0d91c3209fc05a80bb003a020c782c3b32fe13bc6616811502363bc431d8f049d6f4c9c7ce83b51d6e43f4873842d26393ef6126877f2bc937560678dd49bfb375406980cb1bf901fe03f84469f3b3e745598589155d305e1de8c1697ef164c2cd858b17ed3e762c8980e9dcf59ec8884ed98ba66092616c11502363bf242fc6c71859147652882ff15510bde7f28fbd1f3a0bdc76c863b1dcd0bde017811705ee217c28e802907f259b27cecfa90c76401228ecfe31fc23cd4279851c85ef045ca2a82f71f394cee1388a37089e28d2999c271306d4c8698e844f26414c9e31783ef888e110c1f783b2a64329fc53d8a79163629d298eca9115162a3c5268b5b15114c6e48788ff123223f458d89089cef033c73b52ada55a39da98cc70b0e7a0c8e1918690a55b034c9564fbd9f4618ec7de5315ad8640fa986c35905dd4c2e04b8da308020f1e0138557078e546a1bbc24506ee4f12902c7bb0301412601c81c300d140660168e66800b0fecae780050f0e165440c838a9d2703447494fa78786406273ec3c30711386601a920496bf058c5af4dd59baa03240688e189bab37dc0668fa69b9f375473e80cd018e373a73ecdfd018239f26eac0c901a2030c6ea5043a04e0d7c82146f78d821bda816d02d06be4122983c03501aa01a2749c0c31d7139de9f98e771d252bf62f6869515f94bb613b827115a14b962e785e108314b3e960869b27b94b161388ad4a567099496f52ad818a39f294dc5b12dfa01a294cc03b079e01a260ec02f18391b9e3738110a52b1804917529180524c9a946c49912ad4a2e344867d05e54a1e0918131097d43661b89018a19b17342ee8416a09b264c0468a2a801708ec0054e419c8241348664e4187fe0fe4720475382321e9a325c64b0c0e0a523a4c50d0ea61aec35087230e4e172c30396270e9214c437c830b2515391686c92871cb60fe4722528b86aa0cfa943c3fb07fe437a86cd0d91c9e100487d52819d8a10a42128eb0a4fb0f0c002438d871a008a93cc2c122e149d635585510d965092933d1e72395498e316938ca4c317ecc2651838792097277bc67b0d1e123a222c3712b7d097e2ee85d50889021603f808504bd0de61e6811d1265092e77b95b2842f05a4125803907ae460c10b91e706f103d607a94e68ce31c043384ccb85321a74665525f8d564d82118d33d115a08c292cd8412d95493e23586a709b2459a926c2650f89490e2e68722a47304e4535523795be29c2903c6a10a1a13a4a4b520581b201a25a5c60f169536261f4862b088918de429885710561f6492484052d2e18dc6c451f98072071c0344b198c2618443068b18a3e7145c28c89d282871afc0a14e0b9eaa3e1c31d8f988bfb00a401380251c1517260ed85fd0b9131be35582a5067251b2272c4e518de5daa8eec58323a31abcbf1519f8a0a4d0a37bc6ab06161bda8c2c355289545fe1a797c104ca1f2a8b3c691091e0e0c04b44938d6646ec42c93970ace124c369515d8d2e207c42c855b0daa05c417d94bea2b3183c0ed8277069a4bac4b29409110e5a8a8aac5031f2544fe31681ef06a6069c9da82232cae01fc131513783b6501289ac3c50711434614c819ca19f0d348e2913726153cae30a860f26e9360636686cb22f52c4e164837c91a30094065922a8e5f17bc43096a310d1134e08c84d28e5b09dc1348b128e4b1ad439293b5147e18743968abd0e5e196c4c786b71532433c38a88ad22361cdc28988b510c21abc55d86ad298e138415586770bbe1a2c19a84bf05b61be437d87630b06578455c472d8d6a1c949da8a3f0c3a1adc54c890f0d5e2aec15586ad0d424dec19d898f144e2a9433192dd14f5198e0eb83e12e3617f43ee86628e4b1ad44c786b70d6a2a6439786af15761ab432d872d0e4a2af44688ab90c1e3c7c28994c70dfe050c16d8d8091a31ad43578abb026a1cb43928abd11a21c34552865b0e2a22b488d92150d6e1ad454c866712ee3cac4558a7b0a26139454547258d6a1abc35b8abb0e5a1cbc35093ab144e2a648688353064e44d43928ab8a26b18d4a5850d19b025312468c4ff219e2af4be68605154a140c53d472d8d6a1abc55d872d11a2433e2828aa48e5b04d435b86b515321abc55d865b21a2) (ReplayFast.packedGroup 6 0x13a4025820d094a37cc2a88f9d1b990836363820d08f23a1c74fcd9102813a1ea7a820c9be70f64af8420d841a14a47438745090a121c23c8e190e1637ca743c5290a62148c274804b24963a1c26393209d0f18d4025924b0b52492c72f8f9d1f32052c8054e778c1208442f34e5987d257ea71dcfaf06be40ba671c60d0c2628fa658cdc319c6052c6584df38d220a8c7de4de99cee4ab2062d05b204242247908eb90017031400548318d421c9a1a0c3410a0e0d042818aaa841b14a427488310a26012cac5820d1bd11d1e12691a2841b139c2758531009620c431a84e91c7637ccb3e953301ba582c10e820d22a6496c00c96650e8e1a34a5f81028e8f13a429884eb09ce38ec02588310e1637ccb3e953301ba087482496810e8e496c1774e3b9062012c17b81730c6a11e471d81d321fa4a6a71dd2b31f5e3d540a5906485ef0bdc705814b1ae937ce0a38fd0985b051c7e548319c7613a4273863508f2121c61691f51a4614c429184810096131c4188f9d1d0e39646f9814f1f213a1e7038f41029a4012741c10301de0faa72cc1490296396272fcf9d221538ee31a84e900961c2c71d83d90b5205cc3618e4f890e2dd271dc5310096382c294852300960bdc6ba814b08f2121c2638c2d106138967108e5f0c76393a6f4c993131626144c492f5132920c64c38e2513162624418898e9aeb43ec832863b2215348e10c967c97ef09c4aeb4ba78c6a15446918d3496375c2c1a242f7a2d23eba025c04b08f2121c096852309ce2c6c39e918b0e161a448b182f6973f586c961807f827e47fc03f4b1b8096535c291804a8f7f25f4b33898e858340ec7d2814f1c290a9e1f480838c0a1062005c117001501ee7da90732085012e04195bb025a121c23c82a70a5e012c041958109d201ec24086350e5616a47ce90b121823db485e941b1d3d01ee2408485090e012c385807b1db238645ba86830e7a0cd43aa834480f711e42438c2d0096020c31a84e9014a028c9e4967d1862006403d87552b320d14b8590e7263109fe15297be810735d4041827f1aea120423c863509d214ec35584c70f7e0b048b1943b1f9d051e0a38e3702923da23dfc52f009618d46f4827f08f214ec6ba988b119d09fe363827e86832a042828a7684ff012c3aa834509ce14bc23c8d750d5630b41108485059e17f416495b3090218d4274853b0e16131c5ba9389008e54ac14695f117ee55744358ef104fe541c7ce933b06821efa041cb1b082243340414b1b9aea0e0c04b90d695df053c81d457b829e38ca1a0c57b15de18442278afd06822e9c58d8b9e9aeb13a4025870b0c6a12040968103004203bcae1853b09ce1d541a38d750d8e106a6bad509140e57c46ba4e25930e113c4c24e198b9a17742094dfd86ba3e926f4d6a705190e368f3838d07013436193834499f35a9c992496f86c241d2472c36106c63892105c21b0415012e29a804a88eb0f5462a42a991ca25fa041c475119d012e385804b0c5e139c297848708f21214041985b2a6656dc99384470aa21b0c8b182a91f79020e23c84870e16020c4b785510d86458c0708fbd0582003a4b7c083009613ac297847909ce4c9c17b896f2fe20ecc01088cf0205051e0a7814b1bd1020e275852f08f256cc242848700961d5427484e70a761c2c616932705ee2dd439e8083028d2dd65ba841a85ef154c2ee8f04828f18bc20e872b0ea21a0c1f582c9066e0b3c75b97f10766051c81686350b52461c60b86350b520bdc7da4c2d8e161544361916316eb0b0c7de4b1983a238624b7c43720125fc422196a903923862472c995131e26044c68585133d1d06aaa8cc48db3129412f404b89d2012a268c2cf04550fae8b99713068508be2e685df045d09fe6d58047184233d4616930a809714bc0254227841a08742f3404b84fe2dd4243985308f204b4242870b0c6a139c29d804b0aa21b0ca27933122c603848ca8349075e0a5c113942f020600746c882c12066017c04d85b31bfa0fac4c98ac7151e2aa454e896f14d90fae2c88a8915462a5c53c8ab50a2a4bd2025c27f16ea121c385804b281e089c0a286c701c105162e685df0459038609691952846106a04fc0ed0289012e31a85a90a76139c13f812d16ea1c2c39584c701c23a0c7ce931b26423aac025873d1919012e395853b08f204b431a85a916ea121c13f84e701c23a0c7ce90b1090a0fac263931b0442614c75588e51a1a1344034804b01325a847f09315214e1b6458c933b1d0d012e0d5809f20660fd4a1781870095134687e902c87d73e7431a85a9044e104471d8171130a263c4c68993262a51c2070d17301da4f0c11380e1030e3fe213fc12d08f2121c13f82a7a316458a13fd35d281e131c990872b0a7604b4ad9863509ce13445ba935d01ba4124add8e83043a08843aa82650e16131c7ce8d75263601a492d827f1632239468682a72b2a02643a096a10c7e222c42c86d906be4262153c12d090a121c385809f20660fac177873d232a106c08182a70045012e98e815d02b633e402548e591ca3dfa9aec63509ce134429d8b75098e3f3e9908e3b9f3a3f3c71d814f217940ce819809ea643263c4c68989130e2c6c4c952c587fe57ca87ec8cf17bd40262e893689ff34b0c0344dd58b2216245cc4b758a5e3752500c63516ea2802110c3d10769)) (q (ReplayFast.packedGroup 6 0x11a613b907685730d2c4a540138b121ac42a587070d320bfc14c97e327564c7c44f846708d21ff43f58321057207840ef8012a7571a64a4c52f78a0a4bdc3fd431d863a5b323fdc1390a0a1fec2dd84f88ff71c4c45692150272141427c84f70b8e19bc3fd4241869609028eac62b2ce12246bee889123a94d9e2369366977b031c5de5397acd20be29cad0b91e1e125c861538d9112224c3fe87d50ee658b2604c5ef18114e2e27a814b09f94e262c1972ca70f0a6434c85c58e0e17129c1c1392d154dfe23197789063238c4184f578cfe3d5a8f8c6b7258217cc45a88b3299e21dc42c91f0a6f74b0438985fb144947c62c391f130394dde13893758b122bf28f8c4950da519c634e867080fb029404e840b0812180403e8412a2a345448f853718d2a536c9dc536d88c625da725cff51f06052472551278c4e0a04b2146638cc6140c89353698a06237a9b0c33b30a54d7e1a695170e6d1446c1c97432e350c461888346854f144415352bd9c7a4af485f535dafa60374a6494189a930d8c6a4533ba5020d0a998cf6f1fa2052c24090bea6334c642ef93190d1a0cd2993d20d29a14c962eb85e1088d4c861f584d116354c6e9f485ff0c0e0a3298cc6a329a24c561559314a19b025c1c190cca62b4d4c19a4f578cee1a3434591669e9b074437d4f498cee19fc37d416b82d662126ecc06f00e637621c6c38d06c20d7c7a4438d9e9a0d8c7ab4331a8ba0cc40fa838ca6171b0494050f9879a0f2487c46eb8dd61b8c3484fc18ba6176c3294e7b806600b473d4dfd9f8237f47d8509ba136410297fd78511394b6e85d8fcd029e38e2967c46320c53cce2c88d8c9bf737ec0a68f32a57b053c7e852b38232047c76d4eff8236045477f52ad823a0454791527b8d02123a372c67324f51b7637286dd0d214a6e03097aaa17b42f456252818d565092770c1171dc13cae7958736a4fb1a549bf52658d5e51a436a525b8d2e1b528a5c60f229613f2868c70721a1490e307888ca467298c54d8a752006288289bc5ed0c1e44da900c5f3299d47d630a83138bf644da188c313062147ce2d386f483cf079c01151e3a83e5f628e9c69b299d473e4c689930b0e263a8dcc603240146c62e885d90ca9461eac080a300fa111a613ccd90292309a7dcc099071930861a792bd224925be687896f1f71100604b840107f230820b9c5d50b9a05cc32851698d5e0d3414c978f2241236615588d905e5458e3119642a2b304cc91a48d982662f7c4f3917511b125be687896f2e11032e8ac8fa9019638028acc0cf0192386a8a9c0350076110a141c283050a01a287bc28724c9439e1a6834f146543761a78a44a1af1804b9f50d586965e2a188c31100d122ae8f58715115a485488d88aaa17b0d341a78b089a43025c1c1954d19be36ac6158caf1a4231e24b1c6ed12c542c62f594ac840f4b6c10343238f220c8c1a1424f849e468a853c4851c8942662f691d328f521362f6884ca0ef17b4af1947aa0eb19ec17850738c1e183455f506f86e20eec1d0505987d24b6a825d7a9158d410e072952ca06703cc9e14c638d1a318a816c695280140ae066927c9e3f183c78f40f78d1e03da5bac67b16e940860e191e2a01b1c14b90500b8be64b3a325c1d10c9524b62f8892ca00717bc8ac4c47805a311a60fc519183d3fe61a99232835b06b49fa4fe1869e51ba36cc6d91d6d3f5e29194469f9f1b1c8374fbd8c4a4bfa69ec0351a793eee30996ae9f6b0464bd94a0d8d3a2832625c1b3189502b606480ac8ff317cc3fc4979806e25e27c8c60d29a51b26364966a9eff052c0a48c249c87390c0a04e05ab2a38127a0c677248538ee21490fa97d32fa471d904a9d6f17742ea84469cef0f441d84e438e1a4e0a702ce770139375687f943f20cd2f8e7028eb723712dd6344868d16e92f4e72190f71cae0fec86e49e39fae40ac83b83611f7527864f091f313aa146c4f149e193de27ec28a89e0973b37545ce4bbba81e5564adb958107d25db25dacbe31776146428b8bb497772eec28d8bd29e0b471c8e787c49c0b3adc11585db088132b67028df5195a518a75ad5b730b656026bacd751f05390e75a8e4307f2393275ac3ff08024352755c5cb0ba6096a72fce5f01a2033c82c4e5f9f56034c7fb4df59bea397c0a5814f1be1397e79e814d1c05389606880c31d69382e7e68f6b029642ea702d52519b532b666e8dbf029632b26face571f1e05248014c959ad6052c64a457ba15a15ec7e34d759e9e18ec7c849379b1224da644cc891c0133867558cde997b334465e863b19c130c62f585f114492e9e8c582f2926f0fa4a22893708212e96c3890071cb605247c9404b9e82012a5cecba51739083624085428097012c2408f048097012c06f812d02c1012e025820d0902150c6008ba6813f01e404f4ba7974e1204274804b041a4d2426386350b5230c48c28140986338149908df51cbd2e9e274804b041a04b40b0848100be2e9c23c84c702c218d49a48c311c4a35d47bf814d1c16233c8b94fa59aea38940a68e0a885b10b48714ec5a50253747624f99818e034c74a4f7fa6924c827b6c50b0a853d06025820d23613c16106804b0a853bc606580cd20b53ace47186a70685238e47183429d0f17b42f789ce9be706dc0d8900c894b17b4af19842885b10b4759420d8c6a) (q (ReplayFast.packedGroup 6 0x219c294943490cf304433f86770df204ac433939322e5219e33b8c110cfe1be409586f503a6219c60685d50bbe1a342e68333059246b41a3916f25a2005c9da829324ee43da149cae90525219e2748c1122ce32c42ba850d10cd32c675185470a1654ca433c677182219fc37c86f5181a17542ef868d066615d416483470ad60c44b218ae8862317542e6919901ba219c10c801524ee0c42608c6850a5650e2606c67f0b9a19dc6068c110a5614a437a86f90a1646b4a82927119620374673d3930ad532c62ea85df0b9a19541148ae9014931fe0da81af19cd30460a0916719621a14a1c4c0da2ce050460685290a561d0433f85cd0cee1be48d69270981b30346088cd7029a31faa1cc52f1ead50d634284e91ead459e33f868b0d1a1a1433b852d0a62459aa18d661285f19545744cc79fbe1ca20e5c0dd0396615a64acc95198d3dfe23d82d4994f016c02c9844981b3dfc653814f181931966328cbf022e317a632c1150236319258dd3332ded10e621c86252bce19521c0c345163607cc1c050cb8792432a9fbd3f7200138460a48e1099cb32cc672814b1b89191632286492b292dd63418b7483532f7c0d4542b95f24ccc5608a29284b295cba38a40a4071abcc3647218e42480a9cbd39705e5021e043813e83530bbca7c81a8a8470174a0cd3a51f9d4d061de839f26821172a0ac6030c465474b404ff1827229b2770d4ff1dc13bfe05e97bd017537fe6ff8f891ca339447fe45af8b5e195a770c6a71fe1241e9598eff1dc23eda2b0c9070ac2246aa03d40714d941368268a7e9e73334c6518149184537fe6ff8ded029e3ce26ffc14b029a37faa03c1391551217e42f8063174d094e129843ea80b00648b7440b8a0a3da211cc23908155006357949b0dad4ffe1e196e508bd4fce21480c707f659b27dfcfbf1ec20524716437b83d24d3a112c2252b2a4fcc1bd8022a563174c9584e5182923942811cf2920464254832800b1d854fde7c681491ca94fd6a7f97c4a7cb11ac9f2503189820914247501d82da5c8a099c1332d1d07ee2bb81fa878f06e41e34e9b86fa050a709cee31bbe052476948e587f62eba1c0c1f5070108f64728e12847308e411e423ba03a40c411d8e9a86571c3419553f3842208942f35079a0f22b029f7c3c909ad4f8e25e803b27c53ed63398679097d3d360178fb49bf708644338f4d2f8530b661681471bf54a267ea81491c7d3f7e30386052c8d3abe1e483bd21d510b6216842508523aba31dc63b08bd3a2e944877b099e00c40168e8a9fbb3f7c7f983c51fb93f7e1e483c31fbd4ace08e92b2a7db3f249f68f66a13b0f2484e52698a1a1d92756c4291d59432e1df83c5219513561e4845924d2135284ec3c52139398e017802d1cc54fb60a48e349d1338cc7b281491f8d08f611e8e88965b16242c88b2ca7cb0df424084bea7b70f2449944d587921352205d4fb1d21072e06e81cb0815452e09495a0a23b0d0c1a3971303e61a341599266a0530bfc3578c20972b1abc17f8299069a52bca204b63972a49645b15027867653227d4c34f24624474b9e4c098c521b0c6044fa384424f6a40dc6af0d2a206a747c33f29912f4634f82ff24c92ee6231914a9123140c4484bb3884e2ef228dc51b0a32145c5d9451b9772146c5e84df79c263e8c0a790289bcb37dc747814f02963792747cf4f0292386a6fbcf2f1f5205346fb4df9ad0e37e40a7814b1bcd37e6798814d1bf10e361c68f30962f3a3c8134b15962e145c28c8b14a2eb0be417989e722e91cb63968ae295ff2b445938aff16521fbc5924adda24a231c3b9834f18420da4918827115820bfc56e52c98a1a5cba8d2c34f2e7a469494e490b8c4a560496491868c33152c30c890aa7bb21643b997e32fd2160c13295f6969f1a5434e8b4ea7b749441db4ff98d963fe29ecc601083146d61cd883310ee10ccbab91b4a7af0a049eac6272f5d48c61a79230a6df13a49f24ae591064ee49d38ae496a34ee49b78b50857b022c15e822aa64f1a8c99353bf905211729dec0cd2cd94eee9eb9120a763076cb4b87d3242a45348a246378be2076c09c937f0a060f840468636a4b3145c92c53aba9ea2e929c3c5f104d6075c10248318bfe1d8439146a18d4220c29c1c463270e4dfa9afd48f01160f7420c466d8c360f8c28c81390cd90ade35982b6a63f1abc86744fb8cba13ea2c5c58b177948667e88e3d02923dba810d02103a25ab28dfc3d10885454628b9816a0ef09c42f78fba97ef07741a58bf698af0a04afb8c572ee93b1e34a86d284631adc282851708c608c26a1c19327fd19b6c20982d26bd19ae282866582725dbc1a68bcb225a46a418e45c58d825fca27dc66b0cca19b42e284fa90a336bc8df93b88d731abcb9e4639900243522c6c50722a1127e8be83b4883f09c4120921930090d761ae96e2872b5dfca6a984283bf152c38085ed0d2a1624358984315fa22d4459887710c22164b7785670c7a5b8c36981af072a114c20f811f0ef221a43e681dd03be0652228c8ad2236490445a886110ee1ad42b384252f3907861cd86170d72152c231851507c61fac4298851106621dc41f8433085e350c63e849f094218e4228858d2bfe3b1c806879303c202aa4a5c50511551fae28a9382856f118c09c8515270e4e0a0cec8590d3217ac2c882b70339) (ReplayFast.packedGroup 6 0x30aa2d6c041140e3ce46558b5d09ae2bec62f44d58d1619fc25f82a9008e025c01485510aa62f3caea87f92a562f343b689330f32334c638904319450a4e01982930a16348a149c04105261f0c0c7852b0ff213541e0807705cf3adc1e0806b032e0c440208097005219fc2ea868b0b9a56cc24884bb1416194c3b2875105ce30f43c9893319a513560c7804105261fe40cb852b0a161a2c33f84bf05520c4404b80290aa2154cadb8eb7076e54ac5e68933150a2fc46264033862201042a284d50ad6621c2d387c30b5a33a46e7877f02424e9424884b50066025c0148db91a0630546a845ad808213542b585a70a8a1dfc2ee85df0782022406c988f2fca02ea2d3c1cf27e115ae2b582478592091a26ac50b09a915ae02085d50b9a154432a85a91a6a549c56044d5808217542e685511a4619542d48d351582549c149c2c917be15aa144c8171a2d0106274804083070fe46d640418512355401d80370082060c34288db179a14b47ab428989d215d402086770cfe169c3428f57051214e40204289808214b4020867f0cee1bd426a85d525fa1774020828925ce11040c182928b4f14e437c45a58b4a06fc0d98d068b4b353c0d88d168ad32d6466244e3812e0e0c2a885a512c50eee04b83bb0786364a0c7c555043e0b3c0c7404189d20102149c9e11b9100ce0198c0316f9023e04b80291aca324c4338c1b19de347c68583c503fa00c404742478bbe17349138d3a832f03f466780d31975010633f868d0aa219dc02081970df23d243b18e8d15d2545412380ed1d4647640359173297e0734adc85ad19d2097c3ac83110306025c34586851eae14ac27185a6848f19dc33f81970df23d243468041048e52fc0e687630aaa60f42ef85cd2a2a15a4116829301fe623c97045698d1a52fc2aa93d33115091e0cb8f490082060ca918247032e3d2433b867f0df21d8c5748e8d0aea15a40814417812e0e0c66287ff18361e1464941978b9a0104a828197045e025c1c185dd082e060c3ff8d61183633bc43389c7133205dc8154247845e025c1c185dd0b9a105c3ff8cef138e26940bd8998832f15d40cb86ef00821a9412348679d163312123d5050bbe17342b580dd280a142c11480a2832f151c33f86770dea065c67341d399de1e7468541978baa173406e942e80830c440c180970d0a074c3b187590082091c7a49515032e03b467491d91eae01ac2958eb7141630fc2d3c9e11b4e366486c8c28832f091c7a48bcf0f8601040e985a7032e0f4c2ba80970bba1d640c185d50d1614ac271844113c2369c6148d4b19fa06dc81545a7848e3d240e980410b4e15d23fcccb512ea06d467545a78bbe17345e7822b0ec63a342c180970706177420b875902aa1d7c0c1867f0baa1a2c34685510aa614ac99083450b4e12fcaea8441179a27844e989c313d2113c6d345a7869219fc34585512b6612ec9da839312fe4f844fe8a0514121fe4af042478082074c3b1875f03061bbc12342a997163042123d5970592541409585df0d1a17342a88555068e0df41f5822b048e4aac6909519132101060e987590ec61d7c0c1867f0cee37ec15485750a561f0c7a48bcf0cfe19dc6fd81830082169a3e1ccb1126a334a020c68b0bba19fc2ea8041097611044f08cdb1a960d8c69845a79e920c440c186cf012e00a4a0585a7078201dc75b8de9187a282c3be8c3f13c236ca154c5d50d0a154416483431eae15ac06a92d905522642019c033005a3122188c09707860f146d041d38cfe19dc37c85470f86565c286831103a51f0e9c9867f0cee1bd42ea85cd0caa2ba474686f90a8e45cc2b5850d03a5169e63f8cb483a719fc33b86f503a60b248b7801702562fec9388347276a1f0c2d382928f8719fc2ea86770dea5474574418389d21a140c18f5689ab19dc33f86f90dea1a2c6aa8c530975060e0c186770cfe14e461b86f88307219c33f868b0f8612ec74d818319d22f220c1c8670d1619fc3e184bf1d360ad409084bb092215143b181830d9e1d0479c8b13099a3d244248ae9141601041e987f722d610740cb81ab182e1354658c11f023a32fa26ac0970706135418395369957336c655814918511f0e43385450eb205542a885532b6632c46748eb7076e2f342a985511d6e0edc3e18a849963219c2a287590ec61d7c04b8383030617742e684170cfe177c2a885530cee1d0468d86fb025654141648e83068e08ac0e7953f1d6e0edc6584d1b812e060c43385450eb21d7c1c185dd0b9a105c2ea85510aa657542208cb0996b25d468d4c53a5ce0a2261bc6f5025e17542e6943122d92fee968834697933adc50586a4830713a40c147c397e2307c62946f38baa2f243bf92d883071a145fd81830a723d5a0c1c6851eae2fec3ac875f10ce060c7a4850b2b6e3adc5058cb083072fec3ac875f10ce1b3c04b83830aa2154c37795050a1656dc75b8cb1076e0ec424881431d36018416f83c116260ad405292ab00d607dc61b8e8b19a6337c3798cb5099a1f0c0c14e8b823a359261bcc3d012e0e0caa680290f26334c66f8ccf186e031cb8a4793987a025c01480fd1d1624cc3c98d119b663684ac98c4c99630554345867f097656cc5e68a9f150a2a548f78a749823334c08c8c5e981b4ed41a144d5812e00a4b8284d5006234425fdc67f0cee1be45fd854510cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a2058c0410aa216a404b83832a9a00cc70c85d50bba338466f8dab01fa065c20e8441095602c20cbc5510aa639dc04b83f9008215442d48196831f00cc7a0852f012e0e0c70c80410aa219dc41885a90b9a1ca46d18dbd1b82071c1fd8c252b6e313c36c84290382063cab341c1808215445e08bc50b122f0a0a2c041038e5d6a047c0770aa2154c0e0808e8163025c1c1954d1b5631e41fc96e8811f05140588033012e0e0c70c8077008217542ee85cd0aa2023c66f8ccf199a0fe40e386510a5e110466d842517062e042c38b86838f01042a88b9d17362d4c5d1408f828a02c401980970706386403b85d50b9a03f40e3854309b213ac273822f0c6a1d6c329883b0506136c047840107f2348c6b0408f8bba17542208097070655340198e190aa2023c6d581d319e9023e04b808f107220641c281cf06e2366a117c0fd0082025c117840107f23a8c6d58c9f0296281a117c5dd0baa110401980970706553470c80410aa2065c6d58da7173a2e345c285151725065e02080970aa2065c5ce8d9b1b8e0dc4ad2970d0709074e2ab893b1731073e0aa80970706073c6cc893117622e420e7c041012e0dc49ff838719fa2ed421285872681071e07e81450162025c03b852f030617542e68651012e0e0caa680331c3201042a88dcd1b5a2e740cbc041012e15441fc808f17362e8c41c8b53103211246cd4145816200cc04b83831c3201dc02080290baa17742e6855106da16a41ec8655032e18d43ad959d308a14bc0aa81ab038e05146678cdb19720f0c1fc808f006220e4409877b18ca12ac2208ccd06e21094ad5851716fd051603b85510aa60704020807707b261140e381ab0aa216a41b6959d0c6a065c058809700520eec5be8c6b07f2023c41c88190ef60e1408d83711a8102c601980770aa2154c66b80fd028a055c2a180b103831364bf740b1806636f42ee8dc1012e368c1e185d50b9a365c2208371084a070431a865308ba4d0441a8565250a344c26d8c03046602c462741c18066368c2128dc10382010426c804b0ec9070604b837100822b049a085871785055e019852f1b85051601980410aa20db41ec8d2d2b3a0d8c6a3408f87f2117a044c0331b8501de2ba803380ee14dc03b80330a7235540208ca7007600e401b85511b7231ec376928d1b3901de2ea8033006a177401d807708961a2c33f985d0082329c01b8551011214d45e6895b12aa255c4a8858708e9022603b84810a8901de2958d79008200cc653852b0a52016c0b980771a6a00ec01c988709c501de6aa8041194e00ec01b855112b225a44b88b530de1011e0208551144a2d4c57a8af280671204286867f0d1615442a980330a5a011c03b8123011234f45b98eb7097625ec1d840898782048c2ee85df2842022203bc0330a72011c6bc804109aa15aa023d40300670c440198077008e07042958145039e0f0402080970bba177c2a887410112023caad830d18064aac6b08c1b10ce40aa047c74106fa01042ea868d0b9a155404787c3297e463cc1e85a50ca6281c0ab408f8e82541416f808e828b0c4411795050f8605140e7cd3d012e0e0c6b08c1b0ffe3114af98d6e828b08bca82855100820514aad83c10bba177c34687410666022460185a502ae281c3ad939106b615a20abc0971b5640ac6154047838214ac019807702ae35942a985510d1619fc25f8ce91d6e0edc02341578552105a023c047012e0e0c6b087ff188a35747888c6880ef00cc18885551d460704295815707820df42858077056a073c9e9967d12f207dc16f81d2839f0f0403b8eb7311619fc34585df0b9a15442a995050452029403083b1097656ca0abc1c10a563a8c019824705121dfc06e855527a61544020955b0d1619fc25f80970706177c3468553039e5d8c1ed8157076e215475b82f9081a56da144c0331d46070429582470bbe173411495053115091e345867f097e1a342ef83330aa2154cac08eb7076e2f344c48a9514c604e464941d390ce331407e81d2838300cc6bc4157808219fc2ea876523660d643a84033862201042a880330a560a4c12383c116260df403587c3059e0a246748dcf05ce556cad984910b5a21ac0ab96a7099e1d9442088470c6a4a144128685012e0e0c0e081bf2a6e117a342cdab1b8e564c62a45ad8f860c442d686850082025c0168c4d188225b461d46858622025c014876d12664a1468845ad812e00a46db8c55005a24ca173c2cf162614ac3fc8ce916261f0c173428986fa0b3c15a87c307820c4402085dd0bbe154404485ad2ab6300c2d286850b4a56cc24884cf0512212407e87f719be509c65f4685812e3ce46d0902b18450a2604b8029070624cc01882892a0116b61be82cf0f861fe42ef85cd06fa0b3c11581970242433418880410cfe1754345868d0aa24c841a283492b66124425d8393276a48240aa87650ca6160c9f085ad12fe27244cd8a0930c227ca2d6c0970052154479c890d1265091e019852b0526091cacb877f0aaa154c12380ed004601ac020867f0baa177c2e685ad0ca61d943a88fd909a234322d6c5530aa21a2c33f84bf19d23adc1db8bcd2a56565c15480470622025c01485df0b9a2f3c11587f917fe24cc379879319a5091e020824709ab169c3bf424785520c4404b85d50b9a091c26a86530b5a337c6d58caf2eee) (ReplayFast.packedGroup 6 0x17e438c88ad242a063c0f183111535078e1f0892926fe04d42078a6a831f144c29092f31535059e17c8137158213fc3b285450a26059c5628a9b1296147c5464167a6b24bd45d4413785f204dc4ca898b09fe063c4c986952eca22d443b8861130a08240b3898908d65ca41c98293131e0eb44c68ee5130d059e46a88d30d2a5d9445a886125ea02e4b6f8166831f13fc3b285450a26078c0c742098a26148497a898883c71a54bb288b310b222d443b89851d0e265c1c3860f23da02c423589870a260eb426a898e831f27340588a12826f0be409b8aab006604dc27f8ac71502078c385818f04122a7c188c6c5049648a2104cac708c60824b41937f026a103c53742098bde214c43096a7148a5cb42c88ab4831f2a041f085130a461484548818f08ba2a7a0f1ca8107c217bc56387651596112c2a2860f0d5e147c28987311522063c46188bf11223fec41591e902b6101209bc4ff0bda04dc0f18aa914ee1a54bb288b5106621dc430820912062404b538a3b048246bc53293b3150d082653b85130a4614845438311152a0f7cbbf858307264c0c55241678d2a5d944598859116a21842f687010c1a16248778bdb1f225a24b718493099606c40b341e389fe1d942a2851308910596307981328f504de27f84db0d2a5d9445a883310ee2184104852b0eca04dc235972907260a4c0b28a792c6a5a9c51a4165ae520e4c0b281350272078c1d6840f01720f7c53041658d2a02e40c441378d2a5d944569215116a21dc09b8a7502ca04d409c840f14bd0596bda8a7308c624a427b83dd2fe20e4c14980b8826f1a54bb288b510560f8447083db026a04dc09c8165081e02e497a8a6283c7103c53441658d2a5d944598859116a218445685ed0e0218342c490ef17b63e44b6f96892dc65724a6f811f006206c40b281e32c110f6e1f086952eca22b490a83da85271ac414943dbad0613e4333846701721a54bb288b310b222d443b90ef1f220a4cb71811f0971082634a9765115a446c90a88b5105617b42a285132ebe0f6c291852108020f84104855109f10f6e2898a8307b60f8428f84f91526113c2a8cffb02925bd226dc5ed09fe136c295876514fe21b445a88ad10c248542a88a9d08d65bcc8d7972d151e0eb47ce455187c24dfc49496e114d9136e2f6854509b6146e2918521153a138e82b8a8e89b7144c53f80b1159113562c484cd8d9a3f4a255c68327c9127e08f93da88eb4ed451c41539e6a054c79b4405880a550c27c445daf6a21d44298c091579112e565860f0551105e0a0841716da2b7c7c344499552206c5564417972e113c5df440d95922a0c97a8aa0880329fc53a8a730d2a482a104c5230a26082422792f52b810f5607693c085f30be41ea43d98ee222dc9ab8ab087ab2644019847b076e13fc1ea86bf07b214ac74d8d91158a2a9c561866514d50f661ea86bf08f61a8c94986ff02560f041dd92711af50f56019847b076e1a8ca688ac507aa2fb45f0925916f10f56553823115350be623d82f9076f1a8c38586bb24e60f0441642f9806611ec36784ff076e14ac17c8491187e3a6c35f92290726364474f824b0bc20c2c352858307aa0f64ac48983132e4d2c1a693e1131d0f56019824b09220f641ea860f08022aac53285ed28f61f6c45a86b510c22a941d683108803178428c8401152229bc9a5834d27c22af2200c60f0bc217b4a3d88b510ee218444a863f080204e4530934b14d110066408363191d0f562f085d7150629c41ea8adf088e326465095b707f6303a1ecc2b51b6a33746b88d4d099a0474167884919fe1fdcab142f9870e11ec27f840107b2183c15485ed05f2197c3339339069a298c2318a6487b32a845568acb150629c49bf91a907b1100601994ee87b72a845568acb15064dac1ecc5ed10d90f560a08a93150629c42278adf19410f06019812b265a1baa1ddc0330e1a36448d043b7876e00cc35193930d820d0cbf98d7b221d0ede019847b29dd0ec64fc89cf11be27b21c3c98b130a26544c489970a2e02c2103d1a300660364103436da476418c539431194ee5b24543430da76a291a17cc60f28f622b490a911b05ce1adcbae91c5069a2992173ca7514c65de454a42a995562a7c9b48a8085271834bb04289953a475c547425f811a3772123c03323c508be7b59487029238e2104ca7f089e2a3a0e9c6af3029073ebaf97db1645071e35786b7153907061a68982832f00cca68418f9522113c5404183879618ea0b9c05f204105ae28b8bb882af18748d24155a226127a020c613008105163018c6281ef1a0407b40fd841205aa058c5012392488432d83e10cce4bc427a40058786001204bc6c719f1023e31388a08113031c7884077877e3072023c75f240d01061a591aa80670104019809707063862020c089008e025c2ea85cd00ee14ec020865103060512044c077008e14ec0444041808215442d480470a760f640b94047808e00cc04b83831c3201dc04780b101fa54cc20040fd808215444a789490b0e251a058c0350076097c0198097070638640208ca71b5631541fc83d51281023e02380350076097c01b80330cfe1a2c0ab8dbd17fa10b4c2e8950808f023c0198f410eaa055433b88310b9a1ca44d580970706386403b852f031e02c40e3804708020fe4adb8da70db2136428d8d2304ee)) (q (ReplayFast.packedGroup 6 0x4514154d13f14c10a269dc88ad229a446c2898851307e490451b8a611ff22a2a0f7c4ff277222b48a6911b242a22cc42c88b510ee1abc34a93cb08d6189428f83ad07b608bc8fd81ef14f508be235851f075a18941a4834d0426439c53486150d9a48a425d8fd3021a0e4c1d28583050615b40c98fc104b5084e019870d04c22eacb8941ef8bf21a54357933923f617045528a3f228a4ed4534415388d613fc53f8aa90bf24e9c1f091ef116a22b4547911b0c4a147c1d683db1576152c30a86b523f61f6c434834914da0754130833481fb4b4c05982f9026e13fc5658ac9155a2a0c9dc85f907c222d445c87730426054c54980fd045e04d491b870d03de0d9c1a482612e260cd461981d52d9e2afa130c2a5095508be9dc88b70f56054207ed3b91166216445a882b0bf21a544918921155a11ac248815b02ba08bc91b81490e1a5bd40f7844d01fa1b5436b8261126503f601986690d5a03f46c88a5c845f4ee445c8773115a453490a88b310b21a544918921092225dc333822f06be1b5436b837904c3166455b422f92462484248831d14e21c340f786d50dae0d940de837882a74ee44598859155a11ac31283ad07b62afc0a992370e1a07bc9898ab683df00cc17f81ee84131ac4181858f0da9054e9dc88b70f56054c35893b91166216434a8923124212440ae822f06be1b5410486d6845f00cc9dc88ad229a4854235831d14e21b346c88ab716b62972109c4ff277222b490a869515062ab424885130a56147c1b68189152619bc91b82131fba3fec7f3900107f609747038ee92b6e12d4742421380661c3454185f901fa07be5d58a5c81fb0bfc50640b385f213fc07e840d026e0be40f780fd042613fc0598289045e1124130851714ca332c528428989fe02cc31281452e260d241448449276a071c1548517155261b451d42a9838e28e45a793ca85132a845658ac914ba1acc9dc88b327ba22e2059c62501fe5a341178449038e098428b8a6515460d343ed92bf0c3a2a9451d91150752590462b80b30045098653186651529097e30181e5050213449c8422f95422b2c5648aad1506118c34a923712ed084e27f91e5206e084c01995dd176a0fcc5ea86af0d2a58849e58b14842700cc0a081e9206e586c30180ed270103f60f7813705f213fc07e822f04c25a3427f83110872084c144869510a21012117c603006605048f283f322f2182c18881c70552488c5438851155103f609b81ef01fa14ac17c83df065e1c340a281e92d1a0cd41888033069213fc245847b0d221ab439a88bf23d2084c5408a9f259e2aaa109c8bf0ede1dd45a841ef826e03f429582f909fe07bc0a08345042610341a281410c6a10744858e8927da56cc117840115ca22b490a82e70a2e125c511825f14ed0b9e531976f05cd08be5388aad150628bc49089231f864ec4139926e842700cc85b90af290e428c1178d7101a200a405180a52cfa242c00e864500c240f4ad990c1075e3c340de8077215107be09b80fd0a560be427f821303de0c3421a8449953e145c555443595ca22b488d81c7224a11d428b93b514750c365658ae5116a1f645418a2f2e360c320f7c13705f203f42958213086a13fc18881ef117e1dbc57284399522186c15441ef83de028c0fa970b0692071c39a41ef806614ac27f822f08f60d1c0f78d910c361ab43984435826e0be407e852b042613fc20e890b08f607be01995b3005618d41178347059e36442fe86ad03de28b455a8a81011a380c7078e531c9a05dc93741ef95ca22b488d83110e621cd430e83492e1607bc5218a3926b228ea109c4ff07be084c206d5dd183e2ed45ea8695080b2a1c9a18a84842713fc09a8213080a2a4454f97e11555101609a8ae5115a485488d91db150e475c54a43df8c4a0f6e076807fac3601fa109cacb156e2b245568a8315421a5c9b640fd85f204dc2a280fd0426144c197c4ff04c30c4420083db155229949be8aa2842700cc29386252c860a1c9668603083a18d4386814503d245e421c9681086a0cbc1998335042600cc2fe8dcf00864fdc245847b2b664fc4865869125663efc1748df3108a1db479082611d710cbe076808686230c4456540fd8a8a144c17c84ff01fa05041a2832f07be10065558a9f24b229ba1efcae51ede48647e890a5217242cc45695b32cfa0f0c88d8f0f208209741b088ae87b7071c1ed869526b244ac3fd8a6287b72acc53f82c715390e0615182f481fb0f6c07e83472f8a486207ec13705f20f6c2a2851301fe0cbc07e8a81145a071c28893b5148903f619785270a26071c35584ff01fa2b94456847b02020eec88d87350e6249041a4861d2caa5c2c8ff85d303de0e0494f8573147d0cbe5658513062103f601982a50d561c349a88333065e36447bf92b101fa52021edc545026a144c17c84ff07b62b2c5558a81153e28b40e383e12f0a1ea4154935b0fa60d84c2543db826a144c27f8311038e2b9445692152236476c39a9241069e0e1e552913f14750c462068aac861f5fcc351846b07810be601981370ec613c470b86c12fe60c3cad04293a4822a92104c58f06f1078e4e893591385063e09c831c82cf1a54bb288b310b222d443085ed21de2f6c7c896892dc600c40d78455093d04de09b8ac3026e264409b8aa700660be409b8ac10d2a13fc0b3870b14fa) (q (ReplayFast.packedGroup 6 0x14140e78b35167e2d0c2c88174839f1dd40e78a408eff2c9c59f919f16410dde28583e918e6111cafe917d0bae176c1bb967a8de71bcc5a98b370b222ce237cc4c709d216a43a087510a0a1be488541eb960a2c1c5868b0f03d62c0a3a8cb33167a2d04c0b8b44815f14140574741964a2c9c5949817165502be80390fb1d86437c74983c308b220e441a8819250a02bc1c2472992fe40dc67247218c1e1adc28b94ce8df31bcc5a98b3b166e2ce48a88b1e8de72cc45968b2e8de31bc452286f90de60a9ca7f808b0eaa291c4b28a408df31bc438846f38de2142c37c86f30e23528c52246f987d21b6c1538ad68de7285caac8fd70de2291c51d86090a161be45208a450c1e619c19e8a43263e28c2148c6010c4a4ae414892248de31bc45238a3b0de61be609c897e8de758c451e46f18a160fa44978fd72ab21b6c20893d907062904521869526f622d43c794731479102e09c840a83d71a6c8cf41e783d6079a1cec0c7084e0e72376c499092e420a375ca4704e22b12373c4810cdd1b86ae190aa8dbb14a433746d98a2e293a348ca9b0a2e2a9a13ec59f0d7a09f2346c4e90cdd1916aee86450d17577460f851715091a1630e834f0f950db6301836c8d0309040168bf68cff160c544979b1f3919de9768aea8cdf14340474669ade2445a333d25d18b11996b3c8e148ca309c42c4902c84bf0d0c12f8344899b21642664645983e2a1a31dc5191521094e09c8a6e806700cc1294225806608922fec033229517d601991a08bcf00cc99345e38066323203ec03300f9177e019931a8bbb00cc98545d580661b72113c033044d173601991b88b7300cc94045af80661b822d6c03330bd0c8e01983228b4b00cc727458f806638122bac0331c8515ce01995c48adb00ccb40456b80663a7a105c03304150dde01983768ad300cc87e420f8066083a070c03301c1159601992668aaf00cc37340f5806603d210bc033042d092e019824a8aab00cc5f7455380662eaa204c033081110fe019843e8aa300cc754454580665ff2288c033283d136e0198cf0883700cc20d44d5806660aa268c0332b6112e60199148896300cca6244ad80664ba2255c0332701127e01991f6891700cc90b447b806657ba23ac03328c1119e01985e288bb00ccaf6444b8066364221cc0332b2910d601995a081f300cc07c42d580660b52206c03309611016019939e880300cca3143f380664f121efc03328850f6e01988ce878300cc9e743b780664fa21d8c03323290eb601985b8875300cc8ce43a58066472a1bcc03309590db60199178865f00cc6c1432d8066179a195c0330d210c4601994c6811f142c047430da27e25fa17cc13914c10b9e08793e2858f2b046d78a8c851f0344b364261915a446c45a88772e1e47ec45483491a8508be0199140844707bc4cb42138b562fa2047c489011d078e31397a2826f023488c40b395461a548f8408f81662654059808f026e1d6c2a28513293e26244c5898503974aa43b888b70bea2632059c08f026e02cc019875b0a8a148ca4f870b297a05040e594150d8e486423d933a839700cc0a086230e160d1490c81cb30ae028c0f192df00c200744b3924a83c700cc311870b0396615c030805f0b5d02ce047847b076d023e04780b3132903f630a85871fa502ce07e8137016615143b1808f03c6084c0e08993130a13fc2fc927d04465622109c26109fe264c1099589130a088e2358625075a0f6c34a84ff25f222cc42c88b510ee17e44c7822f0e21084e4c286950d5e17e497c927d116622b41a4834f10b2446c4bf8daf2482189c9da963b07b627620f1c08f132d03f609b80b30a8a1d8c04784ff01fa28544e789f913da074c1d8846307c2145cbf0861d0c2a13d44ef89a114121dc44628735069a088c4de40fd826e02cc2a28763011e13fc07e899703de084a07ec5450ec6265c4c9869503c64be4456911b03de36bc07e828e83df262428b898a81fb1a542fc92f924fa22b41a7911b12fe088c07e40b3811e04dc27f852b03de02cc28f89950a26265c1638851130d02ce27f8137011e14ac0f78513016628544e789f9142227b40e9846307c213d43b888c5275e60e446e834d134228247fc89bc816713fc09b808f0a5607bc28980b30427084c0e0899324fa17e40f1c1e313890b1e4e689f723de2772147c9d513a64bd44e040b389fe04dc047852b03de149c14781d30a265e640598717115a446cc1c822312fd0a3e2898213942627444fd92f513dd07be35184f103de11ac35f86ff078230120f7c9950d460a3c28980b3af3202cc38b876f117e03f6920898e816727444fd8a03058e27ba047c0b305f204dc27f80fd011e2aac56386af03de2a44bfb91eb0cda146446088bf14de1fb442c91e90e1a48ec337821302a62af46198a5b05130bfc15d421380665f8c49c41ef88d6189428f83ad07b62af40a981ef06920d341098a6e83df11ac9f083930d9a12ea0a9c5871569023e09b82f9016603f496984ff02a61abc34a93b9279622d44568877242a446c8a681ef0512151418882e706920d34047830d14ca47bc530408f8656252c51d8aa514ca023c0c9975115450cae019846b14c21b346c8931c862329dc4a58a72861b00cc31082610426479407683f3282e0cb4619872106550b9e8fd91c50b82186c5438a371516) (ReplayFast.packedGroup 6 0x4d40e984c7030626440ba81c1238e230442c81cf1376448416389a2839f264c148912112fa0cf44c0417595be26fa04ac07f0eaa14ec29794a30a1a13a426c84c7044605d40a08f3d1ed6060c04a8991132e0cf40e981c1238e22fc3fe81cf058e26ea0e7c88512f902567c28f8f0e1e131c19f8095039d060e4fa89fb13ee0dec4db409583ee03441fa850910ba20943c480951be208647a8836303063d7ca148f9482eb131c26c84e90a1a528c3aa807f0a5e139c1c8860502ea497c4c8822303a60eec0ea89fa8777183c4c38731118221641f9912113ee0eec4f543f39352269c1ddc3e302d50e46be58223077631bcade91e52c8e0e441a48bd313a2272c4e694b5138d0eee111898b039f074c1dd8a0f13d22b040e789ae83a7074c4f786b314250eee0ea860f0e62230442c83bb07c205ac4f59121134d07564f78a131362118c0ea9121262213f21ddc9a5224227321bdc34d296a27c2163c4c718de26d428b981713710a4613b85f10c1e0d3497581db20063c1440488872812166c1b283690c820f8c18287b683d7532c32188a483ab0f741f089d11406181420983831a55073e97f912080ff01fc3aa8aad09b2528c0ea869109d201fc55481d5039e1d5429d852f0a1a1364263860f0c8a07ac52891690d320bfc53294012f960d3c511964d070d07ae53b833d144609dc8018a6518de0ce492f95bd2266591c16085cb0bbe57f20eac07f09d22aa403f94a3154e131cc0b8aa2839f01fc3aa94a309d213642638175150e2ab454a8aa9154e304c551407f8eaa14ec29794a30a1a1c2427384eb09d21364148807f039e18140ba94c90d1637d465684852cf613540ea8ac515920b1c19e8c6f145e48dc13b8f5083ab136427484eb09ce1434a51852f0a761d54148807f039e18140ba868b090a104c8c083dd195a0fd40f58ac1058e49646378a6a839f131c0e785171bea0dec63781d514fa2d8cc0b8a7886f75f14be581d514962d8c8b48a5e83ab145c9b485030c1e48e47c741cf8e122b145418ac90a061acc1bd8645039e30b472584852b661694709849d1c82075408180210d960eca0eac33d18de28bc31b8a70839f2a0c28183e10e121004afe81d518de073c91b84fb14e10756be297cb246e07521bdca830a0637d47058f8f0e3a48dc92f97cb2f890b1e26c84e90a1a528c3aa829100fe1acc231870909ce13ac26383f50c0a05d4a64868b090a2dd40818ed9082600841f983dd058e2a4c52e82b7224229c444f88a7066a47a43b98349271644ba163c6b3098e07ac16393bb14ad07ae29d852f0c1e05acb24814b30323a047f78fdb176501fe3aa853b0a5e1a9c28684e909b20504be5807f26ba3f7c66396472072497c9b2817517be1a2c4f1407f89b213a4286852f0a761d54148813508c613ac263807f03d6191428b817515062b2452e96830d664c44890407fa586050492f83390b9603b403f868b25b50a46a51850d09d21364148837b1fbe2a7454d81412f96497c1dd437b85221d54a51850d09d2136454e8a9b15420dec542866d0812298a1bdc75509b22a842748a9d2946143426381750b925f2c63797c485231d5429794a30a1a13a426c84c706f60a442428411153a2a6c55084090b93298c9199169067a293a204d7cb18de0eee5108a4f0fde2a5a1bdc48508222f4c53a42918eaa528c28684eb09d2136454e8a9b02821914be58175144229d413b808d0a0638dc70d8339246a293c17f8e2883d745cc6fa41d5954229c452e8ac927062a0a0e7c33d24be461c5178a711506182c2e441758e12136415394ff080214bc1bb40af8a16073cbc494ff0de225fc0ea8523015e151c0ba841103d6123423e81290776058406b8d81126d05d628581cf18ea02be0e784eb09ce1c14057860130ca4ae487b8290815f073ca7f850b2f121bc44bf81d50a4614c4382955902ea13a4263851307ea107451987510e521be43a080af06f618ac2044175839e25fca7f850b2f12075429185310e0a139c27584e9098e144c1fa841d00be4c1c06e92ef0ea21d04057838302e91c1628584850821075628597890a7a3db4275942106ed073e28581cf09b25e9ca01850b039e147c26c97a702525a7ca1095fc839f1bc41f481cf0c4a528c3ad81d50e0a2c341d28ad68e0b1bc43888b05161e1c1458147118c4a0fa41d28ad1159e1c1456c41d5839e528c3ad81d516662c9459a8b1d0e0b08c44bf41d58a16073c94a838307d24f64045875b0de217dc38292c1201622d445685830fb2446c86b8265040a07542e0845d0e1a2c1458791bd16051c1638881cf8e4229140e786f125ba36543aa83830e0a2c243d48b0e8e0b36541c192dd0c0a0a9c0fb850b24be56041bb85130e0a2cd459f8b430fde2c02382ca41147a219452141cf8e42142c3828755039e2b5a382c77f0de2142c3b294c91b2a0e0c3e187cb0f520ce4be58aff159e145c38247a9960a2c0c28b87a88f972c3cbe58ad88e0b1ea438297cb159d1f0e58497cb15a51c1635b84630e0a5d7446188c10f1e1ea419c97cb159a28940ce8ad48f532c1c4328b0a8eff1c8496e8a448e431ea4497897f0e422c9459a823116391c8634d85f30efe28ec51e8a4714721a6c39047a98e1e142c3b28fd70e1e1d942918a4100962bc429f4793a68a09dc90841cf9fae0fa4aac86da82eb)))) (q (q (ReplayFast.packedGroup 6 0x1ea6975888708791e961388f048f1b00ec01a80371e2e10a4732478989323af21c0c039006e1b0418583808f0b00ec01c87838c424faa3bfc61b06251df651d8aa7155258e4551477992fe26344c89639132510b621690ec8ea32a245478a372c722a323a0c28d15f20012394cef520c2125c82e440984e21022196c3e9065910262f687070c2607741a587290e261974330840921aa029cb5288008e5307743098707116a22b43f1914d2bae5c4405396a48c3317bc30c432d8c120cb2393d07909dd1bd62f797e329565b22110c22128921bd2390c52d0db91c462f881db26be2592382c3fb27791bf625e8fb508d65e0c99746f9958a1bc65178ab704ee17c452e89970d3e1fbc0bd8ac925ba2a0c04681ff0fae011c40f97928a3b228c4bf42bb869a2aa44818aa70d5e471c46188c1117e231c3ec88610fda1ff43b980ad14460cf428e8a5105321a6415d4557827219b45478a8d0d5e183ca6090cf03b6293419e8a1e87e7453418b872b131607041f9983f23f6261c1119213131d12e625485a488331a9c2ab96070a1a01fc9b3841908d61a9c38484b10aa612e404c833e88331a9c9b3860508d61c2420c46c9837606fc31f441988320fb425c45578e12092c28686a700fe155a25cc6cd1a7e12e22abc6cd0aad19e628686a71062264221cc98d0f7e26021f8c43907e115ae12582ee8aaf11ac81844ef851a001226fc46b0d9a0caa261c4ef0aad126e357828883e310a475040ad8c1e0d3405691e083471b34b1281a7222a18b40d181f107561b24156810f2119103620684c2858b0b14233447d8ce649ea1e3c3c928ad0e2e1e4811f0ef1091624b810a82ef0b0c1954011822a4fe2002c0050cf23be2002d05b048a417c1e481771d2a001426f866f0076415424c8011168d0916002848109bd05de01a80050dce137a002d05b02ee3d5407280050a5a14dc833905f0123125c6ac400582ee41942b5905f0a7a001482d83c904ba3d52033c14d0121001682d83c902323d54248849920aa019c7108ef1029a01bc1ff80910f061e34942882908fa116422f9053083a3e9c002836f2c3a41a2033c49920aa3d5406d95d11d2a3e6403383f507f20912033c49920aa126c24883c9023204a40178bbd083a4cd4829806722d641a41e39011071606fc0d9902f20360b2c8cd438b805e04641e38029079257fc029877d1072201c368845f1a320e2a033c06703560ebc1b792908ad704a483281771eaa039482d853120ce13cc37c915f1c4111f637493351d2a3e64a264245848a414a0bbc6f120ca416c5788e9502ee414c242847d20be15acadd8e2107fe02246c090548de305dc244905282ef416c3788383005e04a407697c70d561bf4833852d0a62576c82f932f2b76586c23681192782388474a8f99011241540bb841d2cb20eba0bbc3c300521164b368839106e06ac40c928307165cdc0bb81f70316404237ed05b0de20f0c1ea8e951f3210a4ada46f187ea0fecae98e2089bf3ebc26f8faf0de2416c068957a8df33bc40a6806f07fe1e94048413d89e60534037813c8ad715acbe346ed8932097226fcf5509be1be437686f11a6e260435586fd08f20b5237ed59721351be60ac85468ddb0ad48b884df89be1bb2378d06502963d548209597029e38843768327013d1bb60ac8be88cf334dc12544df82b24d9496f444587861112086c10d0d9a137c25f46398dda41fa135c1d704d63eea0f5c4e10ec618e437e81eb025e598432b41eb89c21d8c31c86bf252619e469f81ea8d1729a409c898e8c731afc3b184f1061d18de36087632fe5177e2ef876309d24c12305c925257e2422047c08f0a8d177e27487630d821a8c27893930759172626e97ec8b830ffc3c2459b8a46150a2a0c4e1009514a6337854089fb14844ed44fb8b1216145b744eda59615ca26acc77060a0d9a169c3bd07f613b4169449d8a5a14a404742f18d9a0bc220bd241112a144c994440986964aba056d00301590fce8a6911b0a3260fa1ddc1dd12be19743308d270c710e4606180d108610dee306937485ef09dc50e42c78e1a154a056c60f0be2076c4b28277110a34941b2864106d206dc1e5811b01590a2614c97390fda1a6414442918b061624c0f41eb8cde151a0eac6950d5e5cea0e9c66f0a7d073e90792c083231ff43b7894321a9060e35f86a308d60caa052c2c306f9025635b91bd0a2e118c8d3407f8d4e143403f8727014a0ce439194ff0306429c04a41838c0e5f1204ac0950d4e143403f8727014a0ce4391860729fe528c27584e909b24eac298966102c2017c06b929b032257f40c18645009629f20c1cdd51cba2b8a052c0950a1a1a9c03f87230c0e1c9ca7f94a309d205040c18d23014a4f2494d82f714fa2a9c28192391f25060e04a84d902821434353807f0e4653fca5184eb09d2060c5d285312cc2058406b929b2bfa073c8538a7c839f012c6ea868b082d060e04a84d90a1a01fca7f90a714ee29d492c8a5e82eb04e48aa4095a946136404a804b132102562748993012a1364a5184c704462644c0b898c812b136427481d30a1a1a9c03f87230c0e53fca5184c71426283c4ce89d11406164413b94cb03d622942e094e080ff13643aa807f0a1a025409a822309d2074ca5184c702ea31bc4cb89930306230442c91211301060ebaf899082eb) (ReplayFast.packedGroup 6 0x41ec4be43a784964632187d4a303ee0c3c4c282a302e6265c4c882772006260c19c83a713261d7c66443df8a5614e429a81d2874f1b3c4c88173132e26343bc83a728d50c3e4be86050d56143ca49830f13210e9e1a4930e861f05cc4cb925f13061c4480189848573264c0c1898884431afc1878c0482e708844be81cb0eb61d644c8899302e626043f7898c82e705cc4ca822112fa17ec0e5875b132209dc3ac8993285a22d44309689131e18a4361870b07be260c15c897f0aa60f6c88a82a306b25a9c6a2846d074e13f21efc173132a08844be85fb03961d6c4c882770eb2264ca1688b510c25a244c786c3115a4854619844b13120c744c5835501725c2cb5581352d16261a110c2212dda072c1ef875913250f7e0b9899513021a741ef81cb02e62654c21851c87bf260417f8173132a1a7411081cb116a22cc430885907be14763ad899087bf05cc4ca96e3131e0f7caf0830c87bf16444c6422182e62654110897f0d8e0f7c4c0869d03ca18c40e596a706b2144c29089890eb6148c4c8898b130e17b4308984307c622d443091b52c4a263a1efc51d130a1c2c31883df07da1aac151832b2c82015a28ec6ab0e160a8c1958461131605cc4ca8501274e22b490a972724d5139602c83de8443260c0e58173132a234c3ad8991048626320e5c2210a46072c4c8898702e6265445194e912fe260c30f81dd13160f8c776898c839705cc4ca81cb13261a542f684e5299a2222272c173132a13942c1851c839713942c18173132a072c2ef89910d761476af0851c8d7705cc4ca88890ede19e6960898c8ce309c400241cb8442261435d82210a26262c0b981cb132913964c38671130a1b9c4c4867902e6265434a84e48dcf14841104671844219c435dc521131119c63388679a4e6264a338c6b3092205cc4ca898d0be61a6c11087010a16262c23186790c524c0c91289910ce2260402586ab0a1604049b384fd00c205842a3467182e626542f985490ce24e8c4c146798d661b3c248898d0a92261c4c791cf073660bc878887310ee3e8c4318897114a1aac6c5898089cb5ec44c54221a692263c33c86e71312139435d86a3236e088490d898689cb1b9c33c934909ca1c848e7910c89cb05cc4ca870b0e922644272898513261b9c4c4867925ea262a3a4c9930cf24d244c786350b126032390c989131e261ca24921a8cf319e44c486e78d8a1c2c12592288cf3262c28a86e682e719e4363898b290618144c283e1131a1d54286807f0c0e172c929874b209e261c2898521131205cc4c987490a8d05ce227861112fa09dc31a887528f200144c7838302e65f0c72246e7b0b2261a00ac0150e41068e00a81a28dbb005436e4529802a14a2047c015011d074e00a81d2893b005424e41e7802a079a346c0150dcd19be00a866e8c5f00543464225802a089230cc0152239179e00a85e686630054198460b802a4c522b2c015263112f600a8fb8895700548f94283802a0a0a216c01521ed102600a8564828b00540a2400d802a00321c7c0152f190e0600a84aa855b0054156437f802a561218ec01526a5077e00a922c814f00541bf4069802a223a02dc01523fd016600a91e680af00549064023802a008a02ac01500d100ee8638ffc806f00549a9844a806b04e42f6850510da22b490a914d0639005e36396a7002e4eccac18349006a291451985ed006d00d601a80172766184c01d8a6f04e200f63ac8a6d12d62bf201dc6c72b060d24317803b007a2004b6c8aaa807b07743f1907712c22fda01dc6c70c5e0ae201ac017276618bcb538035147e2af42048a68806b5a9c6718017276618bc01a8a6f148a077455596d910021f8c5fb80a7258e18645404035802e4ecc363958306925a9c2f68035146600de3ac8a43285a02bc4568a3b068248548a6818e806b4ecc317827108124dd43ac8a6c802f5a9c5488a37006a2a2c00b8759151d00d6b538a370d8e513c31483550572298200bc61326ed005600b801500ae01540b080350a1a14fa01ac07f002f00d401d80150886015c02a805900b600f401b88fd123e56b400b986f120900de01b838103be23fa1c0c0350076005422188fc83bf00f401b804b2dfa005401d8035123e243c00b839b085a077c872844f0a1623da0efc03b006a1e3424b87d6802b00dc00a88d700ae015402c805b03be245446488ff2b5a5bf43fb838083bf144c01b801511ae00ec01a891511fe183c35b81df11fa24143989369118623dc4308d891cb2243c4768d691211077e01b872b071d00de00a803b006e245426c84bd0832077a1c0c90f11fa24140f087f911e9077e48f85ed00ae015402c805b0a42147cad6890511fa005c8f6403d802a245201cc61103bd005e1c088d6802b005c01e803500724a9c00a881311ae015c02a805900b656b4476891924060e062828904807b005c36087bf06921e1400a88130c16243a00bc0170f0a0054409805700aa016402d95ad121e23d448c86150d2a0e0447687fb007a5d4c473438191ae0d440ee8d9f1209005e02b80170702040a00ad8352dfa235c01d8017002a1484291875b027e1fe448788ff11fa23d4482839b02723e02409d4a3123d1ffe357960c8ff70794140862725ad1fe636383550f7d1fde29191528faf3ab487047cbaae6504c74c47c3884e4ff23dfc2ab251d)) (q (ReplayFast.packedGroup 6 0x3654247830d0ea211847d583e3271507ce28983770c8906a638481a9192e1b2c186846720a106a679588c30f1e21840d48c311f3a1f120d4ca57145244c4558409d81021a9c11794a32f964ed414682ab18de07cc19a856503ea0df4a158de5013a1ed40d4422f86aa08ba21cc08129465f2c9da828d096231bc26284390eaa4e82262d7c51bc910e657c93330cee1cb43488a2908722902261c46f05660caa117c60b045d10e630e8662886f164413b85eb10de05c4a5f82fb06ca203c43096bd0c850fce35b815687db0fa42a843ab86720a948ae42fd8db2294215dc69529b24d12156c63504ee13ba153c3f5054e0c34009428986fa48a2009c01300fe074a009d4c9067641ec040814102b2143c96e83f50026183c15382ad05760bf434c902905fe2e54530828914650bf631a855714910aee31a82bb14c90ab652c8aa905fa05647f898111f2e14ec7c282ad1f150bf61a68a6c855b0f24c0588bf118e1ff43b99795127e24f45b2836706d20f8c22981bb05fa05ac9d64013855a409c1d5902720f608cc96e923712422ab45648a5d14e2004c55f43aba0f64b745238ac914ba4a84538430d8832149a156c2ad204e29c2156c2a715be0c5c0a082ad08321914293830c855b0a9c28786cb0e123bbc88a926307560fb4156924e861b0c5c1ad97251ee50a9e18694c9086e0204153833b01324664303870907d2026c2c7862b08ea10e40a0835b0a1e4b7403f80af03a6144c138834f102241140a583f28873500c1534437a9920cec38484750c0e0a9c1f4809b0b1e18ac04c9199246e050496e86350b523e743758f5287e718d42d48f9d1ee90e56097916d2cc2035ca9d9774861f292c53f8a5f0eba28d2186c30d20f6292a186c30d06764b22186ca83061a181cc338a7e861b0c344d9834d09350c36357860f14be433c09c8a7685b30b6400742b98a3e12ea148c6cd0b710a2628c829124c9098627081d284571a342a3421d8c1e1ea20bcc6970d5e0d3414c82ff172a45a43f488bb295e087408e8809113a05e41b297e3019e165c3e842238d2a0e5210ec299069a5e1c95a4215ad4e14cc45141738d3a17e499c40a78d5e1a54763889f113a4fec3fe876f223644b42798734812707bc10e898f010226540b98997012625fc36580a712fa49844c1870d0556106a049c2150b06024a10ac173132e02044ca8679116a218410a8991014e10f44be41ef82e6265c10a89910c1e02044ca80a712fa19e445a88612ca207bc0408995042a2644053897d012625fc35289812c2e2632049c21d012507be040899502e6265c10a89910cf222b488d89932ebe07bc0b98997042a264404089950cf222b488d899318b20d24baf821d131e183c053897d0bf622d44308223034625fa111c21d131e02044ca8173042a2644053897d0cf222d44308439125908760b989970102265410a89910cf222b488d91fb0692183c053897d116a21841a781c104ee10f44bf870d22664dd42c18347132609848c686f709ba130a10ac081132a19e4456911b02e6265c10a897f0c3a08744c786b5069e471210ec21512fe02044ca8679115a446c0b98997043a167cba08992843b05cc4cb821512fe1874053897d0102265433c88b50fc64a8c0c9834f2539085610a898f02e60874ac4977d0445087610a898f0102265433c88ad223605cc4cb821d130e36bc13e8992843b262c10a898f043a5df44c4421d8102265433c88ad223648540b989970d6e4aa44c283e90e6a15140e042158102029c0b989970c2a265433c88ad22361ad48e281c122660d1c35593b52482144c313958904462e7c07d83c0814f08544bf80a7130602044ca8679115a446c0b983f3132d08560b98997010226540538983131a043e2f988b0814f087410a81e90512144c0b982b91322180cba7822b066e0c344bf987306a64ed4313848b2b12088cb2a8b9f086e029c366810f09890c3604089950cf222b488d8173132e0d3c89286b90e4a264c8cd92ba85730aac10e870d0102265433c88ad223605cc4cb830d0af225fc1a791250d721adc15c430d843a08540f48081132a19e4456911b116a21dc3c78173132e263c39291fb224a0d244bf898d0b0a477cb17819302e23aac115421d8102265433c88ad223622d44308173132e099410e898f0d6a1854892897f050226442f689ad0c7d0876186870d0102265433c88ad223605cc4cb834f224a1ae435b82ab057108560f4870d051202044ca8679115a446c0b98997061e25fc8928725055613f410e8219042a0cccb3f91772b1113f60b9899701022654187897f0cf222b488d834f0d72264c8928725051213f4310859f2bed13f60b989970102265433c88ad2236449435b8989116a21844c895e10873160c9ce9588861f1c342008081132a19e445a887702e6265c89f83532266263c39292550432264412c819323be2632144c081132a19e4456914d223605cc4cb8289307e260a144c081132a05cc4cb8679115a446c144939912fd0a26040899502e6265c33c88ad223649041444093a866263a040c50d010225f418784fd0ebe024c350899104ee10e4002913f051913f6040830f12fa26044c68173132e264c357974728ea25fc2c19433239d0a2689f898e8103181c286808113265cbc0b989970d5e0c3c4c0833b13060704144430f861e) (q (ReplayFast.packedGroup 6 0x18405f80df01ae036c0028ea11c7a00941ff8531009a3c3c01790b902320f2404490ab24a20ecc1d7841d01c259b2033c0490a7a56ec71e90c3009242fc24290a507864b141ea8ea0809301347878045090242e408c8489214a14b41ea850b21864e5475095d300ce38f201fc045009a3c3c248803f214a136485c811900925f1c355932f2b7638f485980cd0a5a0f5447281f12185019e060842911c9012601f90a509b242e41e2804d1e1e3dbc02484d7218501267b7803f214a136485c83c5009a3c3c08c8491008a133c08888431c7a4a0c033403f890a00fc244853c807f013478790b902321244022802f009238f401290b3079203349ed84cf007e210c3f89283000a019c0da8f6f10f2404a033c06f0a5a42cc85f83ff019a019a024d0b900920446248804d1e1e09745a38f6f01c64f0a070c1bd035e43142bb901e808b034c0268f0f1fa2045402286dd217e038471e92bd0a8e121485290b3078656a43d840e19fa201140268f0f022a00bc85f90b30a8e04b424284e709b242941e183f92b764cc43db80e1083a0dbc1b886e081c30f0c1c292910f0206ac41b805508be037413c800481a7083429440cf89b214a2036c123284101ae0fb82ac807f41c40db803f202501366bd824a80930f24859404581a242ca01fd0711af606c40dd81bf203e4104862952101fe085a008c6c5245100060008d63002212146ab40018022355c244804d1986357c09483c9008a319c01f8d6700da00040728c912f8e0ad4024806b099d01261e480111aae0114633802f007e2104421884710424a0c41280491ab60f3c067837f2532306405f80df01ae0ffc9158d1d1886117c13a9736819f21243e0883d008a319c017803f0a9e15240d580530302034c67681c91a3901b66af83c9008a319c5a3804d19860114633806b892e0492026cd5f02b2131c0e980d1079200446ab804518ce12246b3804d092212646ad86e9266a310c20e806d0f2e4a1441487af08b2057c1ff806a80db4f9cae3806b992256ec60c404d808a319c01f8bd6809315342a58499074100466af80110a9a152473e40118222013466188150f3220743e0804518ce01ac05f8049002101ae014880700d6358c0228c67005e00fc603805300da34740dd81af036a34e46848ced19ee0b84070406d808a319c017803f100e00a402981ab00d6358c096804d198620543cc88210a9a152c6af806d18860364a088d5b073e1074980801180223242036c06b1ac604b40268cc310321e1c40a88210052033c6ad812701ba306403695cf0902053c6b340cf8a9a152c213839e80d7152c0228c67102a20840678d5b0052201c0268cc3033232443cc9285103a1f9c3e0802f007e01ac02e812b1a72044c6b9804900a606dc0d881bb19da342468e816903f608cc1248c431e26002405540cf893241ba024c54f0a92012406780c91a3a306481c8cf303ee05fc676406b902a01340cc8c91070601ac60c819b098e21c4aed419b898e19ba035c815009a330c0cc8c91098e20643c3806b0cde359a035c0c9098e0e0c27f814f2b46576c035916483331e640228c67007e4fe2026c1110099049e403881d008a319c017803f0a960f44a0881ab00a6034c68e9049039234241dc8cec82230f0c6af404d822201346b14111822204966b685331aed04463c08843008a319c01f8497099d01160228d5703320b8c16b8c0708cd01160cc82db1aa604940938d09008a358c2a7854d0a9615241e280eb059606cc0d78d731a3a0e2440e88150f9a20840cd823f18862c641e98d5b074212440884199808a358c69c854f0a96049c68481b103321f3c42581131ae6301c07581210596355c08183d7001e0b140e686c105a10b2e2a7854b024e34240cc87c70f0201146b1854d0a9244d2093cc0705ca0bb4090812719ee0cac2358572824f0b7c09080eb001e040a089c54b0a921b440df83cd0b39013e90287f2809b14ec6bb4045808a153c2a6854b0a92013468481990f8e1e042428d571cfa357a026cc07009d01160228d39024e301c0d8804c809f0b94176841a809b342417685e2808b301c268403f980e00fc661811d023604546b18d3909a2319a01fc04d0a9e152c2a4803f1ac6046408f8c671a720b7c68481990f8e1eec1be82b50596105201fc045007e0134603854f0a9a152c0278c67022e34e40898d0903321f1c3dd852b192203943b4807300de310c2008c188a57153c2a497c710f214aa089c04f18ce045c69c8113180e0b842f1452b856a10560c08cec809f013c0268113180e15342a580eb29ce10548c884911ab60e8441387cd0a563424172841a8a57153c2a581988a3b092c20d84be89fb1b2c157832a89e7216440f86ab2f221a3c8ae44efa65e15c48e644db89d21a92262c2a509b510e634c834d05fe34121bbc11b0f1508be9db9661045507ce2f58f32838f48dc6594195832a1f3462d41a98a3e5dea04ecf5f029a38aa040cc6f0d4e1c241d6868328da011ea518c6f2f961a9c25893b5045e02040ac80470df2071c04e8a2b1f52290a04ec159038e2b745208a1714621fbc51e40478b5a1d7c02392dd13c902069da94a32f962c6c21c860530ce31bcbe594a3276a0a340408de52b020274192834908721a9c11784b1055601fc37c81c703e61cd445f91e9051a1a9c3be81a90706) (ReplayFast.packedGroup 6 0x561caac825b0cfa56dc06a90590c1201b4b6d84dd02664a2a036c0030802014c6be958100aa0864697806d00bf0d8466c4055800601540368c950801015602980032b021004aac9587192a0e54945405380060154029405d859235246974055869256040fb84012ab22eec386870b0466095491b80e11a2a35ac5d6834319f60ad475392bf0f95014e0018ca9080100ce26c86fc80072bc40018f3b185a00cc1648f5d00a6015402f8249234501560298003185a00cc1648f5d059e3d0c0db8f3b1952092c02a8f890b4a0d8c7a780d903860924365957480a7000c616803305923d741678f43056a37bc79d8ca904963b4c08a802f1e8a02d47c485a500ba10747c18053078612147bb4053836e032401280530f3a20a4046845880bb058c76981b71e76032408a802f1f0601741de83c31ef63ddc2549334816b3b4c7a281b71bde3cec0648115005e01547c18163036e0f2402ec1951b0a08cc8d18f4e80ab37bc79d80c91da604540178025083a34047bd843b1f063e3c0cc82448067000c6f78f3b019230b4654824b1da60094019801d003245bc0818f5d00ca04b47c4805d00aa32a41258ed3022a00bc7c193db00ee12441d78f7a80bf0d8c6f2405d836206dc0dd8f451e86001c7a74033800637bc79d80c91952092c7698025006645bc0818f5d00ba04b405b80b51f1201540d881bb1e8a09247a740559f06045401783c900ee24cc7bd849708763e3a019c0550a8e000c0198f8300aa3e241e480e31952092c769805f087631b47bd405f8006017c7bb80331e7601547c480ef004237bc0648ca904963b4c01280b7019601842468077038a3dea02fc00300663e0c79d80551f120f2407780f11bde0324654824b1da600941fd81090a8e017c06595ff1071042620e843b1ef6126416940cb81de03c40018ca9247a02dc6f2817f03763d7202fcf831f120f24654845f08b218d420e923d016e35d4030805f0baa16ca02ac19b0067000c7c7853f1f26000c2428ca904963b4c79d8115005e00cc7bb8def004a13647c1841107860fec3828a770a2a29d2019cc2d000632a42d286df090a3ddc09680ef01e237bc0d58f8308220fec53f8a4b09ce0c0402a817f1bf1000e0938af1185a309c00182c922de006407880ef006616bc351819711c500ce5ef82d5016a1a9c606400395e237e46138c2d024e00cc125811101ca045c0d987471bca032c0dd8e4b0302044c2d281250922129c2548df5035e109408483bd00061e7a092c6450a4e37d2089cc2703761d1c065824b022200bc728853f0a8e0f2438e81ad037a044c013838b0f9a049477f80bb017a1aac1618061003a0714b0281ae838b0de4abb41bd8ba2172c167820f068d06b60dd8117005e1e7c46881ac83672bc461380330ba2172c61681b30a3e14fc25c844083672bc46138df90066092c0888117036610740178c2d1c9606f421d853f0a861694242871d0dbe1d9431a864d0c923794065856103760d8c7f28844837b2bc40198df9184e092c0888e4b036610742e885cb088206bc28981bd0932066c72841bd95e2309c1258111022e03940938349077a2a8454a81090f3e208cae583a306e60dd4995873883672bc46138c2d0302049a0d7cfed0292391a0d6c3631c010496119825516be0492019caf1184e30b40938033030306043a187450b4a151a0c0c53f0a861cf42d2403395e2309c0198c2d030237d429f85a50d9a19120c0caf10066049c613824b185a06040d682f504aa3bfc2dc846b0a4d06b633d868f05860c3419141818d9a149a019caf11bf22bc46138c2d024e06042a3853f0e8600cc21f832506b506065788c27185a049c2d286c10d8e0bac0c0819b8a5e2e920c0caf1090a044408b80e5020e1e7c412807f15e210740938e4b0a861d9431a862508ae0edc64483631195057e91c8aa6824f049c0368127184e092a093c18102be049c5788c27251206b472881af1bf2066c1af8e00835f04ac16481c517ba0b342fa41ad824e057c0c08af1184e2dd420d86df035a04ce1648132835b057c0c08af1184e25bc0e182493046086c256419b82be06045788df9033604440728f130f32045c01783c71c95066e0db81bb0226001c6f2419987921e7c3cc922b078e0344700418195e230b20b6c49104b9057e578816d185a0b246fc82cf022606dc0928c27056a049c125811101ca057c78987a306be1e843678d0f0f9a1f040d68c4b0ac6556c802416d86fa05b409582ee82db0df45788c27024e040c07880ef02da0bbc0bfc5af17bd05b607780f100322bc46138c2d06fa049c05b80b50c660bbc2d785a7276a5e0412d4169943604e4511415f9c7e05245788fd4824f2bc45d241259c223e82089cf9f02923832088cddf02923b8a070c253155503068c587e480df017c57b406782da07ea026d6990d8217f2024c3bd073900fe01f90b2808b07bc54f8505152900fe01f8045009a3c3c0248f6f00ce02fc06f80d701b600147508e3d00de42e408c83c90182107421390ab266a4294070879b0f3e4a0c3ca87bd2b1e099cab740e180923dbc03790b9009a3c3c08c93f8818301343a98f0e80df01247b7804500ce035c06d8dd91c7a3a8401f84850902429472290bf28ca053420e84271f4e42ac1b795c280930124033cb77008901260228067009242fcbe386ab007e))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c682847521b903169bc83e9012e141433593b9240622d44568877223603145248a55146218cc2a28b55082d031645c87731166216428f86af2242131c0e9815900165a6489781230692044a04bc097158e08c454e894b151e147c04e80c189b2074a04ec1290015025e28694a31582183c04b8a7f26d2106454e4097a9462b0452c872b29920a9c19f8a2b04ee12c40238a9d026a05acbc285c70fa64b5455940778a1a04ca026c0df1059010e21696428057467c04940298a0a024a012c12f009900866cf8092803f36ec9e8953f049a180c256400b804207c40b080d7017e5964037837f009a5984be3837d020603bc0718029007e010c002879107d6002c00f8e6b1bc63c1c7908025029a06ec79480150a6e12247968f251e2a10a41e4811f0e09007e00f90891c5a053484a80150a6e425c9f7908e803f00fc1a381f706861e44002804301c6007c078837d2f8e01bc015811703764ed4083879b0f3e4a0c9158077012e14dc2438485290a10441a09022812f3afc87a8e550f4e1134b9b4077879201dc1e680c521d207ec880400b80860df476b8f611cea002c08b81bb1e8e0ba4083810908ce1e7c7c695711ef100a603f820e8043058429980d7005214ec29c802106fa0244afe965900de0dfcb4f8443020603c404b83410e121a9c2fa8d81091d00ae48b82ff11dd008604b85330a76058406b80bf2cb201bc1bf804d2cc25f1c1be8103031a00ac010809c8057375c0a68e72804300840158e1d03760064096402b805600940a68f511f1606ec08f83c912661244060418d9f0a0534726412d818237846f881170f4e107421383af1c9103060158025029a0ffc7c58ed50112047c1e4812c812f14cc29c853b02c2035cb2c806f06fe0134b308159012e440cb7590911cae4184760811f079206ec623879906fa040c79380e31e25025e29985390052058406b9659009a025cbe380c082271b349ef82f281830154060864508860df408180f100420ecc37284fc81830df40604097af8e14cc29c853b005207c40b080d72cb201bc1bf966106fa040c0778021003e0244221809700320eca04bc5330a7201bc31584470bca025c04083330eca0d1c0c69754812f48fc1ad40918dfa1912028c62d247d00a604b8533005201bc02681412c3600b69048f1b124d00a604b87550a6614e429d872b02c2035c05f965900de0dfc026966106fa040c008802100520144089802d029a103c1a18e332836374a016c0e306fa00b46f58ded0122376a016c37d017e00940cd8ecb1cc23b4476781bb005a10a408f83ff2cdd066e0cd84970089066e8238f66822700ac0898f8b1be23e147a88ed5023e00941ff83c9037601dc096d66d28a23df2089c14d208e38e2028c09d01ae044c84280511eb5044e06b812d1dfa389c0898f58825b0f240288e6d258a379a028c14d28363742014c37d005242447ae8f01210e4fbc845402986fa06b4077870b081e1b1c1a18467217601440cd90b51c6e42b474e909d037600a408f93f2812f596404b80150a6204b404b85210a6200540f881612cb201bc1bf804d2cc25f1c1088163068e00fa108c21125363e92108cac125364e84108409780de01349a4837d020603bc00f809684230d0cba541f1809a20b40f8420f8a1a04b20f8c6c103e21c242fe41f18d82058406b804d06fa040c07884350d462e9cbf984e90646175c2f08533097e07c2106d72514e107be1a1803e809b07bc0b080d700de0c540268e9b0bae1784385879103e3111c3228d7083df14cc0268791007d079e12c958704b506ce0d98a82839b1d9401f41c994022d2456041c588922b2a0dec0df0b8906ce53a851714ed06be3c48e68835b00bc80c40df8ec608ac06f86a30ec613c40d687630dc6195a06fc6a302561d8c06f86c1095506b680b83ac833b13a404740198032007c36682e683373c248508e2f1ec6044c84f4199945e288c28b8a20832b0b0c0c141878bee474a0c0d4bd068905fe35b8463267a22b438b85b50b76592204cc6ab26ce026407f81e6813318249a68229045a061c04c809b00ae0e3a0bac75b306105a63ad97ae82c7180c95c91630a4d04ce09986070cb104f655982ff14a504ce09e8133027a049c8b891730d4e562c7598723064e17fc109413d824e04f49fa8ba4827b049cac580811d6504ce09397c6825b049c081802108de3b82093c6ab2ece0ce439185ff024e29ac096812701261aac39185ff2ece0ce4354814102ea29f2096c1270d561c8c2ff8aa6824f024c35587230bfe5d9c19c86a9067a04b40a0812704ee05a47c98503144504b6354833d05ee024c35587230bfe5d9c19c8141024f00142d58d232cc22e92082c1050c71045630686508227125c09e411188f60fc2086c75b0b35042609685e281b31c3426140d588d60432065c2af003e03cc9cb40c98d8e217a05bc81f033902d630d845080fb163c2b6406d8c02104a02fd34f00f90176339907480231484008405580a632a402a8c27192a336438687090f22495c02e4055816e31446df85e10bae1c342238da508520be45434053800656dcac0860900a60154108821908025564ac3940f04b601b402f80b5016f14cc6e240b5a45e31cc0d3917a80bf000cac0805504321004697805300be35f2036c003281e147c001840100a6560402a82190422) (ReplayFast.packedGroup 6 0x1c3c3b2406380c6296403b805d159201945638635012600fc19b8a2b04ee0014b318aa90462252c54e8a8f0a3e033a03bca6d00ba2b240318a5900ca2b1c049866b15510196286812680c7024c02e8ac9056a018604b8aa880bb004455481cb00c22b1c2f6805d03de146c8c2405d8022072c5548061158e1414031806514da0504a038f93005a127402e4065866e00fa031c01103962aa40308ac70bda18d401f83450e4e58dc3a78a9d0a46138a030c01100ee072a02ec8b50fc6245c451918514861a04536403da612014a01cc50b2f1100b638a87170cbe19842de8bcb0641008e00886cf0eca10640088ac51536024c92c8aa6803b494400e80230d960614b19401da4a20eca00dc6950e0e16dc8a7942c802f08e411d401180221d6c1ef87550eb2024c00d801d002e14cc3a185230a4200b401e8505155228ec01c8aa6807b050402e803d02bd01767b88f691e760d0c1af8f5d06124fc201ec02d280e04e451d8039950e2a54111805d1549005e00e8093003600443ad83df0eaa1d64b538141005a290451d88eb148623a400b81390a0a3e3c01c80b8805b0d2c01685ed006a064455489011206202c20f402d82be2574553401d80221d5400e96a72d3a024c00d875b0eb21c2c5638ac3002e29140ee92a101c22aac18f8a5b1006154c3b887eb153d007600d80930eb61d543ac87430a4614845638ac312362a4454f8aab056e1fac0f08a5b10ae2af415192491a8a5b64522401b80221d54537809300221d6400d801d0bda29b4531942d116a22b44309215005a00de519963514cd00b636383592d562984beb8a64803b00443ad8a6a803700443ad8a6b00221484b538a3304e2184c01e401180220bec0cd4011803a0a941aa80110a66513c38586c707b60854207802d272e006c8b2402d854a10145b9401d802214cc3ad87550eb20854904840f2ca6172c03796992d0a0d1c0168fcf124e40cc80e4011806e01e400e806106aa513c3ad83df0eaa1d641be94f522e64794008806500c60ecc2d8810515322a740228a9b0b12424a030c40f003b01849da801d06aa1cfc03091c10eb601ec2d5870b01da028c043820a814700741aa873f00c247043ad85ab00f20f7c3aa870b29ee1394049834120d901ee03c85212831018639f8079006e0d543ad83df0eaa01848b993b7025625bc0768093010e0d1c1d2834080c31cfc290873b0a4614bc03c803706aa1d6c1ef87550e165c4c049867b0bea4edc4b7971305661a3c33d8341091e186499a8330803b01e41aa83df0376063429785230a42275c43d9309017a02ec8d18907003a0184abb807b12de0e3405180ca831b063420741bb83765a9a082c10520fe3c0c24a8efa83774ed4b7c80790a46508c980412b9bfa41ac1b0902481973cc476d8fb31fd61bb47db40a38b8208f203cc0370eaa0aac1aa9713006e1d641aa80790a420aac3638bdf30a204ac8ba4079806e028c3ac83552222176c2e5944f2d4e103c15586c701962f7c4f3813f2c3601e49cb971d283a2e22051c0372ca61d541a34037814600dc0cd96a706aa4d543ad83df0eb22c6c146809303760b2416041bbac8e40e429f856908ee3b9a0cdc70b04963f3a0c6d6a712564c2201bc0a3054a0d549aa86ab0eb60f7c3aa870b0a5e148c39d85210e7e03e401b919323ca04fc9e0807904960634042826303860a5403083af012603e409f80792b2e119c20883411d2e422c8438f011c5241f484083fb0111063614680931636565c6fb40378e7600da051c35526e60a9419a93550eb60f7c0fa85e50ba60a941ab828d0e161cac0498b1b1bca100405182c9162e104c39d846682f3586c204417780a639fa0a9cff71cbe0334701815304323f320a9c1531fee0334ac08e0282a738947fb80c71d0104ce2518290825f1aac0bb412d8d560afc1954117831e298a089c58309f6607a078c4d90a4d0176361870b06b244540d394332d8a4c3402e96bf0752120a071c591216103161a2803e808f142cb3d4013818a528c06280131b2a0e0c04b872b008e038c07882a71d1d03c65358911122605e455840e3812e031428780131b2a0e0c02382ff0c0a1abc1f680e31482447cbe58a2881c70314302801307da025c6ca8383008e0bfc39582a72666199c1a780ae808f1cac52b860f054e286413b947914a5004e062850f012e1caca51801305fe011a009c097018a143ca51872b0026011e5268a5716960f8c28c8daf0cda0a9c46188bf1492286443091e9008e4782009c0970e561a642ab80e30c360f8c28c8daf24ca22fc8f4804714d60c34a648013067d011ea6484b1008e04d4a768a9b0b222a5a071c72b151a0a9c50f87ef1511031604b80c501c618ec52d8a9105fe1a6430d8daf0cda49944608a6f0b06216455a93130b222af4561913f0c4245fc52240e3818a025c35785050cd64ee44a592030d2a22cc5268a61146e216417f97e30b06038c54686272f820a04c3440e3adc644fc54540c5812e1cac1f480c501c6141433582312406298c51c870d08ea15141a381cc81c7025c357872b14b62a7c17f925914de1c340788765007e038c1a3862b03d20cb2078c3e90c4a1804245836d148a447c51640c5812e1abc9bc851f018a296c55e82ff0d3218540718fbd0726054ca5940e394b61a6417f872b0eca2b0c01f97a90f22)) (q (ReplayFast.packedGroup 6 0xfc1ef827703ee02f44498773019608cc918828d15dd032e444876f013e024c00180650be20334436947f22662daa05ec08b013e18d40018065007e0f7c0318277017a032c1a4834f14ce44cc89d9453162103365b891331665032e3078369101620243b7911b238a196c35b984317b20c445b840bd887a160c045863500060194049803f07be018c13b81f702b2051c16080ed0b56136c081409f8006183c1898ab48103000c1a3407f80ee602a038c6950cba196c13b85f10c1e1c0c8e28f05118622fc46387d910c221a43b787732c9e34948e1807107ee51ec1b28369019a06e40a7837680cb000c55a809300ca2a5c1188aa280cb07dc0018347012609dc3078491154614144a590990cfe160c26e86a4804705ec3c787d9273608042c194331465007619f803e80070074001850d00fe151c001850d2b1a3accbe38080803b0194001c0110ec2000c05e80cb003a008c5bd401d803a000c00880cb14e100760088003012602f4065801d013e28bc1538a5d1506106455086b3246e4e0c556409f80060074008907b145d007608282770be207dc0018093019602f43b083df00221d7c3848a71156e01fc38386970b22154c55086b30226027c146801d28662afc8399689295a222c9c6849306be0c640a08110803b1aac38485a92536192c00e409f8e12154c3558277013e16a4b5f86cb246e05042b98f4b1e9e5acc1648349174d027e2d18fad029e052c70f809f1ea5044e06580030ec200443af965900de598c2d9923702823d4a088cf2f1e7e4a6cb2f410583ee000c08240cb80061d840088ac50006032c19c833b020b004437840e39c02598c70d40cb8006024c3b083df00221c24a6480e320f609fc0658ae72cea2bb428191330aa60a340cc82c10a664182065c011000602f4049876107be032ca6480e320f656f41a48c3104fe09dc0828ba1011a1992082c277054a1c242c8843710de05c4a5f82fb06ca20341d586ad0d66101453a40e38006004406583df2f961bc2065c7610006004456240bd8ec21d7c00740b9869a183ca068733291e0da41b2888707c61b2408d863f0c82164c14740ad82f644c4b6981fe80071d843af8003001f0174560400387be000cb97800f015a1d8451440ad87be000c00780ad017a0d3462c8a250b2230c446083170d5e13cc05c40bd87be000cb9740ad87be000cb978003001e2894b1c8087942e44cc50d400387be1c74001925f001e41ec50d8093000641ec00787090aa62884001907b001e4964511401d8aa650cc93a862d222a11b423783d32c3e044400e4003810e02b404386af07be004430780bd054e032c17f869901c60d241a6834f21ce070452f85ef01ee1bd4a568a6104ca4e3c5dd814114ca140c00140f78b06162404140e38d320bfc3338d0504e2160c2c4849b0105032e04380cb069a2922065c0bd01260044153808718b222fc8f487fd1492292c5288503031d030e2c185892866295205ec087067d02e65128591143210e450d40878e36003c3b083df00224d845148087069e286450b82ff0d3244fc513858908b612c40cc40879452289462c88c70ee6230442c88c310ee1e3c35786970bd61644a359467296a1354bf1855b04ca09ec1e48d851fc615e4b778ada801f021c00780ad8ec2008c5354087801e1d841ef875f010e02b489f8ab8815b2904056974714ad02b615581f70d5e497c19c95bd0b9617a430280ad0172230c6c687d90b0602f45d18b372e36281205ec6cb0afe600416c40b98d5e449452040ad83ee2cbc5fa81570d96064cc0085810afe5914a5f40878556003c0fb86af0ec20f7c3af85630c2a021c146942524be0ce4ade85e90c0a0d248e288c1015a230c3ec85630b5202e45a986f32e362e6a05cd03f1b1a09a459740ad93fe07241d54087801e1d843af8c9b010e028e5a98ab0810f1abc558947514ad020ec0f8a3280f70a8c93a9115034e103407b400f84ee183c357870900f60a8c00780832c721a5c2c8946b01c610f410e834905f6222c51991bb10b258ec5349751032615aa041c00f0be209dc30786af0e060f7c04380a318b23c1446188bf118e16243ec88610ffa1dcc05c896503b65d14056808b07ba020c4a240b98fb217c41ef875f16c2044c5348a330d9609ac9c3808b2889028e1a68a66810f400c533400f80f609dc1ef95bd0692199c307876107be01ecade834918b2230c43091c30fb209dca3581f719360a3435583392c0e0bec0078171207608040ff83ff162101ee13b860f0d5e1d7c03d82ab010e1fbcb1c86970b2251ac0718a31087a0d2417d913f1116221c52a91bb22365934920981d2ea212540c982f1149d021e2f882770c1e1abc0438a53027a44fc34c8f9d295901ee13b807b027a299c1a68666810f294cba38a3c80f71fbc2c8821d149101e692e873480ef2aac31d8aca80c700443b24061818610a41e5912880bb0184049805d1592018c03b8ac707be01ec302807880c3024c043806080f7024c0308a6d00f6021e53f8503155101ee0318077158e0f7c02e8ac90c0a0a9c3888a2a80c301dc563806114fe1814031805d01260a9c56483df14561c445368079a4be004c554406180c601dc56383df00ba2b241fa809300f228ac826827720065ae4536833900c101e603b8ac700ba2b24049907b00c101de31a806300ba) (q (ReplayFast.packedGroup 6 0x1e001808f0a6614bc28f849d0922001c0138341005e00ec00480491dbe3cdc12e812701de3f1c7ee8fe9025615c2004c0030922023c2978533000e009c24e851f068200bc01d846b024e03bc0048fc88093000c248808f0a5e14cc0038027093a147c1a0802f07920124764811917ad01260018491011e14bc2998007004e127428f8341005e00ec235825d024e03bc0048edc8077046c08f8c8123063182017c491096a092c1be8c9525ca046c08f82cf0592503c08940278006001c04785330a5e148428f849d0a26014c73f8ff51ffa3cec1e480271dc612d47f68427150e02c454840278006001c0478533093a3fd42978ffd079205b479d4007800612740038055011e14cc297851f092211ac09e80271f063c748798e4b215a097487c83c5077e434c871848d0ae212cc19583b10ade04bc1a1834705620892013d2ad08d6014c248802f0966000c024814901a2014c0138ebb1bfe3c8c85a9603025e1e7c3ca956f068e086401d905d064609b424687ad21b5009e00180d1035a0f24267825d1082377c7338f0b250a04bcab78347043e08647758ef5004e09b49ed40499f123b4c1e4811d17ad00be024802f1ef501267578147023a01220a3cebb1e461f0c8754049899e09744238e6700923c6209ec055049500be1de8f891ce204742678049108d001e001808f0a6614bc28f849d09220d040a583f5000e12d41258c9d25ca046c08f940f01a204745d784271869001e001846b0296023c297851f093a03bc0038f651942049c004c67b0d0613bc09584c0800f000c077834107ea11ac0a58111011e14cc297851f093a12440688007024e19ec34184ef098204ac6168f671d9a503c1e4811d099e00bc5a38e6f12662104423800903564a1441280ab08be08cc138863523663d2a095c0030d0619ec23583412b3204bc08285c906860d1c2b782b10811001e068814b192a047c62e9599079204740178c8f12660d8c0db81b1191632140038c86824f060c2a9810481df000c0478533093a03bc07f810503061e4464a410580060d0429081051556004c565411f994a052c66a411b9942052c66841139872330473d8cb7023e009c0db93da819b40dc1254055a06e0152062c6470c9a11ea058c0c7084e403c5de8a930f2e02c49df408f811e40dc290851f0a2603145568a87019a040c1108aa88207000c4288aaa819b000c0628aab011e40dc1108104818b000c04781350a42147c289810315962a440628ac71b5e22fc8f480cd2c1d040e290851f0a2614148ab80cb23b621343b888b726ae147c2898ab1151207ac6d78ab28197141454983e309f21dc445b9357156d023e00184d9011e000c06580cd1556041411094030205033628280cc8223000c48d85051201032e00180cb093a3ca40888003093a371485f808f094e1692088cf9301ca124429890fb1ab24412081ccb3029a30ba065c003093a040c06541058a42147c289850515522ab454386af0d2a186c9008aa28207000c09184b7095e5964037800b06fe16e46e292e50681033600185211596031456386af0a3e2a4430d8aab093a144c248866d1b5e29bc46088bf0e1a0aac3f6885923d2154c26f8ab514b6004c349803f17a20bfc8908341068e165c14e8b47212a583c0f48f2905b64d1a065cce5049503160018aab0a422b2c28f8003152219b41888a6e817b189c30093d72f5e104420982852cb902e6943800a813f000c062407f8022616203ac00303dd01c6873820c80cb0f6c23c9392809f44cc51f4031800201c4018800300fd00c6001800100e2013c1a7860f238a055c46180310fb2080c03a404f8d6e000404f923102b208cc035863500c61b04032834f009e2edc53a862b1102230cc05851326dd027e119806b0c6a018c3608065069e17c4407826b0c56013c5db407f83ae2334b1c82770be215744b9807517d602e43928a6880eb01941a782770be2183c8e28f051f52447c46185950b26046c3ec8861270e4ef48e140718002233403290030e06183c13b854900e2230c1a791c70d6e000c03a872500020d3c381860f04ee152403888c3238e1adc0018a9f009f0194bbe804e80eb2d9c534977d16d101c60eb87d90e5e4e1a032c1d7069e15242f8860f0e060194b958889110e21fc88d87df301610acc04406583ae0d3c2a485f10c1e1c0c03288c330161084214887f0fc2491a032c1d70fc6465c2119808809f18d4119806b0e56018c1a784e1009e230c03f404f846601ac31a80630fb22184b14843d2e1e2d32000c5f10c6a019400180012006013c5b880cd22660d3c0eb806b00c601c421e97dd0b062f1c03a8bf90f720f845f34075a3aa4e740c983f317b101c600180650002400c02780cd11121f54030d71b0125013e000900300ca013c1a780611479013e001863500ca00fc03186cf000209dc307804f0cb61ad435b9843094a537c3c9948b1e3e22d422a8159023606fc28987d904c220144a982dc809f09dc2f8860f02e6471499c88c3117e231c03887d910c21dbc3b981d9238651ec1b2836907fe1b2408d8307009e07fa000c065013e0004030d13314cd000605e80030c6a0194049803f07be000413b81f7051a40ec70a95811d220184a3e8b3280c3183c38193871b0e1f4c3ec87dd00ea446c4078893273248c421e8061238502f631a80650126) (ReplayFast.packedGroup 6 0x47454681d5151e060c54286b72e761a6c5444043823a006c54688f914c2010c5498011114628dc1218a8880872a1c08e815f14c1006e08e80df151e1a5400d84c709b22a14359804314e6448c45988590da6160c03081fb0cad018600d811d01be2a3c0218a73224622d43ec84e709d60a0c2168a3700c20722021c60101be2a3c00d84d9150a1acc27384eb098e04740218a93021e449451b86270506194c2c186451d8e21640d140438036139c2758011008605e200dc11d014e29cc00d8011007a188c0b49305069209940ac8a89039e0da200dc0a714e6142c08e80df151e1a5454986af00361c340879125146e189c05e97c103c60994544937b010e22d4456878f0fb202b452685530c8a07c205ec0a714e6142c54980df151e1abc0879125146e02f400d85830c9e067c208940f30e5067e08e8383033d02f608e86270a1602f491283830b06067e8058a88821f22fc3b781f50239006e549811d14c2006c51b810f1511006e06f8a8f0d5e029c539811d069a5dbc00d8297053229340cf88bf0ede07d69608a88833f142c355936723f64ebc54585130d96587c29f81910809029e06f8a8f03ea2a14a4f8a93150e047434a9849115a446c357808511721dcc4598859116a21dc4158a8508d623ec47c81f10d9a144c06a84bb03fe2a2c89f9433033e29842c1916b069a029c36a80bf09aa100c181893283ff11ac08e869501fa2a220fac11d01be2a3c34a81f503f7004454997d5150d07d6248811d01be2a3c34a8a8725e6144ca50864483e3446c8a69241273260fc54582a9146d057e3358092810b4494bfb8a3680b7016c105808480430b1c2a98021154e1cac049814102be1414654926919650086010981b001d00861638583004207c45328a6b2ee2028e014986e8043160c0fa802101462ae2010caa7001e1a54163872b2866290485e81dd004107d60dc800e83e3003c2c480a283df299451d824315450786873836703c2202c08c8a6d063629620f0c6af2ff6308408d41d9947244fc54c40198d9a2e7c23980f30032112c46c41d7824e112c04040cf8022033a0e6d057012505e60088179007d072604381c9145d072e3fa8092810f288c049866b1436021c11883111441021e0498a23046228844a58a1f0cd6141451593b9240622b488d8a170c66286c38692130d9a021c9da8a2701024904355851301f22e7a032c75700c90726008803d06aa027a026c4e900990716297803e838746a4016417f8a2e05fa0d3c61d034e1f6c456865b0e29033e0448521019d0706008809e837f05640e941bb90ee2184b779689032609945c741b98d5e183c2f686952c3106de18d88bf22b6491489c41ad86aa00f20d5d13d14b1069e0ee83510c3a1cca0c2c6230a4d03261ac803c80970504205403d8022228c00892a500962a9c00886c70e9a0054025924b1b622534520810315722a3454d81cb0a0a00f48648ec3047e49fcbda404b802236c4025822b034e00449258db12b66061406441a7802200fa0d1c6af1166230499f942c81e3150c0789304833b01542a9419b81ba5cd20ccc507222d06462e785e10f650636bec86a50049062e00285330e51037e27480df0c6d010e3118042830b0b240124077811e14f2001c00300ed060600181c482f7000c0ce4179800606020bac00317a9038600180e0808b000c022416d8006097a0b2c00304a5055e001904a829f000c1a0414d80064c720a3c0032e2504fe0019690827b000c969412f80062472095c0031235018e0018062824f000c1a2411f80062a7a08ec0031521046e0018a448233000c563411380062aaa088c0031595042e0018a6e820b000c55e410380062b0a077c00314b503b60018a8081a3000c51640cd80062ad2065c003068503163458aa481631364337408980221b14290949f243a58dc29293490b96176c26c846b01620f6c0018343011102c6008987a81135964b42809f08e208b406d9296809338ec761403b8c4605a40e88174806721b4049402facb20ed2004c009002261ec00380090022442487f9637293e05047cb815f089e00bc09c850b14bd00be00180e11206240453282411475002600180070012050401780e1246e186c0198a6510a2501c0f5815f0bda0594a3d88b1069222d44568a3b10c2446c0d182928067000c4a580e0805f3e5c1ef8f8e80130024188802f0076000c00390ff0e1a124426c91070792252c5638daf117e47a4019960e8077000c00390ff0e1a10742488acb0196136488383c9006709741258f2c805f10741ef870d000e009e125803280130c4455481031559001e0018009000e050481b808f0a661274013832903064d9481b80ed2b2e04fc0018063018a25ba013c0030012001c04785330a5e127424890b51f9642b408e83c9099e21043cc80cd02163c2a004c003000e586c0a09037011e14cc297849d092204441a083f50012053cadd80ed04961044a2293c1091a05e46e780270af6377471a8e631ba604649ed8089035638c40c583791c1249e40db8e228013001c0a090370012000c017834107ea001cb0d8141206e023c299852f093a1244add80ed04961044a2293c1091a05e46e78fc91dba39e41e480891e9a3f140d58379031649e47cd81b71f6100be04785331f8e009e0038141206e00269b283290306092cacb94b90209)))) (q (q (ReplayFast.packedGroup 6 0x32048c1bd153901b606f8ac8801301b400d8047285a22b488d8099154211ac26c80930a0a002404883df0cde00fc05886ab0d9a154c1e08575038d02c604980070d9a02e2048c00700aa092c04840998a3236ba036c1cd0035011e026803d293e004402394bd0692003434a942d115a48548a680931816141408b4047809a52f4008800d07c600f41a4949f153a29b428a81ca807752f42f98ab6807361ac0e440278d2a00340088aad0d5e009c00d861b00761c4c81a9339116a22cc2898645069e21dc42c86cd070e11ac01c403b8be62a8a013c625004e17ec2fc8a23093e29da013c00d00222ab434a8713116a22cc43b8859004e2a5428f977d08d62a94366803981fa2a8a013c00d00222ab435786950e2622b488d9125070e1854059400d9552003408985f9003e009c00d803930b22ab42fc86950e2622dc3d588ad22362a54359912514760e1c89393b52482288c09a851301a605640cc809280732a5435986950e2622b4c2c911b155a449451d9127013d009e00f800d02262aa434a83f5152a00e401d8027155900ee5328695007a0d244518a3b0b1a024a01ccaa9001a044c00f803929d22ab201cca950d2a0fd4013c0bd03d9007e00681130bf22aa400f977d0a3e527c34a978908d62ab455284ff0c2a1c6455188b51166161c43b84cc803f0034551949f155a2aa435781130d2a152400d949f07ea2ab430d8093004e320c05888b5115a1e3c699911b238a007c017c1292cc1007e0028657046a160c51d962f224e07e4511400d82262aa453b801f005e00e4017800d0a1603c2006c00d0076011cbd7403b8a161364235803f082211f410c81d6801b00ec91297af001a024c28580768077006c3138621278e15c404c8ec4805f1804554802f0076006c3228527266a372c0698ec5040e4f549e3403b8c024bbcbdb81d10a165a7c06e81df007613ac2a3403b8c02500cb4f402f805e142c94a402f952a2ab4357801b0a4e475c06988c110b200ec2c192250cae1884127802f1d8900ee76384c7262d007e53b86950c6a188c90e803d007605a4c18801f0b063f5c06480e701d61b0c570806c81d7006c54a86b30b0624044818aa528920e6c30b94b31d6243a41818305018e0f0c93640e7b06203062c180c081930e0c060d00b154502deb5d8a4680db142c03684111136037482484eb18e9028e0a78e370816023453b4041819a004405181030192046c05b87e3027e218430985eb0c7e160c6b481052d5a18a40c980412746042a05bc1ad0192024c400811b02165b6408940ad81c2024a052c39b0209028e00894e9007a0d24a4f811f0022042c31180a500765ebc089801f08c63f5c00d851507c6028c0ed81dd01a24f5c08d40a580220294c2c801a814b024ca4f811f0022044c0a080e1029e14547c980151f2d028e089810b012603848b040278126001c0a78055004d023e037801b019e03b4001844f011d01be037846b0d7e147c13080a307be2fcc012803f264a04b2051c51f09b2050cbc486ef01d61a948b7406f8a3e050c23584d90d461afc37d82b904c201bc090916b01ae4c94125408f811e006c28f8261014a43fa047c41d011e0564056408f8036015c30880a3016e023c37f80a5015b026406040a58d461afc23585331b52050c19580a5215d023e05686a302261364235808f0dde039c2998da9048e050a073c6ef0d461afc367846b01ce050c66e851081cf0f8c26c84911ffe33447f98555239a3b7c1c984d304ba10bc073884f105d023e26c853d011e024a05bc0570036028c2f680b7021e22d446192210cb61c4a087c5ed003602b435184d9265e184441988610c8218f4132858304e2043c1c98571085e0f8c08ed4331475043e35184d92fda301435f8c3f239a14cc65e8554816f17b405686a3027a136499783830d7e184455683e3156e1a6c05b88b50f1e20cc430974d0ab24b8c21784310c8208dc2c18abf07264cdc52340b780524d5a056c4ff0012024a051c635001e02b430880b7014502f60a7809281472adc0518aa2816f1a542f685910c7a2224443876f22365d94baf847e815b18d40078611022236bc46188612d6e033204cc007012501e603c809280af006c043805701da044408f80930c2201e69b4811280af021c088811f02ea006c31a850b00ae026400780cd0bd61644c0b84c700f1029e21e80d08133015c0438111023e006c06684e90a1617acb878079a3ae230c43080930c2247843e280d104ca0264089833707c605940b54057810e044408f8175003603bc05391d7118621dc02b8105300e033202bd1d7118621843c788c109d21a8c28586b70c6a1af406680570b061bec08982fb08c60f8c0b590d1026a042c2b29433069204fc03c40578d3e17ac2ac855b27365cb43e2838302e2034408d8265091e3bdc5f2816f00ad029e07783f5023e1adc381812f0c6a003c34c8daf118623043c78861019a17ac2c88865302e02dcbce87c50ab60f14265846508a606d49484087810e006c05388ad2236475c049894b1529029e04980a723ae22fc8f497d725822a8a053d2c1152d021e550801b156e1a6c2f68aad1816024a021ca4b23de294200dc043035a2a4c00d834f146e44fc155870d010e154c0c1814c810f010c0d68a93023a2a1454380618462024a00dc01b008606b454982ab0e1a) (ReplayFast.packedGroup 6 0xc408c869707d2047c097806d303a161cba8931307260e640d8984f0a1606d40b5955907064ed4b68855f021604ec0be408f823e00c408c8041011e230445f91e9017a044c0c0951f29da0f942e385bf0b860f841f380e1022f1a5c06640e180da1c0c01881190d5e042c0898463025e04ac44c82a1053e1dac42d811300da00c408c86af2982142205ec08f01c202f403681050c2a1c3445f91e9023e024c08b81e901b6044c44694ed029e0f8c098801a81b70aac460885900da00c408c86af02ae5f8c077833701b5045e04780e1020a230c43b811f006204640688117027a161c066413d812601b430a8c7d112a006c1c98113111a13fc0a6814e822f0414430887700620464bbf81570be2006c496811b06a618cc0dd40e1817a023c070913f023601b436582ab00620464357811701a222f488f819305f656cc17a41178d561b2c155870d00da00c408c86af066e5a3406680f903e603cc078832e81c301b489f811b0c3a023c46387731182216408f803102321abc07780e106925f8c2c180932fd2099413880f302ca044c0a7888c81c303841559171028d0386386824b29f1023e036803102321abc047810b017a490439881050c3a44fc08d408f817a01b401881190d5e023a05ec0410301023e1a68734806300c40e380bd011e00c205ec06d022602f400d8117027a042a05ec0e1006202f408d8113034a5df408241a583ba01b430786b52982024a070c031034a484c08280e10b0a0332070c1a50062484c082863307d2038403693e10726147c22041a58036045c085811300da04f63368092822f0c4401840e1806201b41a680bd8622042a018c041022601b408f81810d6e118c05e97e1267a006c4438031022e171c2dd85bf07c246f444680ed118604d430487e30392024c070870d055607a49da833522ee046c09e8349020a5cb4b95858b2bad045e05e811f0226045c0364031817a047c089806d006203b41f08117afbe59240e88615020900c6068806d0226047c05e81c9248600c4049813502364ed407040bd817a03340f5810b0e1a010403681ed00d2045c08281c900ae233423a811a822f18243518197063a1b0406c870d008245dc02b80f3022e069420441ed80da047c35b80410302044c0f68105227e046c01888bd0326045a0f6c8dd11862184a5d81c883d7044c08f806d24b2024a06dc1f30199018606d806083c718d4117400d801a0182024c04900c100260048060808f011c030400b8016018202fc05f00c1009e0138060804318d4010404d809a0182032c06500c100ee01d806080b3016403041df83c601820ebc78300c1038e31a80e2803f007c03041d184fa01820e7c6352cc507361b68060839718d43a041c98bbe01820e3c1eb00c10436086806082db05b403041c38c6a1baa0ded12700c106d69ec806083574f5c030419f921601820cecef300c10666bcf8060830b3f0403041798b9a01820b7c28300c1055e31a815682d74a540304169851601820a2c14500c10596be0806082c7363c0304161870201820afd49f00c105366bf8060827f5ccc030413d8c6a04fa099d64b00c104c622e8060825b18d49db4121a572018208bd2bb00c1044690f8060821f168403041038c9e018207ec62700c103ee312806081e7188403040f18c060182075c60100c1039e31a828c81bf0a0403040dd850e018206dd0d7228e5a7a06bd86b0355035606980d51476146400d88e902361244057977d146a01bc51f850102ce017206ac1ad148d034e0d68a3b0193291c28b8a3881734d0c51c401f87be1952007c01f001d01ee355807a816f1a3c12340b181aa11ac02a809880c302dc00d807f0192040c05c8a6b0e1a018454d80b10d2a1a7456084c514ad032608185f3156102c656280b70036018454d977d1572147c2358103017229ac38988b5116621dc42c83110d9a02c2030c103158a018455340b9958a2a9c0af8102816f024c0818aa70a0a252c56280cf15360f64beb40b3a5ee04e432f81c309ed02c656080fd15610266366918b0a39025e1a4803c812303cc07d928b05de1b94a42401f803e046202cc0590a89022e35586c1231a4e4c09984ec80ef41cc2f6837b206a2afa036c041022101a60e480d080c718d4031405f93ce4ae40349159045501260088049113e1dbc036404980be00440249249117201b69608ab680bf18840088695155a4bd454186010a162adc2f980092d3e127c1f6808b016e0722024c6b300220134538802f148e48dcb6a402fa8662adc2c1925b05f64ea415195b32d8d002e026800d00520124017804d001a002c2e885d925725ebc8c4801b2212146428a8a83293e29d2005c02f0092371402f8093007e04a400592b1059e024202fc06d005e024c06d853d00ee058c9e4805f25de0612048d015000a4f64baa8e5b03fa2872036c02f0cae160c8d88531098e0124026800d18024f6453f806d00524dc2036c6ad0d5e60cc5414049805e0134006850100da04c429892b1236244246008e5b0126371404681610392035c2e68049003501b60178093009a003428094031cb614f403b808d02c60722026c6cf009a007e049806d003e024406f8a9d04622aa2048c1eb155207ac282819d012d007e036809307be02440f5801f08d6025c33586ab078229b2048c0930d1a14dc0488231037a)) (q (ReplayFast.packedGroup 6 0x14cad98093006a00b4014802f00d20c5c00181d30a260164304969f08ea0fa404d840106b6463400780630d2a03ec098819925ee01f4113818500ce005c51d4059805a000c0a780b3155a29dc54a834d26c65f9a029c3170282024c01a80290a5e042436086cb00c6121407d816b029e014c8df83ee80ab0a8c35584df006b00a4001803507be024c027c50500a900d60168aad0d0e19d40148003009e160c01a8aa309b2402c1ef97ea809f0d340018aa30be64afc458811d154900d6001802d155a00a401a800f0096294435780630d120c5c2c18aa30be64b049be900b116222cc2898645070628ec8ae932507be3ad40b64035869a1a1c33a8003009a13a42f683df1162123c51d8383006a000c352943314a22a9434e91fc806b0304001402d802200a600180290d8e024c01685050166144ca258111069200d2016c03f062e032c01488a3005a0194006402d92020c5c0f78002805300b40148003007e0c5c04980cb0cd6013c026800c809f000c0dc860f001e1f6c9c986b709ba2a52016c029069a000c0178069062e024c335814f154617cc96092bf2c6222c445c80c5029628ec3b986cb06ce06ac17d81b92fe6501a014c003155a00a45568003007e00bc03483170282024c06592370e3e00b46598a47116606f442c80350692022c03d800f157e1a541ae837a80970a6434e834d0ffd011e0088074805f00bc0088058805f000c017913703ee0c5c04f8aad07be024c093804a805f00bc001801b0efe013400785fb00122ab2017c003009a003cc3588ad229a446c0fb8317005e0d34c1f88850a2604d40498127013e067c1ef813f014500be023977d00060134007986b115a45344598859062e2a84359802f00e22b7c442404780060134007986b115a45340238317157e0d340628884808f07dc001856300c2013402780470035018600191f50ac641cc13b837b00ba13a40308a5d2cce2ada030c00300c21a6c55b406180065c3ca6f405983ee0c5c04f4047800647d42b181f7062e01340238aad013e000c8fa986b115a453490a88b50fb21e3c34a81db00ae2a0c8a2809280af03ec00185fb01d60fa42858ab700c2040c0b1404f8006011c03481db30d622d445685fb0efe013c43e8abe809f000c008800d201a0eec4518a3e808f000c0348abb008e29b48fa81c11591011e0d6800e803b0074020c00300d217ec0078047003f01fc00d401d803e00740018069227a22d43ec82b5155e58a4040804e803b000c034913d115a453415a801d14d209440088abe803f01a415a801f003a0044001913d16b622b48a68ab704a2299a00fc01f000601a43588b5b0bf6009c004807f156e000c034913d115a446c15a912524820324018c0812265007e00180690bf6007c0048026803f147c15a86cd0511000e018805700b2007c03681190d5e449408d80030c664ed403991c506921cc428980188007007c036803102321abc03987310082000a02cc06d00e600c408c86af003e47141a6810a803f015c00f810b0e1a01642a980ee80b300c408c869900b2046c46387731182216402b849100da1abc097812b069e44848e883cd2fd21354137826d1265016603c88c110b200c408c806d00b203bc0478095a3ba077a02cc01f02164ed409a80790e1a22fc8f480570d9a1aac22580f90226586c049846100b25a0c076408f803e042c89982b5010101e600f810b11862184018806d00f244fc0ab80db014d01e608d806d00620464b1c80cc803f007c03c88bf00da0d3408983170ffa015c366803101260504bca80ef054610140318cb2803f044c03c88bf0ffa47a403980570d9a01b401881190d5e433c1a680ef110a0a8c06880f1011e046c07e80df0126007c336818f080a136400d814f03225e9a047c8bf0ffa5b5403cc317015901ce02b806d0c3a186c30a811b0036484c082405780da023c09a80570c3a046c9da80ac80af01e400d811f0156029403c801b023e02ac1cb8393008200c408c809500ae132426584c702260f8c036817523ae22fc8f484632476149c4608859118620cc3c7808f026a1abc381812f02561b2c05e911503ae067408d810f019a152434b919724b6226406880e9018e02a43b6877b0eee20e43c080bb086201cc3b3829f0536042cb4680ee8177111422f83fd264502a605f80a9072202ec8fc8153024606ba063c03106060462055c04100f2047c0188119012a132426584c700da05d400d91d7117e47a40898463247613fc1f18527118e1dcc460883f118620cc04786af025e04ac250842f086603940838073018e1e7c29f879524560564055834f06060daa05ec04100ae03cc365811f08c601b400d91d7118220fc461883302ea023c01881190d5e04bc0958583286615f408d8393270a128405480e5020e03343cf85992455025603680790036047c8eb811311822164020809507260e6c08280570d9601b401881190d5e06742c181170da501e605e80ed00da01e408f40bd883a047c036803102321abc3818041025e04ac1fa80cd0a921a5c0c081130e62118c46188c10f1e21dc4308859113202f4a6585910bd6132c26486d52f3a1f143649826817b023c05e81050d9603ec01881190d2e0fa428581b502d60e0c07080d12da217dc2c181632866066cacd40e181f60fa40e680ac817b03ec04781350226) (q (ReplayFast.packedGroup 6 0x1a7456493a92dc62afc89f81c303960d9400281e9069204b48b9833480170044005860f000e06b4000800300461b041558311010e0084b9d825729be0d241a780d500d215948a181a1003d008601080028047002c0088007000617b432d86b70d6a610c45a88612e5a00b2008c00b000e000c0088023069e00ac34e82570d6e1ad4016c31103b100ae011834f0022001c00185ed000228c489f8a55248222fc3b7803314a1008e008800100063c7c010c69b0d3a294a008c5830016001c28980230042004400185ed0d3a50dcb9d91fd11721adc3b981d90f9205640174021800e002c2c185130042008e38684e10306050c35180b68043001c1a780d50692002c0d680010c8a1b0415593b5228606848998081003f44cc9da86c10c661c3435180d900b6179a008c00b000e000418882fc8017183c00380030bda000402e81d530361abc81a834f01aa030c00185ed00ba50b445988590a26018c0009121098e14a404e8092800f000c0008017149250dc456911b116621640038a6d00165f8c07b9125256e025c538400b802e1abc3598a71019e298a003c4e90006000400b8a49286e22e43b988ad2236001c538800b069e4e643e48513037d002e00b8a670006000400b8a49286e22d4430800b00d252ec0118a688017005c519800714e2000c0008a49286e22d443085ed03ca00442c2924d0015004600b8a33000e29c4307800300022924a1b88ad223622d443085ed14d2020cb12858306921f1439b82650a26074c5788050801707943078003286e22b488d88b510ee1e3c34e85ed0d6a49042c291df23fa159c289855b016a064c1a4839302e2006c0f38be2800f00444518a3303c619c2000c0170002001c0058a71003e29b41ed830b00221504aef401f8006001c2f6942d116a21843678063002e00040058a71114600da005c0170002002c53180158006024c1188a648017000400a8017000611ac049800b14da17740278a648017001c00186cf0041001e0008015002e000c0058a6508d6024c003804f02020262005c0170002298c00b800114ca005c000800b14e2003453680030d2a00aa006c04d0005002e00f8001002a005c001804d002229b4005800d021a002200fc001002e000c2f98a66800306b4152870d0006000401f801f0bda018c0c184e9005a2ab454a86b722660e9c3528a3b0692160c3d2402d803e024c0018001007e018c274870d054a060c2f6886d116a218401680030bda44cc3529389148d00b600185ed10da22d4430823122661a949c48a38803f024c00f80010e1a00542a98003009a003c013850521761a54322841d005a480c89980b8805b000c026800f277222cc42c90bb0d2a00fc491892115421acc01a853f005a131c18186d6806b14ec85a84972b663c2a016d0ad0a7e3f2c263815b02ba600c9b8401f8006013400780270d2a000401f80150a26071429980930a0a001c8568fcb216a4ee43b7801f0a4e227c49189211542012420e926f04122afa00fc0030eea00d2000c015066e024c000801f0a26001c2938003009a003c01c88ad2236485445a87d90f1e024c01385050d2a01a42fd80451542118c97a84f5005a171c02b8168808b024c00180358a0a480c0bf924103b1007e0018001066e01340078039116e1eac45a87d91056024c013850500d217ec00a80090266067c00f92030d5e05fc01a81590a7e131c26c84eb09ce0aec51c816f06a6343a01ac0030126480c03485fb0e1a154c01686691471007e00185fb009a003c004841d0a0a248c4908a83011a5c6c75281372dea291c1c1801f02b24f3200fc08d0a7e380427584e702b605740b7884504e6232a000c337006a073c00f853b0a66018c034827701261c3400a86ab000606540438001155a2a84282818b0d8203d2000c0150e1a065419b81cf02b201a413b80030bf6024c7f0800101a618cc022814f005a461c04680e2808b2bc4b8340018c1e09dc00190610002011201ac33700d2024c00a8003006a144c0038527083a012c2828aad152a183c000c6b7030e0002025c06904ee000c2fd809328f622d445687d9242a446c0258aad1542118ca8f92a909ea04d42e385bf040a11a484c814907962ef40bb404ba7324904bed81d8806b007c031802f89d2074a00fc33700d2005401a854300d209dc0358513000605ec007913f00ed005600f849109fe005c001802f11e229941ef809f002a29c4455801b0a1611ac0d4806f14be29a45368167240606f45194015802a13fc00b800325f64d240af8089146629a4317811500b900be3868553003f024c27f8017000600bc5318a6502fe29c42858a5f0bf2415c00f402f87be00fc19b850b005d00d613b81cf000900be00184ff00d2220c45b87ab0bf61a340ac8093279a00b60018a7714ea415c0bf801b00fe2a0a014c003004e299200bc02907be00b40178069062e024c0a080350546015400b86450a4e016430495b30096049470582c90432278c1ad96412d8e055407f84bc809704a4a0196610db6514c05082cf201100d618b8141012600b400180cb08162ab4528834d009606dc665800f0a263a6c54a4017812600b401480030546015400b81590a6656cc57894032bfa5a7c0a7805903665f9c45688b71172446c3d5877302a22b7c09c834d034e0d9c8fd8a3b05f65b1c552401780aa) (ReplayFast.packedGroup 5 0x200240058003035a2972001c0050002001c0048a590016000c013801103d22d5c00780431496006cbea8145149e003407d851f00320cd2006c0010012002c1a4800d06a628c2007c0050002001c0048a590016000c013801301250036000800700122964357800316ae187499c85f314a50026006800b055600440f4870d000e001400080030126003c0138015066a595400b81bd003a006c4a580070012003a00ec0f10242017c0b080dd0121005e005801103d20aac00a8335026a000c003800d001e024c00280270a0a4ee445692150e1a00045ab83df002e002407d813102f22a0c1ee81891252144c00c8aa0802f002c00881e90556005419a81350006001c006800f012600140138505277222b490a88b310b200045ab920323a2476c2c185130162077c05c40158006001c006800f0126001400580270a0a4ee445c8773115a446c45988590fda0bfc00880f103d200045ab834906a60d9c1b2815d02b6099415e801526b222ac90191d123f6160cbb940158006001c00793b9116a20ac002800b004e00440f4870d12462484523826d00121074098817915060f742fc84072ffe5bd2004c0050016001c001802700760022008c005000e01040018007000201a406b88b50fb2002c002800d0022007489f8015148e58a455b40158ac6000c003800101ae22b488d88b310b22d5cba391d10b06005420e9773015e28ecbea8a34802b1abc0058085070d00460008003000e01a406b88ad2236003452e86af224a28c4018800a801b00f41aa800b802e002c5388001008d002e00b800714da0004524800500061abc014800b001a28cc87380110c3a05cc009830e8017005c0038a6d000a000c0058a63005200045248069003a17ecbbe8008801b001400b800714da000c0008a49001a068c42c80948023000400b8a49000e29b4001800d034621648e886af22420f3417f88f111e62d5c51990e703c21a14b1584d52e31003600180170016298c0038a6d0002292400280290a32006cbbe8a6916b6299a005c0170029001e0068005800e002c18880630009002e0018001000e06b40058a5d286e22cc42c8aa100222b2435997e30b222ada008c003000e06b4043800b155a00441ef80930a0a008401183532caa007a011c007035a002c556800300022974049850509d21a8c0cb84610d8250dc45c8773115a48540e18a47133e160c37d818d05f614fc1b28513069213dc09a85648043001c0008069010209dc89980e72075004600086c109d25fcc012822a800b000c00382ab000206b40058a5d286e22e43b988b310b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35796 : (runProg 6 (evenMask 217) (s35796,get4 s35796 0) p35796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h74 h78 h79 h91 h96 h104 h106 h109 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s35796 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7482 u64 64),(R u1 Z5 1)⟩,⟨(R Z1098 u30 30),(R (R Z4891 u78 78) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1942,Z5867,Z1942,Z1942⟩,⟨(R u117 Z2782 117),Z6789,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3806,Z7714,(R u65 Z213 65)⟩,⟨Z1212,(R (R Z5000 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6236,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z2937 121),Z6943,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R (R Z4089 u15 15) u79 79) u109 109),(R (R Z7842 u64 64) u104 104),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1409,Z5207,Z1409,Z1409⟩,⟨Z2356,Z6394,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7244,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,(R (R (R Z4735 u15 15) u78 78) u79 79),Z888,Z888⟩,⟨Z1706,(R Z5657 u114 114),Z1706,Z1706⟩,⟨Z2665,(R Z6598 u64 64),Z2665,Z2665⟩,⟨Z3359,(R Z7382 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7622 u64 64) u104 104),(R u65 Z32 65)⟩,⟨Z1120,(R (R Z4912 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1979,(R Z6006 u104 104),Z1979,Z1979⟩,⟨(R u117 Z2833 117),(R Z6828 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z277 u66 66),Z3860,(R Z7744 u30 30),(R Z277 u66 66)⟩,⟨(R u57 Z1254 57),(R (R Z5028 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2215,(R Z6272 u104 104),Z2215,Z2215⟩,⟨(R u121 Z2973 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4117 u15 15) u79 79),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1472 u30 30),Z5281,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2433 112),(R Z6456 u30 30),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3204,(R (R Z7282 u64 64) u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z954 91),(R Z4782 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,(R Z5697 u114 114),Z1789,Z1789⟩,⟨Z2698,(R Z6654 u104 104),Z2698,Z2698⟩,⟨Z3428,Z7419,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3725,(R (R Z7651 u30 30) u64 64),(R u4 Z146 4)⟩,⟨Z1151,(R (R Z4933 u15 15) u79 79),Z1151,Z1151⟩,⟨(R Z2024 u104 104),Z6058,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2883 u64 64),Z6856,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R Z7766 u30 30),(R u4 Z335 4)⟩,⟨(R u74 Z1317 74),(R (R Z5051 u15 15) u79 79),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2239,Z6308,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7031,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4472,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1548 u96 96),Z5310,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2503 112),Z6506,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3246,(R Z7306 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z999 68),(R Z4838 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z5738 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6694,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3495,(R Z7444 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,Z7682,(R u68 Z170 68)⟩,⟨Z1180,(R (R Z4968 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2083,Z6176,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6901,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4037 u78 78),(R Z7818 u104 104),(R Z384 u104 104)⟩,⟨(R u91 Z1376 91),Z5114,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 Z2274 112),Z6344,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3085,Z7197,Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4637 u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1614 32),(R Z5526 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2585,(R (R Z6546 u30 30) u104 104),Z2585,Z2585⟩,⟨(R u112 Z3304 112),(R Z7352 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4858 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5812,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z6761,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3538,Z7464,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7486,(R u1 Z12 1)⟩,⟨Z1103,(R Z4896 u78 78),Z1103,Z1103⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u117 Z2789 117),(R Z6796 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z225,Z3827,(R (R Z7722 u64 64) u104 104),Z225⟩,⟨Z1224,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1224,Z1224⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6246,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2941 121),(R Z6961 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7850 u64 64),(R Z515 u15 15)⟩,⟨(R u91 Z1422 91),Z5231,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6409 u30 30),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7249 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z911 u66 66),(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1736 u42 42),Z5661,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z6614,Z2671,Z2671⟩,⟨Z3376,Z7388,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,Z7639,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1124,(R (R Z4917 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1986,Z6018,Z1986,Z1986⟩,⟨(R u117 Z2843 117),Z6835,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z291,Z3866,(R Z7751 u30 30),Z291⟩,⟨(R u121 Z1271 121),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6280,Z2223,Z2223⟩,⟨(R u121 Z2979 121),Z7013,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4171,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1479,(R Z5289 u109 109),Z1479,Z1479⟩,⟨(R u112 Z2481 112),(R Z6470 u104 104),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3209,(R Z7289 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z966,(R (R Z4791 u78 78) u109 109),Z966,Z966⟩,⟨Z1803,Z5704,Z1803,Z1803⟩,⟨(R Z2713 u114 114),(R Z6664 u104 104),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3451,Z7430,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3730,Z7658,(R u4 Z153 4)⟩,⟨Z1161,(R (R Z4938 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z2028 u104 104),Z6074,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2896,Z6866,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3898 u15 15) u79 79),(R Z7793 u64 64),(R u4 Z345 4)⟩,⟨(R u74 Z1326 74),(R (R Z5055 u15 15) u79 79),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2250,Z6314,Z2250,Z2250⟩,⟨(R u121 Z3039 121),Z7173,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z654,Z4496,Z654,Z654⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6520,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3258,Z7332,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4844 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z5742 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z6706 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3501,(R Z7448 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3778,(R Z7687 u64 64),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u32 Z1184 32),(R (R Z4974 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2102 57),(R Z6194 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),Z6914,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4053 u15 15) u79 79),(R (R Z7822 u64 64) u104 104),(R u1 Z404 1)⟩,⟨(R u91 Z1385 91),Z5147,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6354,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3091,(R Z7201 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z840 65),(R Z4680 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5557,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2635,(R Z6554 u30 30),Z2635,Z2635⟩,⟨Z3319,(R Z7358 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4872 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R (R Z5827 u109 109) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,(R Z6769 u30 30),Z2753,Z2753⟩,⟨Z3563,(R Z7468 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7511 u64 64),(R u1 Z16 1)⟩,⟨Z1110,(R Z4901 u78 78),Z1110,Z1110⟩,⟨Z1970,Z5970,Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6814,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z250,Z3831,Z7727,Z250⟩,⟨(R Z1232 u96 96),(R (R Z5010 u15 15) u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,(R Z6253 u30 30),Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z6972 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4105 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1435,(R Z5252 u114 114),Z1435,Z1435⟩,⟨(R u106 Z2391 106),(R Z6426 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3179 u64 64),Z7262,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R (R (R Z4747 u15 15) u78 78) u79 79),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z5681 u109 109) u114 114),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2677,(R Z6628 u64 64),Z2677,Z2677⟩,⟨Z3384,Z7393,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R Z7643 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,(R (R Z4921 u15 15) u79 79),Z1128,Z1128⟩,⟨Z2001,Z6034,Z2001,Z2001⟩,⟨(R u117 Z2847 117),(R Z6841 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3875,(R (R Z7757 u30 30) u104 104),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z6290 u64 64),Z2230,Z2230⟩,⟨(R u57 Z3001 57),(R Z7021 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4188,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z5300 u114 114),Z1497,Z1497⟩,⟨(R u112 Z2487 112),Z6482,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3232 u64 64),Z7296,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4798 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,(R Z5719 u114 114),Z1814,Z1814⟩,⟨Z2717,Z6674,Z2717,Z2717⟩,⟨Z3470,(R Z7434 u30 30),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,Z7664,(R u4 Z157 4)⟩,⟨Z1167,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1167,Z1167⟩,⟨Z2036,Z6088,Z2036,Z2036⟩,⟨(R Z2906 u104 104),Z6874,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z352 4),Z3958,Z7801,(R u4 Z352 4)⟩,⟨(R u74 Z1334 74),(R Z5065 u109 109),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6328 u104 104),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3072,Z7183,Z3072,Z3072⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4520,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨Z1568,(R Z5394 u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3263,Z7340,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4848 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z5792 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z6720,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3517,(R (R Z7452 u30 30) u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3784,(R (R Z7696 u30 30) u64 64),(R u1 Z182 1)⟩,⟨(R u32 Z1191 32),(R (R Z4978 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6928,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4065 u15 15) u79 79),(R Z7832 u64 64),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u91 Z1389 91),(R Z5182 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2287 112),Z6370,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3097,Z7227,Z3097,Z3097⟩⟩,⟨⟨Z864,Z4696,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5575 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R Z6560 u30 30),Z2646,Z2646⟩,⟨Z3337,Z7366,Z3337,Z3337⟩⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),(R Z5836 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z6776,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3581,(R Z7473 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7568 u30 30),(R u65 Z28 65)⟩,⟨Z1116,(R (R Z4905 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1974 u104 104),(R Z5989 u30 30),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2819 53),(R Z6823 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z264,Z3837,(R Z7739 u30 30),Z264⟩,⟨(R u57 Z1242 57),(R (R Z5024 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨(R u57 Z2950 57),(R Z6991 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4112 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1459,Z5263,Z1459,Z1459⟩,⟨Z2415,(R Z6446 u64 64),Z2415,Z2415⟩,⟨(R Z3183 u30 30),Z7274,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4756 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1779,(R Z5693 u114 114),Z1779,Z1779⟩,⟨Z2681,Z6642,Z2681,Z2681⟩,⟨Z3422,(R Z7397 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R Z7647 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R (R Z4928 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2018,Z6044,Z2018,Z2018⟩,⟨Z2871,(R Z6845 u30 30),Z2871,Z2871⟩⟩,⟨⟨Z330,Z3879,(R (R Z7762 u30 30) u64 64),Z330⟩,⟨(R Z1310 u30 30),(R (R Z5047 u15 15) u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R (R Z7026 u64 64) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z609,Z4301,Z609,Z609⟩,⟨Z1533,Z5304,Z1533,Z1533⟩,⟨(R u112 Z2496 112),(R Z6493 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3237,Z7302,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4820 u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z5728 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z6686 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3488,Z7440,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3743,(R Z7675 u104 104),(R u68 Z162 68)⟩,⟨Z1176,(R (R Z4949 u15 15) u79 79),Z1176,Z1176⟩,⟨(R Z2052 u48 48),(R Z6100 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2911 u104 104),Z6879,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4008 u78 78),(R (R Z7807 u64 64) u104 104),(R u68 Z366 68)⟩,⟨(R u91 Z1372 91),Z5072,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6336,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3077 u64 64),Z7190,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z758,Z4608,Z758,Z758⟩,⟨(R u91 Z1597 91),(R Z5407 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R Z6538 u30 30),Z2581,Z2581⟩,⟨(R u112 Z3296 112),(R Z7347 u104 104),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u53 Z1030 53),(R Z4854 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),(R Z5805 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z6730 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3531,(R Z7460 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3799,Z7703,(R u65 Z206 65)⟩,⟨(R u32 Z1200 32),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6226,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2933 121),(R Z6936 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4077 u15 15) u79 79),(R Z7838 u104 104),(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),Z5189,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2319,Z6386,Z2319,Z2319⟩,⟨Z3101,(R Z7237 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z879,Z4727,Z879,Z879⟩,⟨(R u65 Z1692 65),Z5582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R (R Z6566 u30 30) u64 64),Z2658,Z2658⟩,⟨Z3352,(R Z7376 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1077,(R (R Z4881 u78 78) u109 109),Z1077,Z1077⟩,⟨Z1935,(R Z5855 u114 114),Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z6782,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3587,(R Z7477 u104 104),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7483,(R u1 Z7 1)⟩,⟨Z1099,(R (R Z4893 u78 78) u114 114),Z1099,Z1099⟩,⟨Z1945,Z5868,Z1945,Z1945⟩,⟨(R u117 Z2783 117),Z6790,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3809,Z7715,(R u65 Z214 65)⟩,⟨Z1215,(R (R Z5001 u15 15) u79 79),Z1215,Z1215⟩,⟨(R u106 Z2176 106),Z6238,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z6944,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R (R Z4091 u15 15) u79 79) u109 109),Z7843,(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u32 Z1412 32),Z5226,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2357,(R Z6398 u64 64),Z2357,Z2357⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7245,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z890,(R (R (R Z4737 u15 15) u78 78) u79 79),Z890,Z890⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨Z2666,Z6602,Z2666,Z2666⟩,⟨Z3372,(R Z7384 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3645,(R Z7629 u64 64),(R (R u65 Z34 65) u66 66)⟩,⟨Z1121,(R (R (R Z4913 u15 15) u79 79) u109 109),Z1121,Z1121⟩,⟨Z1981,Z6010,Z1981,Z1981⟩,⟨(R u117 Z2834 117),(R Z6829 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3861,(R Z7745 u30 30),(R (R Z279 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z5030 u15 15) u79 79) u109 109) u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7008 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4119 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5282,Z1474,Z1474⟩,⟨(R u112 Z2435 112),Z6458,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3205,Z7283,Z3205,Z3205⟩⟩,⟨⟨Z956,(R Z4785 u78 78),Z956,Z956⟩,⟨Z1790,Z5698,Z1790,Z1790⟩,⟨Z2699,(R Z6658 u104 104),Z2699,Z2699⟩,⟨Z3430,Z7423,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3726,(R Z7654 u104 104),(R u4 Z147 4)⟩,⟨Z1153,(R (R Z4934 u15 15) u79 79),Z1153,Z1153⟩,⟨(R Z2025 u104 104),(R Z6061 u30 30),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2885 u64 64),Z6860,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R (R Z7767 u30 30) u64 64),(R u4 Z339 4)⟩,⟨(R u74 Z1320 74),(R (R Z5052 u15 15) u79 79),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2240,(R Z6309 u30 30),Z2240,Z2240⟩,⟨(R u121 Z3036 121),(R Z7033 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4489 u114 114),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5311,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R Z2504 u104 104) 112),(R Z6510 u104 104),(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨Z3247,Z7316,Z3247,Z3247⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4840 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z5739 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z6698 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3496,(R Z7445 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,Z7683,(R u68 Z171 68)⟩,⟨Z1181,(R (R Z4970 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z6178,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2919 57),(R Z6907 u30 30),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z387,(R Z4039 u78 78),(R Z7819 u104 104),Z387⟩,⟨(R u91 Z1377 91),Z5134,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2276,(R Z6346 u64 64),Z2276,Z2276⟩,⟨Z3087,Z7198,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z814 1),(R Z4676 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),Z5529,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,(R Z6549 u30 30),Z2613,Z2613⟩,⟨(R u112 Z3307 112),(R Z7354 u30 30),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z1044,(R (R Z4868 u78 78) u109 109),Z1044,Z1044⟩,⟨(R u53 Z1885 53),Z5815,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),(R Z6763 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3540,Z7465,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R Z7488 u64 64),(R u1 Z13 1)⟩,⟨Z1104,(R Z4897 u78 78),Z1104,Z1104⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨Z2806,Z6798,Z2806,Z2806⟩⟩,⟨⟨Z228,Z3828,Z7723,Z228⟩,⟨(R Z1229 u96 96),(R (R Z5007 u15 15) u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6248,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u121 Z2942 121),Z6966,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4101 u15 15) u79 79),(R Z7851 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1424 91),Z5232,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6410 u30 30),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7253 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R Z1738 u42 42),(R Z5672 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2672,Z6618,Z2672,Z2672⟩,⟨Z3378,Z7389,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7640,Z88⟩,⟨Z1125,(R (R Z4918 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1992,Z6022,Z1992,Z1992⟩,⟨(R u117 Z2844 117),Z6836,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3868,(R (R Z7753 u30 30) u64 64),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z6282,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7015 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z4175,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1481,(R Z5291 u109 109),Z1481,Z1481⟩,⟨(R u112 Z2483 112),Z6474,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩,⟨⟨Z970,(R (R Z4793 u78 78) u114 114),Z970,Z970⟩,⟨Z1805,Z5705,Z1805,Z1805⟩,⟨(R Z2714 u114 114),(R Z6666 u104 104),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3456,Z7431,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,(R Z7659 u64 64),(R u4 Z154 4)⟩,⟨Z1162,(R (R Z4940 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2029,(R Z6078 u104 104),Z2029,Z2029⟩,⟨Z2898,(R Z6870 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z346 4),Z3930,(R Z7797 u104 104),(R u4 Z346 4)⟩,⟨(R u74 Z1328 74),(R (R Z5056 u15 15) u79 79),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2252,Z6318,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7176,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z656,Z4497,Z656,Z656⟩,⟨(R u32 Z1555 32),Z5369,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6522,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3259,(R Z7333 u30 30),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4845 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5746,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z6708 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3503,(R Z7449 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z175,Z3780,(R Z7688 u30 30),Z175⟩,⟨Z1186,(R (R Z4975 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6202,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),(R Z6916 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4055 u15 15) u79 79),Z7823,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u91 Z1386 91),(R Z5168 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6358,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3093,Z7211,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z843 65),(R Z4681 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5560 u109 109) u114 114),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2636,(R Z6556 u30 30),Z2636,Z2636⟩,⟨Z3321,(R Z7359 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u117 Z1059 117),(R Z4873 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R Z5830 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),(R Z6773 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3564,Z7469,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z7530 u30 30) u64 64),(R u1 Z18 1)⟩,⟨Z1113,(R Z4902 u78 78),Z1113,Z1113⟩,⟨(R Z1971 u104 104),Z5974,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2810 53),Z6818,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z251,Z3832,Z7728,Z251⟩,⟨(R Z1233 u96 96),(R (R Z5011 u15 15) u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2191,(R Z6254 u30 30),Z2191,Z2191⟩,⟨Z2946,(R Z6976 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z546,(R (R Z4107 u15 15) u79 79),Z546,Z546⟩,⟨Z1436,Z5254,Z1436,Z1436⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,⟨(R (R Z3180 u30 30) u64 64),Z7269,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z917,(R (R (R Z4748 u15 15) u78 78) u79 79),Z917,Z917⟩,⟨Z1765,(R Z5683 u109 109),Z1765,Z1765⟩,⟨Z2678,(R Z6630 u104 104),Z2678,Z2678⟩,⟨Z3385,(R Z7394 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R Z7644 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z4923 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2003,Z6038,Z2003,Z2003⟩,⟨(R u117 Z2848 117),(R (R Z6842 u30 30) u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z323,Z3876,(R (R (R Z7758 u30 30) u64 64) u104 104),Z323⟩,⟨(R u121 Z1280 121),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R Z6292 u64 64),Z2232,Z2232⟩,⟨(R u57 Z3002 57),(R Z7023 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4243,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z5301 u114 114),Z1498,Z1498⟩,⟨(R u112 Z2490 112),Z6486,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R Z3233 u64 64),(R Z7297 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4814 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5721,Z1815,Z1815⟩,⟨(R Z2718 u114 114),Z6678,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3471,Z7437,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R Z7666 u64 64),(R u4 Z158 4)⟩,⟨Z1169,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1169,Z1169⟩,⟨Z2040,Z6090,Z2040,Z2040⟩,⟨(R Z2908 u104 104),Z6875,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z7804 u104 104),(R u4 Z353 4)⟩,⟨Z1336,Z5069,Z1336,Z1336⟩,⟨(R Z2266 u42 42),Z6330,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3073 u64 64),Z7184,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4599 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1590 91),(R Z5396 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6533 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3291,Z7341,Z3291,Z3291⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z5793 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z6721 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3527,(R Z7455 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3786,(R Z7699 u104 104),(R u1 Z186 1)⟩,⟨(R u32 Z1193 32),(R (R Z4991 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2125 121),Z6218,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6929,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4067 u15 15) u79 79),(R Z7833 u104 104),(R u65 Z424 65)⟩,⟨(R u91 Z1390 91),Z5183,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2299,Z6374,Z2299,Z2299⟩,⟨Z3098,(R Z7228 u30 30),Z3098,Z3098⟩⟩,⟨⟨Z871,Z4703,Z871,Z871⟩,⟨(R u1 Z1672 1),(R Z5576 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,(R Z6561 u30 30),Z2647,Z2647⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u109 109),(R Z5837 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),Z6777,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3582,(R Z7474 u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨Z1117,(R (R Z4907 u15 15) u79 79),Z1117,Z1117⟩,⟨(R Z1976 u104 104),(R Z5990 u30 30),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2820 53),Z6825,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z270,Z3854,(R (R Z7740 u30 30) u64 64),Z270⟩,⟨(R u57 Z1244 57),(R (R Z5025 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2199,Z6266,Z2199,Z2199⟩,⟨(R u57 Z2951 57),(R Z6992 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4113 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u30 30),(R Z5277 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z6450,Z2418,Z2418⟩,⟨Z3197,Z7275,Z3197,Z3197⟩⟩,⟨⟨(R Z943 u27 27),(R Z4763 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1782,(R Z5694 u114 114),Z1782,Z1782⟩,⟨Z2683,Z6646,Z2683,Z2683⟩,⟨Z3424,(R Z7401 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R Z7648 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1135,Z1135⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨Z2878,(R Z6846 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z332 u79 79),Z3880,(R Z7763 u30 30),(R Z332 u79 79)⟩,⟨(R (R Z1311 u10 10) u30 30),(R (R Z5048 u15 15) u79 79),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2236,Z6302,Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z7027,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z619,Z4312,Z619,Z619⟩,⟨Z1535,Z5306,Z1535,Z1535⟩,⟨(R u112 Z2499 112),(R Z6494 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3243,Z7303,Z3243,Z3243⟩⟩,⟨⟨(R u4 Z987 4),(R Z4823 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R Z5729 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z6688 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3489,Z7441,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3745,(R (R Z7677 u64 64) u104 104),(R u68 Z163 68)⟩,⟨Z1177,(R (R Z4950 u15 15) u79 79),Z1177,Z1177⟩,⟨(R Z2054 u48 48),Z6170,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2914 57),(R Z6880 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4016 u78 78),Z7808,(R u68 Z371 68)⟩,⟨(R u91 Z1373 91),Z5083,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2270 106),Z6338,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3078 u64 64),Z7191,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4612,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5411,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2582,(R Z6541 u30 30),Z2582,Z2582⟩,⟨(R u112 Z3298 112),Z7348,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4855 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1865 u104 104),(R Z5806 u114 114),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2745 117),Z6748,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3533,Z7461,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3800,(R Z7704 u64 64),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R (R Z4997 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6230 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u121 Z2934 121),Z6939,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4079 u15 15) u79 79),(R (R Z7839 u64 64) u104 104),(R u65 Z431 65)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨Z2320,Z6388,Z2320,Z2320⟩,⟨Z3102,Z7241,Z3102,Z3102⟩⟩,⟨⟨Z882,Z4728,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5583,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R (R Z6568 u30 30) u64 64),Z2659,Z2659⟩,⟨Z3353,Z7379,Z3353,Z3353⟩⟩,⟨⟨Z1082,(R (R Z4882 u78 78) u109 109),Z1082,Z1082⟩,⟨Z1937,(R Z5856 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z6783 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3589,(R (R Z7478 u64 64) u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7484,(R u1 Z8 1)⟩,⟨(R Z1100 u30 30),(R Z4894 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1948,Z5872,Z1948,Z1948⟩,⟨(R u117 Z2787 117),Z6791,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R Z7718 u104 104),(R u65 Z218 65)⟩,⟨Z1218,(R (R Z5003 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6240,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2939 121),(R Z6945 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R (R (R Z4092 u15 15) u79 79) u109 109),(R Z7845 u64 64),Z493⟩,⟨(R u32 Z1413 32),(R Z5227 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2358,Z6402,Z2358,Z2358⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7246,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z895,(R (R (R Z4739 u15 15) u78 78) u79 79),Z895,Z895⟩,⟨(R Z1734 u42 42),Z5659,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,(R Z6606 u104 104),Z2667,Z2667⟩,⟨Z3373,(R Z7385 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R Z7633 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1122,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1122,Z1122⟩,⟨Z1982,Z6014,Z1982,Z1982⟩,⟨(R u117 Z2835 117),Z6830,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3862,(R (R Z7747 u30 30) u64 64),(R (R Z280 u66 66) u78 78)⟩,⟨(R u121 Z1268 121),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6276,Z2220,Z2220⟩,⟨(R u121 Z2976 121),Z7009,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4120 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,(R (R Z5286 u109 109) u114 114),Z1475,Z1475⟩,⟨Z2444,Z6462,Z2444,Z2444⟩,⟨Z3206,(R Z7286 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z958 91),(R Z4787 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1796,Z5699,Z1796,Z1796⟩,⟨Z2709,(R Z6660 u104 104),Z2709,Z2709⟩,⟨Z3441,(R Z7424 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3727,Z7656,(R u4 Z149 4)⟩,⟨Z1158,(R (R Z4935 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z2026 u104 104),(R Z6062 u30 30),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2890,(R Z6862 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R (R Z7768 u30 30) u64 64),(R u4 Z340 4)⟩,⟨(R u74 Z1322 74),(R (R Z5053 u15 15) u79 79),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2241,(R Z6310 u30 30),Z2241,Z2241⟩,⟨(R u121 Z3037 121),(R Z7035 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4491 u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5312,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2505 u104 104) 112),Z6514,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3256,Z7328,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z5740 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z6700 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3498,(R Z7446 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3775,(R Z7684 u64 64),(R u68 Z172 68)⟩,⟨Z1182,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6190,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2920 57),Z6910,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4049 u15 15) u79 79),(R Z7820 u104 104),(R u1 Z398 1)⟩,⟨(R u91 Z1381 91),Z5135,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2278,(R Z6348 u64 64),Z2278,Z2278⟩,⟨Z3089,Z7199,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z823 1),(R Z4677 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5539,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2623,(R Z6550 u30 30),Z2623,Z2623⟩,⟨(R Z3312 u96 96),(R (R Z7356 u30 30) u104 104),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z4870 u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z5816,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),Z6767,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3546,Z7466,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7500 u64 64),(R u1 Z14 1)⟩,⟨Z1105,(R Z4898 u78 78),Z1105,Z1105⟩,⟨Z1968,Z5966,Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6802,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z248,Z3829,Z7724,Z248⟩,⟨(R Z1230 u96 96),(R (R Z5008 u15 15) u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6250,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2943 121),(R Z6970 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4103 u15 15) u79 79),(R Z7852 u64 64),(R u91 Z529 91)⟩,⟨(R u91 Z1429 91),Z5233,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6418,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7254 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R u106 Z1743 106),Z5676,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2673,Z6622,Z2673,Z2673⟩,⟨Z3380,(R Z7391 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,Z7641,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R (R Z4919 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1995,(R Z6026 u64 64),Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z6838 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3873,(R (R Z7755 u30 30) u104 104),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2226,Z6284,Z2226,Z2226⟩,⟨Z2999,Z7017,Z2999,Z2999⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4177,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1495,(R Z5298 u114 114),Z1495,Z1495⟩,⟨(R u112 Z2484 112),Z6478,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3228,(R Z7291 u64 64),Z3228,Z3228⟩⟩,⟨⟨(R u4 Z973 4),(R Z4794 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨(R Z2715 u114 114),(R (R Z6670 u64 64) u104 104),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3458,Z7432,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R Z7661 u104 104),(R u4 Z155 4)⟩,⟨Z1163,(R (R Z4941 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2031,Z6082,Z2031,Z2031⟩,⟨Z2900,(R Z6871 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z347 4),(R Z3950 u114 114),Z7799,(R u4 Z347 4)⟩,⟨(R u74 Z1330 74),Z5057,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6322,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7178 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z661,Z4499,Z661,Z661⟩,⟨(R u32 Z1557 32),Z5371,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6524,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3260,Z7334,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4846 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5751,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z6710 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3505,(R Z7450 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3782,(R Z7693 u30 30),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),(R (R Z4976 u15 15) u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6206,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z6921,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4056 u15 15) u79 79),Z7827,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u91 Z1387 91),(R Z5171 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2282 106),(R Z6361 u30 30),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3095,Z7212,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z849 65),(R Z4683 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5565 u109 109),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2639,(R Z6557 u30 30),Z2639,Z2639⟩,⟨Z3325,(R Z7360 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4874 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z5833 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6774,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3566,Z7470,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7563 u64 64),(R u65 Z24 65)⟩,⟨Z1114,(R Z4903 u78 78),Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z5982,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2817 53),(R Z6819 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z254,Z3833,(R Z7729 u64 64),Z254⟩,⟨(R Z1234 u96 96),(R (R (R Z5021 u15 15) u79 79) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,(R Z6256 u30 30),Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z6981 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4108 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1446 u96 96),Z5259,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2412,Z6436,Z2412,Z2412⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7271 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4749 u15 15) u78 78) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1771,(R Z5684 u109 109),Z1771,Z1771⟩,⟨Z2679,Z6634,Z2679,Z2679⟩,⟨Z3386,Z7395,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R Z7645 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1131,(R (R Z4925 u15 15) u79 79),Z1131,Z1131⟩,⟨Z2014,Z6040,Z2014,Z2014⟩,⟨Z2859,(R Z6843 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z328 u79 79),Z3877,(R Z7759 u30 30),(R Z328 u79 79)⟩,⟨Z1288,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1288,Z1288⟩,⟨Z2233,Z6294,Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R Z7024 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1499,(R Z5302 u114 114),Z1499,Z1499⟩,⟨(R u112 Z2492 112),(R Z6490 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R Z3234 u64 64),Z7299,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4817 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5722,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z6680,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3472,(R Z7438 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R Z7672 u64 64),(R u68 Z160 68)⟩,⟨Z1172,(R (R Z4947 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2046,Z6094,Z2046,Z2046⟩,⟨(R Z2909 u104 104),(R Z6877 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3975 u15 15) u78 78) u79 79),(R Z7805 u104 104),(R u68 Z361 68)⟩,⟨(R u91 Z1368 91),Z5070,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2267 u48 48),Z6332,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3074 u64 64),Z7185,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z677 u10 10) u30 30),(R Z4600 u114 114),(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨(R u91 Z1592 91),(R Z5404 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6534 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u112 Z3293 112),(R Z7342 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z1023,(R (R Z4851 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R Z5794 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z6725 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3528,Z7457,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3787,Z7701,(R u1 Z188 1)⟩,⟨Z1195,(R (R Z4993 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u106 Z2163 106),Z6222,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2931 121),(R Z6931 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4068 u15 15) u79 79),(R (R Z7836 u64 64) u104 104),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),Z5184,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2316,(R Z6378 u104 104),Z2316,Z2316⟩,⟨Z3099,Z7234,Z3099,Z3099⟩⟩,⟨⟨Z873,Z4708,Z873,Z873⟩,⟨(R u1 Z1674 1),Z5578,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2648,(R Z6562 u30 30),Z2648,Z2648⟩,⟨Z3341,Z7368,Z3341,Z3341⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z4879 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R Z5853 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z6778 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3585,(R Z7475 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7588 u30 30),(R u65 Z30 65)⟩,⟨Z1118,(R (R Z4909 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u53 Z2821 53),Z6826,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3858,(R (R Z7742 u30 30) u104 104),(R (R Z275 u66 66) u78 78)⟩,⟨(R u57 Z1245 57),(R (R Z5026 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6268,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z6997 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4115 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u30 30),(R Z5279 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6453 u30 30),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3199,(R Z7279 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z948 91),(R Z4767 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1787,(R Z5695 u114 114),Z1787,Z1787⟩,⟨Z2690,(R Z6650 u64 64),Z2690,Z2690⟩,⟨Z3425,Z7403,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R Z7649 u30 30),(R u4 Z144 4)⟩,⟨Z1137,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1137,Z1137⟩,⟨Z2022,Z6050,Z2022,Z2022⟩,⟨(R Z2880 u64 64),(R (R Z6847 u30 30) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),Z3881,(R Z7764 u30 30),(R Z333 u79 79)⟩,⟨(R (R Z1314 u10 10) u30 30),(R (R Z5049 u15 15) u79 79),(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨Z2237,Z6304,Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z7028,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4409,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1544,Z5308,Z1544,Z1544⟩,⟨(R u112 (R Z2501 u104 104) 112),Z6498,(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨Z3244,Z7304,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z989 4),(R Z4824 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),(R Z5730 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6690,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3746,Z7678,(R u68 Z168 68)⟩,⟨Z1178,(R (R Z4951 u15 15) u79 79),Z1178,Z1178⟩,⟨(R Z2055 u48 48),Z6172,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2916 57),(R Z6882 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4025 u78 78) u114 114),Z7812,(R u68 Z372 68)⟩,⟨(R u91 Z1374 91),Z5084,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2271 106),Z6340,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3083,(R Z7192 u30 30),Z3083,Z3083⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4625 u109 109) u114 114),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1611 32),Z5416,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2583,(R Z6542 u30 30),Z2583,Z2583⟩,⟨Z3301,Z7349,Z3301,Z3301⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4856 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R Z6754 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3534,(R Z7462 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3801,Z7708,(R u65 Z208 65)⟩,⟨Z1205,(R (R Z4998 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6232 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2935 121),(R Z6940 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4080 u15 15) u79 79),(R Z7840 u104 104),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u32 Z1406 32),Z5192,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨Z3103,(R Z7242 u104 104),Z3103,Z3103⟩⟩,⟨⟨Z885,(R (R (R Z4733 u15 15) u78 78) u79 79),Z885,Z885⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6588,Z2660,Z2660⟩,⟨Z3355,Z7380,Z3355,Z3355⟩⟩,⟨⟨Z1088,(R (R Z4889 u78 78) u114 114),Z1088,Z1088⟩,⟨Z1938,(R Z5861 u114 114),Z1938,Z1938⟩,⟨(R u53 Z2763 53),(R Z6787 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3591,Z7479,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7485 u64 64),(R u1 Z11 1)⟩,⟨(R Z1102 u30 30),(R Z4895 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,(R Z5914 u30 30),Z1949,Z1949⟩,⟨(R u117 Z2788 117),(R Z6792 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R Z7719 u104 104),(R u65 Z219 65)⟩,⟨Z1221,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1221,Z1221⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6244,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2940 121),(R Z6958 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4097 u15 15) u79 79) u114 114),(R Z7847 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1418 u27 27),(R Z5229 u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2368,Z6406,Z2368,Z2368⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z901,(R (R (R Z4740 u15 15) u78 78) u79 79),Z901,Z901⟩,⟨Z1735,Z5660,Z1735,Z1735⟩,⟨Z2668,Z6610,Z2668,Z2668⟩,⟨Z3375,(R (R Z7387 u64 64) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R Z7637 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1123,(R (R Z4916 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1984,Z6016,Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R Z6833 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z281,Z3864,(R Z7750 u30 30),Z281⟩,⟨(R u121 Z1270 121),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6278,Z2221,Z2221⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7010 u104 104),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4143,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R Z5288 u109 109),Z1476,Z1476⟩,⟨(R (R Z2453 u79 79) u109 109),Z6466,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3207,Z7287,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z961 91),(R Z4790 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1797,Z5700,Z1797,Z1797⟩,⟨Z2710,(R Z6662 u104 104),Z2710,Z2710⟩,⟨Z3445,(R Z7428 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,Z7657,(R u4 Z152 4)⟩,⟨Z1160,(R (R Z4936 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z2027 u104 104),Z6070,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2894,Z6865,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z341 4),Z3886,Z7787,(R u4 Z341 4)⟩,⟨Z1325,(R (R Z5054 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2242,(R Z6312 u30 30),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7036 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4492 u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5357 u114 114),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R Z2506 u104 104) 112),Z6518,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3257,(R Z7331 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4843 u78 78) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R Z5741 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z6702,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3500,(R (R Z7447 u30 30) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3776,(R Z7686 u64 64),(R u68 Z173 68)⟩,⟨Z1183,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1183,Z1183⟩,⟨(R u57 Z2100 57),(R Z6193 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z6913,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4052 u15 15) u79 79),(R Z7821 u104 104),(R u1 Z402 1)⟩,⟨(R u91 Z1384 91),Z5137,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6350,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3090,Z7200,Z3090,Z3090⟩⟩,⟨⟨(R u1 Z825 1),(R Z4679 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5540,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2634,(R Z6553 u30 30),Z2634,Z2634⟩,⟨Z3317,(R Z7357 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4871 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),(R (R Z5826 u109 109) u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),Z6768,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3550,(R Z7467 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z7502 u30 30),(R u1 Z15 1)⟩,⟨Z1107,(R Z4900 u78 78),Z1107,Z1107⟩,⟨Z1969,Z5968,Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z6803,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z249,Z3830,(R Z7726 u64 64),Z249⟩,⟨Z1231,(R (R Z5009 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u106 Z2183 106),Z6252,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2944 121),Z6971,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4104 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1430 91),Z5234,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2388 112),Z6422,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3158,(R (R Z7256 u30 30) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R (R Z4746 u15 15) u78 78) u79 79),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u106 Z1749 106),Z5678,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,(R Z6626 u64 64),Z2675,Z2675⟩,⟨Z3382,Z7392,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,(R Z7642 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,(R (R Z4920 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1998,(R Z6028 u64 64),Z1998,Z1998⟩,⟨(R u117 Z2846 117),(R Z6840 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z304,Z3874,(R (R Z7756 u30 30) u104 104),Z304⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2228,Z6286,Z2228,Z2228⟩,⟨(R u57 Z3000 57),Z7018,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4187,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z5299 u114 114),Z1496,Z1496⟩,⟨(R u112 Z2486 112),Z6480,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3230,Z7295,Z3230,Z3230⟩⟩,⟨⟨(R u4 Z976 4),(R Z4795 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,(R Z5717 u109 109),Z1813,Z1813⟩,⟨(R Z2716 u114 114),(R (R Z6672 u64 64) u104 104),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3469,(R Z7433 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,Z7663,(R u4 Z156 4)⟩,⟨Z1165,(R (R Z4943 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2033,Z6086,Z2033,Z2033⟩,⟨Z2903,(R (R Z6873 u64 64) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z351 4),Z3954,Z7800,(R u4 Z351 4)⟩,⟨(R u74 Z1331 74),Z5064,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6326 u104 104),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3052,(R Z7182 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z667,Z4504,Z667,Z667⟩,⟨(R u32 Z1562 32),Z5387,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6526,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3261,Z7339,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4847 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5752,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z6716,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3506,(R Z7451 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3783,(R Z7695 u30 30),(R u1 Z180 1)⟩,⟨(R u32 Z1190 32),(R (R Z4977 u15 15) u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6210 u104 104),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),(R Z6922 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4057 u15 15) u79 79),(R Z7831 u64 64),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u91 Z1388 91),(R Z5179 u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2284 106),(R Z6362 u30 30),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3096,Z7224,Z3096,Z3096⟩⟩,⟨⟨Z859,(R Z4692 u114 114),Z859,Z859⟩,⟨Z1659,(R Z5574 u114 114),Z1659,Z1659⟩,⟨Z2645,(R Z6558 u30 30),Z2645,Z2645⟩,⟨Z3331,(R (R Z7361 u30 30) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4875 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R Z5835 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z6775,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3568,Z7471,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7565 u64 64),(R u65 Z25 65)⟩,⟨Z1115,(R (R Z4904 u15 15) u79 79),Z1115,Z1115⟩,⟨(R Z1973 u104 104),Z5986,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2818 53),Z6821,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z258,Z3835,(R Z7731 u64 64),Z258⟩,⟨Z1235,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1235,Z1235⟩,⟨Z2196,Z6262,Z2196,Z2196⟩,⟨(R u57 Z2948 57),Z6988,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4109 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z5260 u109 109),Z1447,Z1447⟩,⟨Z2413,Z6442,Z2413,Z2413⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7272 u104 104),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z940,(R (R (R Z4750 u15 15) u78 78) u79 79),Z940,Z940⟩,⟨Z1776,(R Z5686 u109 109),Z1776,Z1776⟩,⟨Z2680,Z6638,Z2680,Z2680⟩,⟨Z3390,(R Z7396 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R (R Z7646 u30 30) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,(R (R Z4926 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2016,Z6042,Z2016,Z2016⟩,⟨Z2869,(R Z6844 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R Z329 u79 79),Z3878,(R Z7760 u30 30),(R Z329 u79 79)⟩,⟨Z1290,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1290,Z1290⟩,⟨Z2234,Z6296,Z2234,Z2234⟩,⟨(R u57 Z3011 57),(R Z7025 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z608,Z4297,Z608,Z608⟩,⟨Z1531,Z5303,Z1531,Z1531⟩,⟨(R u112 Z2493 112),(R Z6492 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R Z3235 u64 64),(R Z7301 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4818 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z5723,Z1817,Z1817⟩,⟨(R u53 Z2722 53),Z6682,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3475,Z7439,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,(R Z7674 u104 104),(R u68 Z161 68)⟩,⟨Z1174,(R (R Z4948 u15 15) u79 79),Z1174,Z1174⟩,⟨(R Z2051 u48 48),(R Z6098 u64 64),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2910 u104 104),Z6878,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7806 u104 104),(R u68 Z365 68)⟩,⟨(R u91 Z1370 91),Z5071,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6334,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3075 u64 64),(R Z7187 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4604,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨Z1594,(R Z5405 u114 114),Z1594,Z1594⟩,⟨Z2576,(R Z6537 u30 30),Z2576,Z2576⟩,⟨Z3295,Z7344,Z3295,Z3295⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4853 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R Z5802 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z6728,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3530,Z7458,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3789,Z7702,(R u65 Z202 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2164 106),Z6224,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),Z6934,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4076 u15 15) u79 79),(R Z7837 u104 104),(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),Z5186,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2318,Z6382,Z2318,Z2318⟩,⟨Z3100,Z7235,Z3100,Z3100⟩⟩,⟨⟨Z877,Z4725,Z877,Z877⟩,⟨(R u65 Z1689 65),Z5581,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z6565 u30 30) u64 64),Z2649,Z2649⟩,⟨Z3351,Z7373,Z3351,Z3351⟩⟩,⟨⟨Z1076,(R (R Z4880 u78 78) u109 109),Z1076,Z1076⟩,⟨Z1928,(R Z5854 u114 114),Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6781,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3586,(R Z7476 u104 104),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7596 u30 30) u64 64),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z4910 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1978,Z6002,Z1978,Z1978⟩,⟨(R u53 Z2822 53),Z6827,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3859,(R Z7743 u30 30),(R (R Z276 u66 66) u78 78)⟩,⟨(R u57 Z1253 57),(R (R Z5027 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,(R Z6270 u104 104),Z2210,Z2210⟩,⟨(R u57 Z2955 57),(R Z6999 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4116 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u30 30),Z5280,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2432 112),(R Z6454 u30 30),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3200,(R Z7280 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z952 91),(R Z4773 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1788,(R Z5696 u114 114),Z1788,Z1788⟩,⟨Z2697,(R Z6652 u64 64),Z2697,Z2697⟩,⟨Z3427,Z7407,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R Z7650 u30 30),(R u4 Z145 4)⟩,⟨Z1146,(R (R Z4932 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2023,Z6054,Z2023,Z2023⟩,⟨(R Z2881 u64 64),Z6852,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,Z3882,(R (R Z7765 u30 30) u64 64),Z334⟩,⟨Z1315,(R (R Z5050 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2238,Z6306,Z2238,Z2238⟩,⟨(R u121 Z3028 121),(R Z7030 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4411,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5309,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u104 104) 112),Z6502,(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨Z3245,Z7305,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z990 4),(R Z4825 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R Z5731 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z6692,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3493,(R Z7443 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3754,(R Z7681 u64 64),(R u68 Z169 68)⟩,⟨Z1179,(R (R Z4967 u15 15) u79 79),Z1179,Z1179⟩,⟨(R Z2056 u48 48),Z6174,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2917 57),(R Z6883 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4033 u78 78),(R Z7814 u64 64),(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),Z5087,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2272 106),Z6342,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3084,(R Z7196 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4633 u109 109),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u32 Z1612 32),Z5417,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2584,(R (R Z6545 u30 30) u104 104),Z2584,Z2584⟩,⟨(R u112 Z3302 112),Z7350,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4857 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5808,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),Z6760,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3536,Z7463,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3803,Z7713,(R u65 Z212 65)⟩,⟨Z1209,(R (R Z4999 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u106 Z2173 106),Z6234,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),Z6942,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4088 u15 15) u79 79),(R (R Z7841 u64 64) u104 104),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u32 Z1407 32),(R Z5200 u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2348,Z6392,Z2348,Z2348⟩,⟨Z3104,Z7243,Z3104,Z3104⟩⟩,⟨⟨Z887,(R (R (R Z4734 u15 15) u78 78) u79 79),Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5655 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6594,Z2661,Z2661⟩,⟨Z3357,Z7381,Z3357,Z3357⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z4890 u78 78) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1939,(R Z5862 u114 114),Z1939,Z1939⟩,⟨(R u117 Z2781 117),Z6788,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3593,Z7481,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35796 ok35796)
