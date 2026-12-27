import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s17107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600833269868454576168) (lf 57349) (lf 57349)) (node (lf 12215279778) (lf 15838576700) (lf 12215279778) (lf 12215279778)) (lf 7315693637) (lf 1008895936929988632)) (node (node (lf 9887797121270329483274) (lf 1008911876090232878) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638307647519) (lf 7010555475006696325162) (lf 34638307647519) (lf 34638307647519)) (lf 62129856946281) (lf 7084234350616960499728)) (node (node (lf 352291) (lf 78074452492296) (lf 352291) (lf 352291)) (node (lf 5167996939) (lf 127555697705020) (lf 5167996939) (lf 5167996939)) (lf 3187075) (lf 819738698689265688)) (node (node (lf 59926403964941) (lf 17180360716) (lf 59926403964941) (lf 59926403964941)) (lf 974937) (lf 3408207) (lf 1008889887468552216))) (node (node (node (lf 13221568645) (lf 8855301938875533361192) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 130857722298476) (lf 105015777091751) (lf 105015777091751)) (lf 16577798375) (lf 116561319460894)) (node (node (lf 44531361898509) (lf 954863182198439990) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115691389105) (lf 9002866885365735079978) (lf 106115691389105) (lf 106115691389105)) (lf 141303419363537) (lf 1008885487810887696)) (node (node (lf 88859811120682653817520134) (lf 792708305234821128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 140753864425588) (lf 131405666967695) (lf 131405666967695)) (lf 3293455) (lf 756688308335345688)) (node (node (lf 96768634470564) (lf 1044913185855340558) (lf 96768634470564) (lf 96768634470564)) (lf 5973385241) (lf 3473761) (lf 94563100622878))) (node (node (node (lf 13356032135) (lf 94563100639276) (lf 13356032135) (lf 13356032135)) (node (lf 101717107875993) (lf 801730897652367396) (lf 101717107875993) (lf 101717107875993)) (lf 1080992019110461640) (lf 13087211566)) (node (node (lf 114361021636744) (lf 105561169952832) (lf 114361021636744) (lf 114361021636744)) (node (lf 954873085387358340) (lf 882802288551755824) (lf 954873085387358340) (lf 954873085387358340)) (lf 8121131109) (lf 774698308798349328)) (node (node (lf 97318121824421) (lf 9529573388) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843418185) (lf 140753863868476) (lf 62127843418185) (lf 62127843418185)) (lf 3309861) (lf 1008889885857529880)) (node (node (lf 61026049810447) (lf 12349423658) (lf 61026049810447) (lf 61026049810447)) (lf 6241820749) (lf 3252619) (lf 900819985864507422))) (node (node (node (lf 110510650499205) (lf 1008900880974053420) (lf 110510650499205) (lf 110510650499205)) (node (lf 499757) (lf 1153025969217847332) (lf 499757) (lf 499757)) (lf 15906726061) (lf 123158389325900)) (node (node (lf 153937533673494) (lf 1008922871206674508) (lf 153937533673494) (lf 153937533673494)) (node (lf 99135754527527676485877768) (lf 855785096216035378) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1693419988130267224) (lf 8265042144118633463824)) (node (node (lf 8560118009301034107016) (lf 140748494503948) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 123709085524113) (lf 3375425) (lf 7600959361861928157208)) (node (node (lf 91882494582086001678942224) (lf 12349489202) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1990885) (lf 3506559) (lf 116553870311454)))) (node (node (node (node (lf 1106053) (lf 774711502937882664) (lf 1106053) (lf 1106053)) (node (lf 7852236851) (lf 130854635290686) (lf 7852236851) (lf 7852236851)) (lf 15638241477) (lf 107212585238552)) (node (node (lf 43432789811215) (lf 109959216431150) (lf 43432789811215) (lf 43432789811215)) (node (lf 12886466742) (lf 8707664936990316838954) (lf 12886466742) (lf 12886466742)) (lf 62129856716849) (lf 7822104113566684741648)) (node (node (lf 1466531) (lf 9127297032) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 17181376572) (lf 59928551661581) (lf 59928551661581)) (lf 3482023) (lf 927825091356770328)) (node (node (lf 33538393350157) (lf 12349194254) (lf 33538393350157) (lf 33538393350157)) (lf 974871) (lf 3539279) (lf 819747494782369822))) (node (node (node (lf 1105927) (lf 8265042157312772997160) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 828753601907441700) (lf 135802102669479) (lf 135802102669479)) (lf 16577781927) (lf 10939727902)) (node (node (lf 44531361882121) (lf 8265096208204882935862) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115624272048) (lf 9003083058147849257002) (lf 106115624272048) (lf 106115624272048)) (lf 141303419347153) (lf 6715371526736136437776)) (node (node (lf 1035927981128999074) (lf 882780298319200264) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130855776862350) (lf 1071961172301299772) (lf 130855776862350) (lf 130855776862350)) (lf 3408153) (lf 7379472332187444281368)) (node (node (lf 129754184655012) (lf 97867541135396) (lf 129754184655012) (lf 129754184655012)) (lf 8120901705) (lf 3342691) (lf 1080958476085461022))) (node (node (node (lf 22541666230281) (lf 1080958476085477420) (lf 22541666230281) (lf 22541666230281)) (node (lf 105565532897432) (lf 855785095276511268) (lf 105565532897432) (lf 105565532897432)) (lf 1080992019110232232) (lf 105564055633984)) (node (node (lf 14228324484) (lf 8855392024062220468288) (lf 14228324484) (lf 14228324484)) (node (lf 13893181639) (lf 140749300006960) (lf 13893181639) (lf 13893181639)) (lf 134706416615636) (lf 954842291477266448)) (node (node (lf 101716705222821) (lf 11811553292) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843418129) (lf 9003074061943710777406) (lf 62127843418129) (lf 62127843418129)) (lf 3162411) (lf 7600878297068635340824)) (node (node (lf 62125695688749) (lf 127554758180906) (lf 62125695688749) (lf 62125695688749)) (lf 193520556802136) (lf 3449251) (lf 1080963973643681822))) (node (node (node (lf 110512261243017) (lf 927836089292013612) (lf 110512261243017) (lf 110512261243017)) (node (lf 532543) (lf 1153055656032239652) (lf 532543) (lf 532543)) (lf 1957999) (lf 1008919579315667022)) (node (node (lf 12416393367) (lf 123153356161100) (lf 12416393367) (lf 12416393367)) (node (lf 128107132035271) (lf 855781789896507442) (lf 128107132035271) (lf 128107132035271)) (lf 1999084) (lf 1008885487811264528)) (node (node (lf 128654404575394) (lf 1062942977795899404) (lf 128654404575394) (lf 128654404575394)) (lf 1080978823360086160) (lf 3547567) (lf 927825091357147160)) (node (node (lf 106114751766673) (lf 134152364916786) (lf 106114751766673) (lf 106114751766673)) (lf 1990887) (lf 864780748316999696) (lf 1080977167783411742)))) (node (node (node (node (lf 106663500628100) (lf 954855485616799784) (lf 106663500628100) (lf 106663500628100)) (node (lf 34638307680295) (lf 17181474884) (lf 34638307680295) (lf 34638307680295)) (lf 15906676901) (lf 13086605342)) (node (node (lf 113809185431687) (lf 8053686318) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564854) (lf 140749837778986) (lf 1564854) (lf 1564854)) (lf 62129454063665) (lf 756683904920043536)) (node (node (lf 95119098552453) (lf 17180983304) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114897932) (lf 1062953978012991550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3211529) (lf 83570937020440)) (node (node (lf 59927477723173) (lf 130851414065166) (lf 59927477723173) (lf 59927477723173)) (lf 1777815) (lf 3539287) (lf 954855485616750622))) (node (node (node (lf 9597689991) (lf 1080956277062467624) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322663) (lf 765702100633337892) (lf 135802505322663) (lf 135802505322663)) (lf 66528037642313) (lf 107213926809644)) (node (node (lf 97316511015049) (lf 7822320312737077985344) (lf 97316511015049) (lf 97316511015049)) (node (lf 565315) (lf 1153019372953288752) (lf 565315) (lf 565315)) (lf 141303419314353) (lf 756683910288834576)) (node (node (lf 26940786663461) (lf 140746615652360) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434573) (lf 1044942872669356092) (lf 62127843434573) (lf 62127843434573)) (lf 3359007) (lf 8855211858086892765208)) (node (node (lf 61026184060971) (lf 114360215797796) (lf 61026184060971) (lf 61026184060971)) (lf 14564368585) (lf 3195245) (lf 109955994992670))) (node (node (node (lf 79791760605864921497911300) (lf 819749698234925100) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228358187) (lf 1098979475154960420) (lf 4228358187) (lf 4228358187)) (lf 16040960235) (lf 107215269593152)) (node (node (lf 3691192343) (lf 954873077803089992) (lf 3691192343) (lf 3691192343)) (node (lf 15503777927) (lf 8707718983484380266544) (lf 15503777927) (lf 15503777927)) (lf 974903) (lf 8264961079325340647440)) (node (node (lf 128105521160357) (lf 13959299084) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192721) (lf 1153035866970128452) (lf 62128917192721) (lf 62128917192721)) (lf 3211569) (lf 7379562404179991855128)) (node (node (lf 62126769446959) (lf 12349472816) (lf 62126769446959) (lf 62126769446959)) (lf 15101264080) (lf 3187075) (lf 927847081589604382))) (node (node (node (lf 7379454317793767399558) (lf 1008900882584829996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362592303) (lf 101166210318374) (lf 4362592303) (lf 4362592303)) (lf 62129856700463) (lf 116561319755860)) (node (node (lf 972878684850667656) (lf 8855446078252865290324) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128107668971721) (lf 9002866889763781591090) (lf 128107668971721) (lf 128107668971721)) (lf 25636487230) (lf 8265096187314162008080)) (node (node (lf 33538393350187) (lf 140749299908620) (lf 33538393350187) (lf 33538393350187)) (lf 1744981) (lf 3375433) (lf 83570937397272)) (node (node (lf 132504104607913) (lf 13960151120) (lf 132504104607913) (lf 132504104607913)) (lf 1925315) (lf 107212048367632) (lf 116556286296094)))) (node (node (node (node (lf 2483134469) (lf 7822239234749645635624) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503480342) (lf 17181573200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7449944167) (lf 107215269134366)) (node (node (lf 13825597574) (lf 1080980466318344238) (lf 13825597574) (lf 13825597574)) (node (lf 175926223028284) (lf 1098971775351881770) (lf 175926223028284) (lf 175926223028284)) (lf 132507192107241) (lf 864770297587548176)) (node (node (lf 1026913085091496068) (lf 828753600028393480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322785372643846045710) (lf 140751448506448) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 3178765) (lf 756688305382555672)) (node (node (lf 97318390292645) (lf 765690006005432334) (lf 97318390292645) (lf 97318390292645)) (lf 1777753) (lf 3318163) (lf 94561087356958))) (node (node (node (lf 10134610055) (lf 1008898683561574440) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651826838) (lf 7010555471708161441828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 108807456308923179341512744) (lf 105564055535662)) (node (node (lf 114358941237384) (lf 927847081589702720) (lf 114358941237384) (lf 114358941237384)) (node (lf 46734412161093) (lf 1062950678941237296) (lf 46734412161093) (lf 46734412161093)) (lf 16443662515) (lf 774698305845559312)) (node (node (lf 57727649128487) (lf 8560172030501967134728) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192783) (lf 1071984262045827132) (lf 62128917192783) (lf 62128917192783)) (lf 3490079) (lf 900803493190025240)) (node (node (lf 25841409253391) (lf 11140562982) (lf 25841409253391) (lf 25841409253391)) (lf 761931) (lf 3408241) (lf 123151745138718))) (node (node (node (lf 92919001325703) (lf 900814488574951468) (lf 92919001325703) (lf 92919001325703)) (node (lf 172627486801970) (lf 1062939679261163556) (lf 172627486801970) (lf 172627486801970)) (lf 62129722466349) (lf 109964249989192)) (node (node (lf 12282159239) (lf 954873080219074632) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 1153051258790969392) (lf 57729259970569) (lf 57729259970569)) (lf 13872496543863466164312) (lf 8265006115321614434320)) (node (node (lf 6789194545579406164104) (lf 765702099425329164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 132506252353743) (lf 3506487) (lf 8265006119719660945432)) (node (node (lf 35737416572945) (lf 127555160834096) (lf 35737416572945) (lf 35737416572945)) (lf 876645) (lf 3383707) (lf 105561169854494))) (node (node (node (lf 2885804043) (lf 900825483422728238) (lf 2885804043) (lf 2885804043)) (node (lf 516151) (lf 1044926379994873894) (lf 516151) (lf 516151)) (lf 131957436268750) (lf 684626310210977808)) (node (node (lf 1288063580368977934) (lf 2097235) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8560262138234951729288) (lf 1153055656971763762) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248952513) (lf 1080943083460100112)) (node (node (lf 24741897609229) (lf 114354578489356) (lf 24741897609229) (lf 24741897609229)) (lf 16443449557) (lf 3391821) (lf 8265096191712208519192)) (node (node (lf 1080969475564863632) (lf 12751192124) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 8929278100447367282850) (lf 878307490654584856) (lf 774711497971826728))))) (node (node (node (node (node (lf 90117) (lf 7822194198753371848744) (lf 90117) (lf 90117)) (node (lf 133053122240674) (lf 16375513148) (lf 133053122240674) (lf 133053122240674)) (lf 7315693605) (lf 1008913529116033048)) (node (node (lf 9887797121270329483268) (lf 105561169854510) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228309039) (lf 9002803834970951778346) (lf 4228309039) (lf 4228309039)) (lf 62129856946257) (lf 7379382255796850196496)) (node (node (lf 1351843) (lf 8559928836122088685576) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 129754720993340) (lf 44535388921925) (lf 44535388921925)) (lf 3252619) (lf 864774695634059288)) (node (node (lf 33538393350181) (lf 140750239547404) (lf 33538393350181) (lf 33538393350181)) (lf 729111) (lf 3440975) (lf 1080947481506611224))) (node (node (node (lf 1351813) (lf 864783495485456424) (lf 1351813) (lf 1351813)) (node (lf 105015777091735) (lf 17181802604) (lf 105015777091735) (lf 105015777091735)) (lf 15638257863) (lf 123156241842206)) (node (node (lf 26939175854089) (lf 1008906378532192310) (lf 26939175854089) (lf 26939175854089)) (node (lf 141300197744825) (lf 1153025969620500522) (lf 141300197744825) (lf 141300197744825)) (lf 141303419363505) (lf 1080943082922557456)) (node (node (lf 100616656707719) (lf 1044936277747367944) (lf 100616656707719) (lf 100616656707719)) (node (lf 130855844044998) (lf 882809985133166652) (lf 130855844044998) (lf 130855844044998)) (lf 3375377) (lf 774702701878804504)) (node (node (lf 1062946280693907620) (lf 1071934784022216718) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510288969) (lf 3490145) (lf 927836086473162782))) (node (node (node (lf 7305658333200028598407) (lf 927836086473179180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288604825) (lf 7010564478907416199204) (lf 106115288604825) (lf 106115288604825)) (lf 1080992019110461608) (lf 927848737836482614)) (node (node (lf 1253509) (lf 7822347334334842257472) (lf 1253509) (lf 1253509)) (node (lf 1026930679425286276) (lf 936845484885508144) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8121131093) (lf 819734300642885648)) (node (node (lf 101716168335525) (lf 78069352218636) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388905489) (lf 8560226103384309628990) (lf 44535388905489) (lf 44535388905489)) (lf 3326245) (lf 1080947480969199640)) (node (node (lf 34637770711055) (lf 11408998442) (lf 34637770711055) (lf 34637770711055)) (lf 1843297) (lf 3375481) (lf 100060658843678))) (node (node (node (lf 92919001391241) (lf 1080958476085723180) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564735) (lf 1153029267752779812) (lf 1564735) (lf 1564735)) (lf 16175177901) (lf 131954482479180)) (node (node (lf 1261056275853262856) (lf 1080980466318344268) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135754527527676485861384) (lf 1071957878330212402) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17248985325) (lf 8855337954478412857360)) (node (node (lf 3154485291) (lf 91263491948556) (lf 3154485291) (lf 3154485291)) (lf 132505178546321) (lf 3440961) (lf 7822320290746845429784)) (node (node (lf 106114751766697) (lf 11945869362) (lf 106114751766697) (lf 106114751766697)) (lf 1876163) (lf 3539327) (lf 123151745384478)))) (node (node (node (node (lf 1597573) (lf 819747494782418984) (lf 1597573) (lf 1597573)) (node (lf 7852154917) (lf 134153170223166) (lf 7852154917) (lf 7852154917)) (lf 15638241445) (lf 107213658325022)) (node (node (lf 43433863553039) (lf 113254932774958) (lf 43433863553039) (lf 43433863553039)) (node (lf 12886466742) (lf 1153019372550635562) (lf 12886466742) (lf 12886466742)) (lf 62129722695761) (lf 8264825971336519286800)) (node (node (lf 1351717) (lf 104462731952136) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 882809992917844030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3514795) (lf 954846689523646488)) (node (node (lf 59927477755949) (lf 9529950222) (lf 59927477755949) (lf 59927477755949)) (lf 12618104419557378146326) (lf 3375445) (lf 864783491727163422))) (node (node (node (lf 1006706695) (lf 8855337967672552390696) (lf 1006706695) (lf 1006706695)) (node (lf 105015642841255) (lf 747687702123823140) (lf 105015642841255) (lf 105015642841255)) (lf 15503777959) (lf 13087211550)) (node (node (lf 44533509398541) (lf 1008906380142968886) (lf 44533509398541) (lf 44533509398541)) (node (lf 140750441922744) (lf 828760199782613040) (lf 140750441922744) (lf 140750441922744)) (lf 141303419347121) (lf 7379454313390888255504)) (node (node (lf 1035920284480454790) (lf 936823494652952584) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 1098982770468175932) (lf 1712209) (lf 1712209)) (lf 3424537) (lf 774702703892070424)) (node (node (lf 26941189349415) (lf 12349374500) (lf 26941189349415) (lf 26941189349415)) (lf 5973286937) (lf 3211625) (lf 94566053412894))) (node (node (node (lf 40133852274697) (lf 94566053429292) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717040758936) (lf 1044936279626416164) (lf 101717040758936) (lf 101717040758936)) (lf 1080992018976014504) (lf 107215269232704)) (node (node (lf 1677910035) (lf 954868682172563520) (lf 1677910035) (lf 1677910035)) (node (lf 15503794375) (lf 7231979457584931782704) (lf 15503794375) (lf 15503794375)) (lf 2023543) (lf 79172890640400)) (node (node (lf 97318121808009) (lf 1507340) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 9003083069142965534782) (lf 62128917192777) (lf 62128917192777)) (lf 3309867) (lf 7822239225953552613400)) (node (node (lf 35737416622121) (lf 129753781469226) (lf 35737416622121) (lf 35737416622121)) (lf 193520556802128) (lf 3473785) (lf 100063611633694))) (node (node (node (lf 6198790635083801870468) (lf 8265096202707324796972) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35738356211743) (lf 765703200144965670) (lf 35738356211743) (lf 35738356211743)) (lf 7584211051) (lf 113262784872526)) (node (node (lf 12416393353) (lf 131949449314380) (lf 12416393353) (lf 12416393353)) (node (lf 119311039013061) (lf 1062947375842558002) (lf 119311039013061) (lf 119311039013061)) (lf 17181868268) (lf 1080943082922934288)) (node (node (lf 15704875170) (lf 140748897206284) (lf 15704875170) (lf 15704875170)) (lf 1080987069898670224) (lf 3195205) (lf 954846689524023320)) (node (node (lf 132504104607917) (lf 17181327410) (lf 132504104607917) (lf 132504104607917)) (lf 1892547) (lf 878307490117713936) (lf 113257751363614)))) (node (node (node (node (lf 872488965) (lf 1008898681950552104) (lf 872488965) (lf 872488965)) (node (lf 11437260579116744491030) (lf 127557308317776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16443547845) (lf 100059182293022)) (node (node (lf 9664848006) (lf 1008919572671741998) (lf 9664848006) (lf 9664848006)) (node (lf 1581121) (lf 855777391849996330) (lf 1581121) (lf 1581121)) (lf 13577312605488510795824) (lf 774698303697960976)) (node (node (lf 774711505958748292) (lf 828752500516749320) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1695823) (lf 1098982775032021054) (lf 1695823) (lf 1695823)) (lf 3227913) (lf 6346436649659320827928)) (node (node (lf 59926403915789) (lf 17181032462) (lf 59926403915789) (lf 59926403915789)) (lf 2023623) (lf 3359067) (lf 1008898681950502942))) (node (node (node (lf 10134560903) (lf 8265096200508301541416) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 8707628904894762926116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66528037642281) (lf 1008900885470511148)) (node (node (lf 114910844559503) (lf 8265042170506912530496) (lf 114910844559503) (lf 114910844559503)) (node (lf 1614019) (lf 101166881407024) (lf 1614019) (lf 1614019)) (lf 132506789224625) (lf 774698303832293392)) (node (node (lf 22542605918217) (lf 7231979435594699227144) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523155985) (lf 1071964470836232252) (lf 44535523155985) (lf 44535523155985)) (lf 3408159) (lf 774702706844860440)) (node (node (lf 61026184060967) (lf 129753378816036) (lf 61026184060967) (lf 61026184060967)) (lf 15101272265) (lf 3309933) (lf 5100650526))) (node (node (node (lf 84122371432583) (lf 864785691555921964) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094058539) (lf 140749837729828) (lf 4094058539) (lf 4094058539)) (lf 15906726059) (lf 109964249628744)) (node (node (lf 3691241495) (lf 1008916274136842312) (lf 3691241495) (lf 3691241495)) (node (lf 1646665) (lf 9002866888664269963312) (lf 1646665) (lf 1646665)) (lf 16577880247) (lf 819734305072136208)) (node (node (lf 128104447385737) (lf 15570108428) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573321) (lf 1153049061109858372) (lf 123709085573321) (lf 123709085573321)) (lf 3244337) (lf 864774696439644184)) (node (node (lf 62125695688721) (lf 11811651632) (lf 62125695688721) (lf 62125695688721)) (lf 17181712600) (lf 3219847) (lf 954868679756480542))) (node (node (node (lf 7379454317793767399556) (lf 1080958476622889004) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4362592287) (lf 1044936279760633894) (lf 4362592287) (lf 4362592287)) (lf 7449731119) (lf 1080987068958376032)) (node (node (lf 157232243326990) (lf 1008922872817385556) (lf 157232243326990) (lf 157232243326990)) (node (lf 8560262142083443769540) (lf 1153025970157371442) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 210014640652350) (lf 8855391997673941401616)) (node (node (lf 26941055131661) (lf 104465953177612) (lf 26941055131661) (lf 26941055131661)) (lf 102762974726248130400632900) (lf 3408201) (lf 8265069170114444247064)) (node (node (lf 132503030800529) (lf 15839199340) (lf 132503030800529) (lf 132503030800529)) (lf 1925283) (lf 107212584501272) (lf 1080987063388209182)))) (node (node (node (node (lf 4630618117) (lf 8264961092519480180776) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091763) (lf 129757942218856) (lf 105015777091763) (lf 105015777091763)) (lf 7047274535) (lf 109964249595934)) (node (node (lf 1187857) (lf 123153356161070) (lf 1187857) (lf 1187857)) (node (lf 1441187619047702576) (lf 140748897353770) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 141303419363565) (lf 900799095143383056)) (node (node (lf 1026915284114751620) (lf 747672308961034248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12322920481182758551566) (lf 1099005864776204392) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3195149) (lf 7600815246673852039192)) (node (node (lf 130304007577771) (lf 7010564466812788293646) (lf 130304007577771) (lf 130304007577771)) (lf 6510288981) (lf 3375457) (lf 819749693805658142))) (node (node (node (lf 11208351879) (lf 1080956277599633448) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 8707655926492527198244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 128108608430249) (lf 113262784528430)) (node (node (lf 936845489248256136) (lf 954868679756578880) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97926681079912863791333380) (lf 1071957878195994672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577880243) (lf 7600833256674315042832)) (node (node (lf 57727112241161) (lf 1153029265873731592) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412305) (lf 140753058463804) (lf 53331750412305) (lf 53331750412305)) (lf 3522847) (lf 83567984361496)) (node (node (lf 61026049810471) (lf 114360350015526) (lf 61026049810471) (lf 61026049810471)) (lf 190221686292554) (lf 3457393) (lf 131948911902750))) (node (node (node (lf 110511187370119) (lf 8855337969871575646252) (lf 110511187370119) (lf 110511187370119)) (node (lf 172627486801962) (lf 140748494700580) (lf 172627486801962) (lf 172627486801962)) (lf 13429734148749317144620) (lf 116559171977292)) (node (node (lf 1253401) (lf 1008916275747618888) (lf 1253401) (lf 1253401)) (node (lf 57729796874249) (lf 9003083061446384140336) (lf 57729796874249) (lf 57729796874249)) (lf 1693419988264583272) (lf 8855301925681393827856)) (node (node (lf 8560081976655523119240) (lf 792723697592205324) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 123709085573265) (lf 3522871) (lf 8855301930079440338968)) (node (node (lf 62126769446953) (lf 129754184122416) (lf 62126769446953) (lf 62126769446953)) (lf 106994141370981130044981282) (lf 3408255) (lf 1008916274136809502))) (node (node (node (lf 42334217707533) (lf 105558217064494) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243487) (lf 140748628918310) (lf 4228243487) (lf 4228243487)) (lf 131957436235982) (lf 6198790635077291409424)) (node (node (lf 1288063580368977934) (lf 9126903816) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8560262142083443769480) (lf 104465953177660) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17248821441) (lf 756688302966554648)) (node (node (lf 59926403964965) (lf 127550328635404) (lf 59926403964965) (lf 59926403964965)) (lf 16443416773) (lf 3457357) (lf 8855392002071987912728)) (node (node (lf 1080969475564830864) (lf 13153894460) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 7315726437) (lf 89620398833688) (lf 7084324435803647606824))))) (node (node (node (node (node (lf 90119) (lf 8264916056523206393896) (lf 90119) (lf 90119)) (node (lf 16241811618) (lf 2097212) (lf 16241811618) (lf 16241811618)) (lf 15906709733) (lf 1080971123154092056)) (node (node (lf 1171471) (lf 1008916274136809518) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 1153018273038991402) (lf 4228309023) (lf 4228309023)) (lf 62129856946225) (lf 684626313297985552)) (node (node (lf 1368227) (lf 96766150443016) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 130854232637500) (lf 59928820162629) (lf 59928820162629)) (lf 3326211) (lf 900803493189894168)) (node (node (lf 26941055082509) (lf 140750642249740) (lf 26941055082509) (lf 26941055082509)) (lf 974919) (lf 3457359) (lf 774711497837576222))) (node (node (node (lf 1613957) (lf 900812289551695912) (lf 1613957) (lf 1613957)) (node (lf 135802505339063) (lf 17181818990) (lf 135802505339063) (lf 135802505339063)) (lf 15638257831) (lf 123158389325854)) (node (node (lf 44533509398543) (lf 1080963973643862070) (lf 44533509398543) (lf 44533509398543)) (node (lf 141300197744817) (lf 1153029268155433002) (lf 141300197744817) (lf 141300197744817)) (lf 132507191877809) (lf 79172890509328)) (node (node (lf 127005875314855) (lf 140749837500424) (lf 127005875314855) (lf 127005875314855)) (node (lf 114363102445710) (lf 1044939574134423612) (lf 114363102445710) (lf 114363102445710)) (lf 3522833) (lf 6715389545532692463640)) (node (node (lf 129754184655018) (lf 1153025967741452302) (lf 129754184655018) (lf 129754184655018)) (lf 8120967257) (lf 3514795) (lf 954857684640038942))) (node (node (node (lf 1122313) (lf 954857684640055340) (lf 1122313) (lf 1122313)) (node (lf 864792845495894168) (lf 1153019372147982372) (lf 864792845495894168) (lf 864792845495894168)) (lf 8855486620552901755048) (lf 1008906383028650038)) (node (node (lf 1745049) (lf 927847084408291392) (lf 1745049) (lf 1745049)) (node (lf 1026937276495052932) (lf 1044931877553012784) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443662549) (lf 864770297587679248)) (node (node (lf 97318121824393) (lf 11006148620) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192781) (lf 8781695118660283990078) (lf 62128917192781) (lf 62128917192781)) (lf 3162407) (lf 83570937151512)) (node (node (lf 61026049777679) (lf 104465013653546) (lf 61026049777679) (lf 61026049777679)) (lf 1585320401323098192) (lf 3408249) (lf 954863182198259742))) (node (node (node (lf 110511187435657) (lf 94566053675052) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362592303) (lf 8781695104366632828964) (lf 4362592303) (lf 4362592303)) (lf 15906676909) (lf 13087211596)) (node (node (lf 1261056275853262856) (lf 116556286296140) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 114912455614661) (lf 1098979476094484530) (lf 114912455614661) (lf 114912455614661)) (lf 2097396) (lf 900799098364952592)) (node (node (lf 90068884478223274941366282) (lf 792726996127137804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 132506252353681) (lf 3506497) (lf 8855337958876459368472)) (node (node (lf 97318390276241) (lf 104465550524466) (lf 97318390276241) (lf 97318390276241)) (lf 1876131) (lf 107212047630352) (lf 131948912148510)))) (node (node (node (node (lf 1335431) (lf 900812289283047464) (lf 1335431) (lf 1335431)) (node (lf 7852236837) (lf 17181425726) (lf 7852236837) (lf 7852236837)) (lf 16443613413) (lf 94568939094046)) (node (node (lf 43433863667727) (lf 116553870311470) (lf 43433863667727) (lf 43433863667727)) (node (lf 1573055) (lf 101166478753834) (lf 1573055) (lf 1573055)) (lf 62129722695729) (lf 8855121781696298680336)) (node (node (lf 3020234789) (lf 107761266884616) (lf 3020234789) (lf 3020234789)) (node (lf 100344237589254090412032012) (lf 936853188446388286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3547567) (lf 1008889885857398808)) (node (node (lf 59926672416781) (lf 104463134605326) (lf 59926672416781) (lf 59926672416781)) (lf 1777863) (lf 3391829) (lf 900812289282998302))) (node (node (node (lf 2617319431) (lf 900812292504485928) (lf 2617319431) (lf 2617319431)) (node (lf 105015642841239) (lf 8781397866791225835556) (lf 105015642841239) (lf 105015642841239)) (lf 1908841) (lf 927848736896958504)) (node (node (lf 44533509398537) (lf 1080963974181027894) (lf 44533509398537) (lf 44533509398537)) (node (lf 140750441922736) (lf 801737494722134064) (lf 140750441922736) (lf 140750441922736)) (lf 132507057660081) (lf 756683907336044560)) (node (node (lf 8486322021408760414342) (lf 1044909887320457224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523156041) (lf 140750239547452) (lf 44535523156041) (lf 44535523156041)) (lf 3490073) (lf 7600833261072361553944)) (node (node (lf 34637904994347) (lf 11006345252) (lf 34637904994347) (lf 34637904994347)) (lf 8120901657) (lf 3309929) (lf 100059182383134))) (node (node (node (lf 40134926016521) (lf 819749695282135084) (lf 40134926016521) (lf 40134926016521)) (node (lf 105565532782744) (lf 1062950678135930916) (lf 105565532782744) (lf 105565532782744)) (lf 7449976939) (lf 927848738507571264)) (node (node (lf 2080579607) (lf 1008911877701107776) (lf 2080579607) (lf 2080579607)) (node (lf 13490512007) (lf 7674701315354766327856) (lf 13490512007) (lf 13490512007)) (lf 991351) (lf 819734302119346192)) (node (node (lf 128104984289445) (lf 491532) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750363153) (lf 1153052359242137662) (lf 53331750363153) (lf 53331750363153)) (lf 3391789) (lf 8264961083723387158552)) (node (node (lf 62125695688745) (lf 17181261866) (lf 62125695688745) (lf 62125695688745)) (lf 193520556769360) (lf 3506553) (lf 900825483422728222))) (node (node (node (lf 7379382255801213173892) (lf 8855392013067104190508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362592311) (lf 792724797909237798) (lf 4362592311) (lf 4362592311)) (lf 7584211023) (lf 1008922875703066708)) (node (node (lf 14563877001) (lf 1008919574282502222) (lf 14563877001) (lf 14563877001)) (node (lf 128107132035269) (lf 140749434224690) (lf 128107132035269) (lf 128107132035269)) (lf 25636552814) (lf 79172890886160)) (node (node (lf 1417261) (lf 96761050169356) (lf 1417261) (lf 1417261)) (lf 1080987069898621072) (lf 3227973) (lf 1008889885857775640)) (node (node (lf 132503030833297) (lf 1507388) (lf 132503030833297) (lf 132503030833297)) (lf 1892515) (lf 107212048007184) (lf 1008922871206674462)))) (node (node (node (node (lf 2483101701) (lf 92367030173736) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 129756331606096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16443547813) (lf 100060054863902)) (node (node (lf 113259362508934) (lf 113257751363630) (lf 113259362508934) (lf 113259362508934)) (node (lf 35738356260913) (lf 1062942977796046890) (lf 35738356260913) (lf 35738356260913)) (lf 13577312605488242360368) (lf 79167924453392)) (node (node (lf 1026915284316102818) (lf 738665109706276872) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 61028331806735) (lf 1044949475108126800) (lf 61028331806735) (lf 61028331806735)) (lf 3293449) (lf 756688303369289752)) (node (node (lf 59927477723149) (lf 7010501416418004992014) (lf 59927477723149) (lf 59927477723149)) (lf 2023575) (lf 3391835) (lf 1080956277062172702))) (node (node (node (lf 11208302727) (lf 8855392010868080934952) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 1153014974101405732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129453998121) (lf 1008913530458210348)) (node (node (lf 114910844559497) (lf 8855337980866691924032) (lf 114910844559497) (lf 114910844559497)) (node (lf 1630403) (lf 936849889374634032) (lf 1630403) (lf 1630403)) (lf 141303419117745) (lf 6715389541134645952528)) (node (node (lf 57727112241189) (lf 8707718961494147710984) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 140750642249788) (lf 53331750412361) (lf 53331750412361)) (lf 3440927) (lf 819738698689396760)) (node (node (lf 61027123601455) (lf 134151425392676) (lf 61027123601455) (lf 61027123601455)) (lf 15101272217) (lf 3342701) (lf 113254932529182))) (node (node (node (lf 92918464454791) (lf 7822284272944942678060) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228276267) (lf 855774093315112996) (lf 4228276267) (lf 4228276267)) (lf 16040943787) (lf 1008916280780783688)) (node (node (lf 10268893319) (lf 1080973869248512072) (lf 10268893319) (lf 10268893319)) (node (lf 57729796874309) (lf 1153029268558086192) (lf 57729796874309) (lf 57729796874309)) (lf 16577781943) (lf 864770298393133072)) (node (node (lf 101716705222793) (lf 15838576652) (lf 101716705222793) (lf 101716705222793)) (node (lf 132505178595529) (lf 1153052362060709992) (lf 132505178595529) (lf 132505178595529)) (lf 3408183) (lf 7600923333064909127704)) (node (node (lf 35737416605713) (lf 104465416306736) (lf 35737416605713) (lf 35737416605713)) (lf 17181712592) (lf 3416479) (lf 1008911876090232862))) (node (node (node (lf 1006739467) (lf 864791188308672558) (lf 1006739467) (lf 1006739467)) (node (lf 4228309039) (lf 855775192826740774) (lf 4228309039) (lf 4228309039)) (lf 1080995317913796814) (lf 123158389522528)) (node (node (lf 157234323775510) (lf 1080980466855444564) (lf 157234323775510) (lf 157234323775510)) (node (lf 7969930299079227113608) (lf 1153049059901898802) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 210014640652350) (lf 954842293893496848)) (node (node (lf 59926672416811) (lf 104457765879820) (lf 59926672416811) (lf 59926672416811)) (lf 12544200349672429731908) (lf 3424585) (lf 8855364980474223640600)) (node (node (lf 132504104607889) (lf 16376070260) (lf 132504104607889) (lf 132504104607889)) (lf 1990851) (lf 774708756306296856) (lf 123153356161054)))) (node (node (node (node (lf 1122437) (lf 819747499211669544) (lf 1122437) (lf 1122437)) (node (lf 101717107957911) (lf 130857453863016) (lf 101717107957911) (lf 101717107957911)) (lf 7449927719) (lf 13086851102)) (node (node (lf 9346855575561) (lf 131949449314350) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223028272) (lf 8707718980185845383210) (lf 175926223028272) (lf 175926223028272)) (lf 132507192107217) (lf 79169937719312)) (node (node (lf 30239724216359) (lf 8781397851398063046664) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920481182758518798) (lf 140753059119208) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3244301) (lf 7822176175558769311768)) (node (node (lf 130303739125925) (lf 855761998687207438) (lf 130303739125925) (lf 130303739125925)) (lf 5973385289) (lf 3408225) (lf 864785690750451742))) (node (node (node (lf 13355835527) (lf 819749693805674540) (lf 13355835527) (lf 13355835527)) (node (lf 106115288719529) (lf 1153018272636338212) (lf 106115288719529) (lf 106115288719529)) (lf 128108474212521) (lf 123158389325870)) (node (node (lf 114361021636750) (lf 1008911876090331200) (lf 114361021636750) (lf 114361021636750)) (node (lf 125908377215173) (lf 1098979475960266800) (lf 125908377215173) (lf 125908377215173)) (lf 2007157) (lf 7822194185559232315408)) (node (node (lf 57727649128485) (lf 8781695088973470040072) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 140753326932028) (lf 62127843434513) (lf 62127843434513)) (lf 3178789) (lf 927825091356901400)) (node (node (lf 34637770743823) (lf 17181229094) (lf 34637770743823) (lf 34637770743823)) (lf 6510321749) (lf 3482023) (lf 8053440542))) (node (node (node (lf 110512261111943) (lf 900814491527741484) (lf 110512261111943) (lf 110512261111943)) (node (lf 532541) (lf 8707718976887310499876) (lf 532541) (lf 532541)) (lf 13429734148749316948012) (lf 116561319460940)) (node (node (lf 153933305790472) (lf 1080973869785677896) (lf 153933305790472) (lf 153933305790472)) (node (lf 99135754527527676485877828) (lf 1153052358302613552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1693419988264583256) (lf 864770301345923088)) (node (node (lf 8560118005452542083208) (lf 90163980304396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 132505178595473) (lf 3391803) (lf 864774699392434200)) (node (node (lf 62125695639569) (lf 130853695766576) (lf 62125695639569) (lf 62125695639569)) (lf 1892581) (lf 3441023) (lf 1080973869248479262))) (node (node (node (lf 9887652990688889487364) (lf 927847081589604398) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 516143) (lf 8781695105466144456742) (lf 516143) (lf 516143)) (lf 131407344877774) (lf 6346364587667236257808)) (node (node (lf 303139) (lf 74770817318920) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 107764488110140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419248833) (lf 774702701744472088)) (node (node (lf 33538124898317) (lf 129749620326412) (lf 33538124898317) (lf 33538124898317)) (lf 134154915848388) (lf 3490125) (lf 954846691940007960)) (node (node (lf 8855301943827363070096) (lf 13959299132) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7047258181) (lf 107212584878104) (lf 7379472340983537303592))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855211866882985787432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094058533) (lf 114361960628286) (lf 4094058533) (lf 4094058533)) (lf 16443580645) (lf 89620399194136)) (node (node (lf 25840603766799) (lf 1080973869248479278) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 801734196187250730) (lf 4228243487) (lf 4228243487)) (lf 62129856913457) (lf 7600743184681767469072)) (node (node (lf 1400995) (lf 12349145096) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 134152767569980) (lf 59928820162573) (lf 59928820162573)) (lf 3350935) (lf 83567984230424)) (node (node (lf 59926672416805) (lf 96766553096206) (lf 59926672416805) (lf 59926672416805)) (lf 581655) (lf 3490127) (lf 92362064068638))) (node (node (node (lf 13221798021) (lf 7822320299542938452008) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 17181868148) (lf 101717107859607) (lf 101717107859607)) (lf 16040911015) (lf 131954482479134)) (node (node (lf 26939175837705) (lf 100063611813942) (lf 26939175837705) (lf 26939175837705)) (node (lf 141300197695665) (lf 1153049059365027882) (lf 141300197695665) (lf 141300197695665)) (lf 132507057856689) (lf 6346436645261274316816)) (node (node (lf 819747502366670982) (lf 855758700152324104) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130855844044942) (lf 1062953972912341052) (lf 130855844044942) (lf 130855844044942)) (lf 3375385) (lf 7084324427007554584600)) (node (node (lf 129753983303844) (lf 93469494558756) (lf 129753983303844) (lf 129753983303844)) (lf 6510288921) (lf 3539297) (lf 1008900880973791262))) (node (node (node (lf 13745036271621) (lf 1008900880973807660) (lf 13745036271621) (lf 13745036271621)) (node (lf 105565532897448) (lf 101166076100644) (lf 105565532897448) (lf 105565532897448)) (lf 1049465172316979368) (lf 1008913531129298998)) (node (node (lf 1745029) (lf 8265096213702441074752) (lf 1745029) (lf 1745029)) (node (lf 5302198343) (lf 1062946276330930224) (lf 5302198343) (lf 5302198343)) (lf 16443547861) (lf 79169937850384)) (node (node (lf 128104984289447) (lf 11408850956) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750395921) (lf 9003056047545201262654) (lf 53331750395921) (lf 53331750395921)) (lf 3227943) (lf 819738700165857304)) (node (node (lf 1450033) (lf 114360618450986) (lf 1450033) (lf 1450033)) (lf 1585320401323098192) (lf 3424633) (lf 1008906378532012062))) (node (node (node (lf 110512261177481) (lf 8855364991469339918380) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362592287) (lf 1153051257985663012) (lf 4362592287) (lf 4362592287)) (lf 1080994218402152620) (lf 954876383787122766)) (node (node (lf 153937533673480) (lf 1080987063388209228) (lf 153937533673480) (lf 153937533673480)) (node (lf 110514274869385) (lf 140749837844530) (lf 110514274869385) (lf 110514274869385)) (lf 2097388) (lf 954842291477512208)) (node (node (lf 11544125602) (lf 93462515236876) (lf 11544125602) (lf 11544125602)) (lf 1080987069898670280) (lf 3522881) (lf 900803496411463704)) (node (node (lf 132503030833321) (lf 114361155321906) (lf 132503030833321) (lf 132503030833321)) (lf 1925351) (lf 756694357259911184) (lf 8053686302)))) (node (node (node (node (lf 1597575) (lf 92364077383720) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 114362363281476) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 107213926793246)) (node (node (lf 81605370723237347941498886) (lf 123151745384494) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12886466742) (lf 855785095679164458) (lf 12886466742) (lf 12886466742)) (lf 62129722499121) (lf 684626316250775568)) (node (node (lf 88255274378863047984037892) (lf 114358336749576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827885064449117683724) (lf 1044939579503476798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3178761) (lf 1080947480969068568)) (node (node (lf 33538124849165) (lf 114358739402766) (lf 33538124849165) (lf 33538124849165)) (lf 2023641) (lf 3473749) (lf 92364077334558))) (node (node (node (lf 2617368583) (lf 1008898681950797864) (lf 2617368583) (lf 2617368583)) (node (lf 135802505322675) (lf 6494019616045590200356) (lf 135802505322675) (lf 135802505322675)) (lf 66528037642343) (lf 1008913530189774888)) (node (node (lf 10035389090457605750792) (lf 900825483691229248) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 140750441873584) (lf 7010564485504485965872) (lf 140750441873584) (lf 140750441873584)) (lf 141303419314385) (lf 8855193839290336739344)) (node (node (lf 1384489) (lf 1071931485487333384) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 936856480001851452) (lf 53331750412365) (lf 53331750412365)) (lf 3522841) (lf 8264916047727113371672)) (node (node (lf 26941189349391) (lf 104464611000356) (lf 26941189349391) (lf 26941189349391)) (lf 15101272277) (lf 3178861) (lf 105557411610654))) (node (node (node (lf 40134926082057) (lf 8264961094718503436332) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228358195) (lf 1071957877390688292) (lf 4228358195) (lf 4228358195)) (lf 7449960491) (lf 105564055994432)) (node (node (lf 1677910023) (lf 1080969471739166784) (lf 1677910023) (lf 1677910023)) (node (lf 13893165191) (lf 8560145030894435418160) (lf 13893165191) (lf 13893165191)) (lf 8121147447) (lf 7822239221555506102288)) (node (node (lf 101716168319113) (lf 12751192076) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843385361) (lf 1153055657777070142) (lf 62127843385361) (lf 62127843385361)) (lf 3178801) (lf 819738703118647320)) (node (node (lf 35737416622097) (lf 97868346441776) (lf 35737416622097) (lf 35737416622097)) (lf 140752589619408) (lf 3539321) (lf 105558217064478))) (node (node (node (lf 7379454317793297612932) (lf 954857687056285740) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35738356146207) (lf 9002812839971183280166) (lf 35738356146207) (lf 35738356146207)) (lf 7584210991) (lf 1008922877850550356)) (node (node (lf 14564139161) (lf 1080977168320561230) (lf 14564139161) (lf 14564139161)) (node (lf 114912455598217) (lf 8707718984583891894322) (lf 114912455598217) (lf 114912455598217)) (lf 25636552766) (lf 8265069165716397735952)) (node (node (lf 26941055131685) (lf 1062946276330831884) (lf 26941055131685) (lf 26941055131685)) (lf 696403) (lf 3342661) (lf 1080947480969445400)) (node (node (lf 106114751733905) (lf 12752191550) (lf 106114751733905) (lf 106114751733905)) (lf 1990891) (lf 1008913528579162128) (lf 1080980466318344222)))) (node (node (node (node (lf 4630585349) (lf 7084369471799921393704) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 130855843250256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369543845) (lf 105564055535646)) (node (node (lf 13825605775) (lf 1008922871206674478) (lf 13825605775) (lf 13825605775)) (node (lf 1441187619047702576) (lf 1071950177185005610) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13577312604388730732592) (lf 819734300642754576)) (node (node (lf 8412490009117514285188) (lf 8781388844198808289288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920481182758551622) (lf 1071971072872398928) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3326217) (lf 7379454317788934766616)) (node (node (lf 90673421238059478307602444) (lf 747675607495917582) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 135254427353238) (lf 3490139) (lf 92367030124574))) (node (node (node (lf 13355786375) (lf 954855488033030184) (lf 13355786375) (lf 13355786375)) (node (lf 9076626847213796245654) (lf 792723698397610020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500509225) (lf 1080971124496269356)) (node (node (lf 96766755192968) (lf 900825486644019264) (lf 96766755192968) (lf 96766755192968)) (node (lf 1613893) (lf 1044936280431722544) (lf 1613893) (lf 1613893)) (lf 16577896691) (lf 7379472327789397770256)) (node (node (lf 26940786663433) (lf 1153025967338799112) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 1044949469739221052) (lf 62127843434569) (lf 62127843434569)) (lf 3473695) (lf 864774695634190360)) (node (node (lf 34637770743847) (lf 17181212708) (lf 34637770743847) (lf 34637770743847)) (lf 14564270233) (lf 3375473) (lf 116553870065694))) (node (node (node (lf 110510650499207) (lf 864785694508711980) (lf 110510650499207) (lf 110510650499207)) (node (lf 1414164371881738282) (lf 1044925280483246116) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1941613) (lf 1080973874818842696)) (node (node (lf 12282175639) (lf 8265096218100487585864) (lf 12282175639) (lf 12282175639)) (node (lf 44535120437257) (lf 8781695110963702595632) (lf 44535120437257) (lf 44535120437257)) (lf 135805928259766) (lf 7822284257551779889168)) (node (node (lf 128105521225897) (lf 2097164) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912858284177) (lf 1153055660595642472) (lf 114912858284177) (lf 114912858284177)) (lf 3424567) (lf 7822284261949826400280)) (node (node (lf 62126769446957) (lf 114361021104176) (lf 62126769446957) (lf 62126769446957)) (lf 140752589619408) (lf 3359103) (lf 1080969471201902622))) (node (node (node (lf 2885787659) (lf 100063611633710) (lf 2885787659) (lf 2885787659)) (node (lf 4228309023) (lf 882796790993616934) (lf 4228309023) (lf 4228309023)) (lf 131957436268774) (lf 131954482544752)) (node (node (lf 157234323775502) (lf 1080987063925211232) (lf 157234323775502) (lf 157234323775502)) (node (lf 8560226109437932765320) (lf 1153051258925187122) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248952545) (lf 1008885489422041104)) (node (node (lf 33538124898341) (lf 107756703416332) (lf 33538124898341) (lf 33538124898341)) (lf 12544308438262711230546) (lf 3457353) (lf 927825094175735832)) (node (node (lf 1080969475564863656) (lf 2097336) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1990819) (lf 878296495538143256) (lf 131949449314334)))) (node (node (node (node (lf 11074084997) (lf 864783492532666408) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669491) (lf 17181769832) (lf 135802102669491) (lf 135802102669491)) (lf 16040927463) (lf 113262784528414)) (node (node (lf 26939175854093) (lf 864791189114060854) (lf 26939175854093) (lf 26939175854093)) (node (lf 175926223011888) (lf 8781505956480817807402) (lf 175926223011888) (lf 175926223011888)) (lf 141303419363561) (lf 954842291477135376)) (node (node (lf 88859811084653856798556166) (lf 8781415865796572561416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920480632667160590) (lf 1099008063799459948) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3293453) (lf 8855193843688383250456)) (node (node (lf 130304007577765) (lf 882783596854083598) (lf 130304007577765) (lf 130304007577765)) (lf 8120901717) (lf 3440993) (lf 900814488306286622))) (node (node (node (lf 11208417415) (lf 900814488306303020) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719513) (lf 828760198977306660) (lf 106115288719513) (lf 106115288719513)) (lf 132506789159081) (lf 131954482479150)) (node (node (lf 936845489248256136) (lf 1080969471202000960) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1026937276696404162) (lf 855780690384879664) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8121131123) (lf 8855211853688846254096)) (node (node (lf 57727112224777) (lf 1153049057083326472) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 140753461166140) (lf 53331750395977) (lf 53331750395977)) (lf 3227941) (lf 954846689523777560)) (node (node (lf 61027123585067) (lf 96768432144426) (lf 61027123585067) (lf 61027123585067)) (lf 6510321741) (lf 3506545) (lf 864791188308672542))) (node (node (node (lf 92918464454789) (lf 927836086473424940) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362575917) (lf 9002866882067200196644) (lf 4362575917) (lf 4362575917)) (lf 13429734148748914294828) (lf 123156241842252)) (node (node (lf 1261056275853262856) (lf 113257751363660) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135164195684672269221896) (lf 101167015624754) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1693419988264484952) (lf 900799095412162576)) (node (node (lf 8560118009301034123400) (lf 1062939679260966924) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 132506252353737) (lf 3350935) (lf 900803493458673688)) (node (node (lf 62126769446929) (lf 17181311024) (lf 62126769446929) (lf 62126769446929)) (lf 1925349) (lf 3473791) (lf 109959216431134))) (node (node (node (lf 81000834017446539126980612) (lf 954868679756480558) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516127) (lf 792726996932493354) (lf 516127) (lf 516127)) (lf 1974385) (lf 684626311284719632)) (node (node (lf 319523) (lf 855758700151930888) (lf 319523) (lf 319523)) (node (lf 5302231115) (lf 114361557975100) (lf 5302231115) (lf 5302231115)) (lf 141303352131776) (lf 83565970964504)) (node (node (lf 59927477723179) (lf 130849266171916) (lf 59927477723179) (lf 59927477723179)) (lf 729159) (lf 3359055) (lf 8855446045267516456984)) (node (node (lf 450611) (lf 15570108476) (lf 450611) (lf 450611)) (lf 7047258149) (lf 927848735823216664) (lf 774711499985092648))))))
set_option maxRecDepth 524288 in
private def p17107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafe15982be822f040c08b412d820a04b20b3c10702cd04ae082812a825304140944127820a049a160c2b305810b0e15982c282d7041c0b54169820e05a2100c1090401051e0828146973f06645cf4c3186ca13dc1ea4c2f88da13c2616c2b905bd2d661d380e517e22d625f5c0cd17d50af626382bc98570d4c1e8457d8b4a15f2614c2b7097a0df2613c3ad009e10dc612c0e50a5a137a611c0cd01e930862e8829c8537158414d45758b9215d206ecbf101b9307e27b83d2982f305c26f4c1d9772137a60dc27909a213ba5eacbd517fb0e0c1c086a697cf0e9413f8bd497c7133c26f437586de0dd25dfc4c3177d2ede219843710b52e7606680e0923b012407245698892287a292c5690a49245e49e8917026a24722bfc5d90afd2026266880881cf041c5ce40dd81ce0e0c06e4b6f89ee0f3a404c46f092a13cc5e585b68ac70384295856284330e0c1c08218900f169c2b3829e8b7716f42dd48058866137a15ec2bd06f91e162b0829c8e27047410c457384ce033414c8bb70ae515965f3829a846b0eb411a45398b8a13721cac3a50b4507f60fe87850aca301427d83b50e2603341ca827f14190e563c2880904c603d429c84cd0b4a1784277423581c214b426e423384660e5411a45658f0a20242b28713100703343fdc4cd0ff309fc353cb6f01e915963c2880510120e9413f880317a907f60fe871310120eb43c280cd0ff62f8c2b945318a4e03820fec531076a14c41e883d30f0a1fec3fc84f70d4e07f44034531900a20243fd83a50f0a159438980cd0ae614c42ec859b17fa0f222b2c7850ff6099c5b5856510070ef4062880296ef15845b54801899a09a45e247ff81ea1ff65db829c8ff31fec1e983d109ee201c13987fc83fb07f40ef86a70f0a1fe4043846f130e277419080968ffb2024266832b170e0d6c3fe87ff10020b1c17f8b768b0f161c2794c19899a13ba5f7c06516f917165bc85c48aab13e40fa82ae84b3085c12c85550abb17542ae458d86de0ef45b184c30b192d7e1428bef16bd305e2778c159796170a2ebc5d90bae2f221e7c35f07660f3a609c207135530461de84c3178117362ec85d709dd159e2b485668b472d8c2d185a50b9a303e26184dc981b177c2c2c5bd0b09302e02580e496cf133c5b34c09979a0f22603c36507a9301627d83d298070ea4600c43109bd2ffe1438bda878b0e8c1a583c497fb0efc3ff4bfb83be0a725efc01d00a600422b2c5610aca17642d285310b462f7c07a4bf98b4e03d429dc5690a752fde1068a4497eb085c2abc5c90aad2fce0708bf18b3e14ae2e4852a97df2db45e44bd78ac217645eb45d18ba2175a5f6c3c70b361764066827b17ad2f665ec853097d70e9c5f4cbe301e92f9e2b28bbb01ed2f962d285a297c72dcc0704be1819a15ca039c2cd072d01c6038800900e52f7e1c183c897bb074414e4bdb88de13c25ecc5d90b352f5e29880f497ab0f242cd85d90a62175c5de4bbf87420dbc5df455b8ad2156a5e9cb6317a30a645e7c5a30b4a15925e6c59b179717642eb4bc989a20a142774bc7874e0f225e2c4ef0bae17642b08298978709d45794b7b818600422c6cb7b06ed15ce13380f485c70b8c2c685d50ae52f061b7839b06ee2dec5b14bbf86ee0384294c58d0baa14a25decb7501e92eee2d285389773168c2d285cc976f14c42e8c5d90ac115161d680e4885701442a285d10a1d10a62158429072d115622a8476808304141238229072e10ac020420587de0fcc1024bb587e60f9c01a812a8a5b17342d2852c976710142214b9782122e5a5d8c451034d2ebe22781c100f205920a3c425028e2e825d6c039072d2eae20f847680830104095453d8b5e14f25d4c3e108cd116e240845a974f0b3400842038212080a22dc44d08b514be1d8839686f700941bd451b8ba6146a087c103021d1436286852e974b104408cc10302310b1615982c49747107c2224ba1807604aa2a8c51b0ba615422dac415022b040c08a45078a0e16d22d7c5d10a8916a60818027082e04622a3c41f088514062a285010b5e116a281c5030a8d0f6e1ed85070b51153e2a781e0973f05040818b9f022e0f7c0b44b9f801204ac1f38168973b114c0b4411b8206046a5cdc2b3004e105c1614b998206102c08a45498ba215222d9c5b30a3f166428f456d8b8215b25cbc4b90409044e0818112972b040c0138417022d14fe2e0853e97270ebc1e84b918bb214c25c7c10904092e36016841b023d2e2e404843510b92e160af8159081611022bbc45302d5142e26684df053a171c2e485628a132e143c687df08661f72170c5cb0b9a142428585770a5a0b841c380e2971316f42bb4b8787660d841e84b85970a1e5c2188794970b10d421b87f6889712bc224c44b07ba11225c1c4b503f50bf61d7839685ef0bf41c682f686f70acc1bd841305892e06081841702352dfe04386ff01161c225bec3b701e12dee2ce8b798baa1632186c2ff06192dde277846d0b0f178418b850b0b0d2dd61c484ee88f711540b5447988f60f9c23c4b738a6217642934b7181ee2dbe2778b6d8a7216942f04b6b84ba0a625b4c46108ca0fe25b3c1ff042d2d961d684dc96c70e6c1de83c896c30efc1e58345068e1be25afc0d301e92d761a883a707992d6e1df834716b30e9c1e2410f8046046a07ec0fd021d) (ReplayFast.packedGroup 6 0x104c275496192c22b2451e818f12e125864b08a5b030a26024b0c183031225825c5c1fd176e2e2c439496b99c628d44b5818f1535338e671817d02ee2582671cce314b5337e6728cdf12ce05ec4ae4cdf8302337a672c97d14b205e454a4a3399ca05f40c78a3299cb25a40bb895e992f0e941a28c9695a319d4218865494732a0451c8177157d29765688ce514ba062c52a4ce58306061c5934ad194722b440c88abe9547094c5514bd987362f6257bc3bf15ed338e4c08179153533864a381771289337e0c98a3099bb10341254cdb82c6273264acc9509bd2bde1d28433183a0f22558c1ff115529165588a45030e2bda66cc411021d0456208811499af0ebc1e94cd599aa0d1c1a8876e99ab1a341a2868499a70e941e44cd187720f1a667c3bf078d30061df8345078d17661d2834b0bb23002666c3ad01c1332e2c88c029993137460a84ec998f0f9c220458788e60b1c17f8586998b017c02a8010991b07bc15643ef87de132260dcc1b0ab632325f9cbf30791330e1b180c0955b05bc556455984ee034c6518559177603ea660c1ff0e9932fe21c8cbd80a214542d64cbb865e0c6e17f831a9973118c2734cb798de328a2d8c34105fe0b1c2d84cb586b60f52659c39f07521d8a658c2b9142114e629c837298f731ec07d4caf82c62a8a652c16712c92fd60d08577035128be23181a892cb28bc6528bf514fe063c4b24ca582de06140c1896697eb05dc0bc896c945f2fd451b895b02fa28ba5facbf512b206245184ca182de061c0c18a94989705dc0bd8ac697eb05cc0b8895c95f3008c2d1c4150235103657c85a309f60ab40f181f109ca139c20684c916cf0fbc2334b5b84f209f413f87ac8e9f10c4404474b8e9609f443b474b850609dc3de45a3848608f42d18b5b0e961f2c13f874e96b722ac3a5c1ff194a2fd22d1c243047a2d6c11e8243074a1d2c5b38ca1074a133465785a296cf0e942678c4b16cd1d2e1d284c3099a2d9c2d1874b195f09fc5f54b67983609e42ee8b670aae1c2c651c0d319192d6e6588cb3099a328c65785dd0aae09e42618b5a9967130c4544cb1899a328c26e85c3179632be2778c1b04fe168a3e2c3a51945068e23181a28b471f1c2d187c493c707fc13089e2995b00941624cab89e632a660a84de96cf03445b385570bba306a653c4f3179a0f1a652c0d301a21c42651c39f075a1de2211c3c106ed0ba617882e9072d10862118421072d2fde3be83a711e52d0620a84c88e9f1f2c5f5874e95f308f41484a6982ee060c54249b5936a29a45fb8aec94d308241058a5a936b29a457c8b40935326a44da4c8f868a321664283c69353323c10489a89943133426e85c31796312c60d874a98970ef46254b5b8ef222a40688b669407081c4db49e997e62d6a4daca03136a27a264fc9f90546281264ec39f1899326e1e08c4a99330e7c1e084c3099e312a1bac2b906e9325e26e8c9597720f1a649c4bb040526d610389b4935308344d44c8f991e278a648c35907a9323e10589ac95f3081c57c455b8ab6178a646c27916cd322e1d983d297eb306c268827917e9322660d827901a207fc2688bf597ea1772480c9411202029c4c34c8780d2090406b8b7c990b17342cd4bd997b231da641cbcb18312e3625e8b8c990311bc2794c7f83a611bc24a4c7d850e1c8a63dcc45063931e613e84ee8a4b169c29280ae98e70a1c6394c77877a0f1a63ac1d3010e02ba5edc27d17b531ce04380f898e309ec07b4c6f8aae2f262ee8bc898db09fc5ea4c6b899a137221ec43303f90fe621d843d07f1215e08b80090255214e20782c28e4f1c9c062885290ab10c41d484cd05fe0b1c236831718ca160a429c85510ae13341cf885298d3022461c4c678bba13b2632c59109bd173e29d85ce87270e4c17d4c6381ae03c24d5c20d13553186164832298bf10cc2704c5d85fe15ba62dc08901ed316616385c897db0ef41cd833f05722fb262bc0910021315626184d8882f105c16249bb942626ec09a89b08b4316142d0479d88a2119a393c857099a1c9c3ce8c53819a1fe2628c5850bbe13ca171c2b907820b8c1ba4c4f8112116a429c853189b0f042618c4b8a720dda624c27f1845311e18b8c0d09d931162c2853680e700e40394c4396f2130c1b94c41875e0f5a2c9c5930b5530fe26684ec98672f2460a8c328a5b30ec2968be2987b0b241924c3b81a2039261cc2c7063130de06c8010986b2dcc07945c7877a171a5f6c37516f216741e343bb877617822e2c5c506e52f061ff80fc8b8f0f1c2ce8b790b8d2e3622b84ea970310241614b71804e2e022eccbb9079917565c885d38b360f322e4c2ff062d171e26183768b83009416145bd88de0a0c27945298a520dd22d8c46d062d169620482be8b33036401b839685c30eac1704597874e2fb22cac3bd1781116e13f8b7085770fec22d416582762e3208fc0ff023d0406080816485630ac415d437786de0dda1b9c36f06e50eee2d283ba8a271704289456b8ba615aa2c9c5d30b6115ee2de857a8b2317242e345058baa14122bcc5d50af115362ea854c8adf17642c8455f8abe15ba290c5990a4114562cc85148777165c1dd45918b260eea282c59507750e2e2c8838a800f1414003412181fe0482619c4cf16c92ebe0808bae974304145d04577820e15da23dc10708f5)) (q (ReplayFast.packedGroup 6 0x1d026a4c2611409351e091801086030a4415440078602001a6a2c1f509f234f26a1cc830b85350613e8c849a7f09fc60c4d3d85220ab269cc40f195930962668d38864f0c9c19482c906d91abe357804b105523c64788c249a7713345e58c789a730cfc6424d37867e1b8a478c0c511e21fcc60887ee91e3031467988f11a6b133413f8d3389de17742c88d2498cb133c1ca4c25984a1fcc1df870f075a0f242cd8bcb099a3192698c26102c6096a632cc790f7531361df8bc6984b200c3bf8be7877e2f9a400c25d10011c5e38b825f03ca1ca2610c43118c9171626185c48d5710c421986aa977f31341c48bbe95df0744266846f04e233da3fec471063503e6043826f0ffa03e2079c2ff011203cc3ffcc450631075e0ed81d703f915ce12e85728a6303342988bcb15dd173613387fe8b6f17342db4bbf87822efa5b9c0c7002114c61d68530964f1334139829d0b9a1582577c27318312bae1348a9d9842293a2a2c267019a308c5b985448b7f0eb4612457d869201ec22c8311092e15f42df4a8995122a745778253164d2a265758a95049e2a22575c25504a22baa697c2b5072d34b622c849287cf2ecc20283e69a5703540214b53857210dc5a94d29899a14e2693c109020a08da318c0d70c6203c2683c2cd0085111e03284471a0d0b1617d82f508120b12336c0c50cda19bc5bd4d25873e303a377c349068a0cc43774d23983e0da41e84d2186de0f0428244db89b60e042704d1f868210c41714d1d9796293a68dc4cd181b11b42798c0d063517161e0839f08620ae42e284e09a33035c0318d17848203c229cc3a907820ae4261853887df0f7c1f74d0d84be075c14b4c2b876630aa626c3ad18990dd61e0837495c710cc2188716923b0eb448e452d875a14b2171c39d05c5151e2298ae2880f101c2a345bd89a216f2625c16f18952fde3e28bf698770eb461d4cb3875a32ca5ecc3b518090af61d882bc949f09a460c493d83d2069204cc0f50016032404c837989f6335a04cc2b3001603d4064855507e20f8c04c846703d2341415484e304c60df45ec83991a12308c0668535172214ec295859b0bc6037c02280c106560f345274099801603d4064855507e213a41bc80990c6b07a468a409980160fc41f18169023602640f782a912ca098c2fb8d0d0c6902661f1800b02360fc40b483eb088618bc04c893d0552259413185f71a1b2fac307493d85660fc415a83eb016a02cc23b82f906520d9a04cc00b07e20ad41f5800f127a01bc05c84770646026249ec2b3056a0fac1f183b11279191e5af864697b31874313862b0c4a17cc1df8345075a3442527c67317b618f207ac0c507ea0f8c26480f48cb72c7c581820d149918de0f481a88c630e3c11b444787d60f8c2238bd9088503d61f1800b01ea05b408d84d787ea2e3c4d440f587ea2e3c00583f107d60f8c32d80f5023618c427c84770c6e11bc1fa83eb09ae293a07ac65b07e205ac062800b07c607a40d081190486018c15480c1016e0cac042826309f6343407a8d170712116a32dc3f102d6002c1f1865b03d20abc0d082430231196e1fa8b8f00160f8c08d89b481eb098c6868d170cb603d43384d178c42171c3154d1582d60692689c3af06f9343e1f882b507d60d6c6874a2d85660ad41f583e307660d8449ec2f305ea019c2214917927a245c09d813f1459196e131800b001e0e942e384cd190a0efc32d45c7874a171a688c4cd1909343e23b83229a1b19d433784cd073e130c27785db16f2108c3304d0b88ee0ca20a5c14b022d135e07784d69a13182430186050bfa0e941df834514fb1334532c27f190918fe23684730c7d24f649e8a7d0266299264bc3bf192d07260e4880895a32b443394bd986c62f62683c2b3056a0edc17c4bbd84fe2ef2682c1e9055d2d660248b589a0707c41574cff8216337c0c88a3289af0ad411f80e909ae0e5a317c62f0016003c31a8cf504c2043467f8a30955b2ab45204d0184fe316a5ecc2b3056a01941db82f481eb2f6407a4ae38336119a527cae3149e081c5824cff82c618f267ec11b03c6046267dc63d0c4a0ad400785ef0126021c194899108e219a235dccfb1086021c35d4cfb811a02243594ceb874a33aa67cc40f05890026004809890af11cc4344425884a0504205885682cb11cc46240ff81fe059267bc29d0ba213ca67ac10702d20fc40084cf3877e31b2403c80716c50f9e1f3846699e30ef45f34c25819a3092677c03b024d31de01a81268a83150428f807c96970ef46364427805a2a820a2c3df02d504ae0a28035084e04aa090c02d02412c6e04d809695b7106421c402f805e07145504aa984fe1e1a550c41d023d2a0e2508478842b0e6c63b41bf88fe11e20dac03b013106c61da83d2835b06b45698a83037e2b6a09eca51163604f455e41ad835a2d2c0d88aa0835b06b40da8aa8842708541c4821299db114c0cd81688aa3006407e407f83c2154403f4ceb81120cec2ea80f68cbb11cc278465b8cba196c0084bf987460cd41e3437f86fe0e1c5fc83c699d30ce42368ce709da0e041c283c70b420c5a673c5df0bc216145f2831706fe0f1a672c46d0b6213446284ac792da28dc0c98ac699c710cc2188828944328844ee848d14392ede2668cc894e707ac23b49239496248c0998a7292e307d41564413881e) (ReplayFast.packedGroup 6 0x11245a9443d85fe0eec60c442380962442209c04f127d0fe6038891087e710dc12543e788260afa1dcc4fb055d0c3e219824b899a09fc60b42238046046210dc80300521de45f387c5099a1d04237828709e617742c88c0e8253019c0af40e3983622a2039c4231906162a014c379005201cc25e80e309d60a9c6b440e3805201cc25e80e302520a9c2724129805201cc25e8be708b2031c23f812903c6067c13f84d70022058461b84e5045e0a94671813d88922c3a094c029018e35ac5f48d67054a33b45298a9102ee2c22014c02900e612f427440298052038e4018d6c805301cc25e80c7025208f45d280290546086c4da402980e612f4014845917ce031c094823d174a135c0718b73186e1184232813d0559058626a84d316d104f611e827f044611fc5c7821f07d2110c23b822f08fe0db46718b43168a122456740e3887a35aa014c073097a13a4094813d049604bc03984bd098e133413f80c701362f9c23f84570c8e0044014805502c205445f4819d02da139405b80c105460214048803d06561dcc1b38479075a033416983b105f203ec15b85330a6a15e42c8852b061e137c071801300a2144428d807d00ee2a042438a9e82c3356c6528160827b031c0948073097a2f9c11e813d149a13ac08982a304fe297439781fd075a13341f98c18827b08f40638ba51ab611fc09e8b8f047a031c5d2827f07720a8c4da43b988fe0f9c21e81fd108e10cc0e68ace825301cc25e84e905520a442e78073097a2f9c09480c7174a0ee4230846508b211fc2db8b730246180461b862f07f2134c117462f973611041be83e9171e351a300c47f02be0174018803706da0c943778479156a2c542438b168b9f01cc25e84e9018e356c1dc45b788fe0fac23b8cfa88b3200c30043b997ce35ac22c83b917d227ca1dccca51ad504a603984bd018e0aa45f3847f025213a4232846102d6068408c83b9052104a60638099055204a408181130236004402a840b1aa504a61548129052105863978161109d131e300864502c3033460d412980e612f404c8be70252058427443f3886632a20b0c47f07ce10f40fe88470866073455b4129818e11fc0b08abd002218cc22c865a80e70de403941278862358a01fc127025200fc21442bd81220d9a039c0c7186601cc11e827f057a0fca229c2a114190fce51382a314150af65cb8415044627ac5018a0484470a8c4fc89af040e2792039cc33018e01cc4fa8b97098e35a467e8222846f16dc696422395ce2c241038a5281c70eb406680e280e727d45f3807304460af40638b970352040c20a81a502d611ec1f88011186e048c11b84cb046a35443a0846f15750af66b58459163e2be4652422384460aba117c2cd0a5d088e27189f4827b0f845b34073818e04f403982a7054207bc0f4811304fe29845968b4f172e081c5794073827a2f9c039827f040213341258223045e18dc0a780b7010a173c2ac874c845f08bc15184eb15f22a9c22c8a451aba2cf2117c27f15ea2be40a88b4915a612345a342238496133413f8d3d0546138c1118af1029e33046b280b684470a8c2718af11656081c52f4073827a031c5f3823d00e62934089827f18be116452e82a315b22cf40c18a6680e708f40638ba51ab608f40638ba508fe0f9c117862f00e6119c15e84c719c62d5a039c2ad0436088c11e83f308a601cc008422f818e2e9415184e304fe08ba21ec0c7174a039c4b2422f94be2b4c5958b47030610f209ec0c717ce04f4273822f04fe080431a81ef03d20a940898a4915f6081c570463597ce04f42738301045f09fc5f3813d018e08bc526893d054a2c4422c8634949b18dc20a84e8927b044c31a845916062ae40c18a4c8c6b1cbc42384cd075a11bc664422f84fe2f9c09e8099018e07bc589893d0c6a041c1028011186e01540918237018202dc0af84cb06560214048842d0ee60eb4066822f09b11dce68d8772962713a40638af9157a004408389650c652af602a812302b104f6063847f157a138c09e827f05222c4a5c0c103020e0682528c20714a104f613f813c957b11fc1578d0503de0f9c08a8ced163a294c5488b09086605dc0fe413d89c60ee45d28b07162629441528abd0306356c1f3813d03f90ee604c81ef02c211840b581a10206004402a8123018202dc0af809117020d9c188c3b106f905861888d4706fa103c161811b00ce05845c080c0862308145d48b8e861f0c3c1dc8310986709fc2668c190bba16442ab84dd19460eb43a64af584fe2974553c72f1866213a039c2ad044a08840398ce315ea2cec1298aa680e70ec402b80731a0d32361488c8c9adb32dc3a64d6b90061cba6b4c2a51acf09fc4f74d65810a173a62fc72f03fa0eb46a18c5e9ac7074c4044d618866209a6afcc1518052e061768b809abb081c5334d5b8aee06826acc4cd019a309a6abc1eb055d351e1c8838f046e349c6a34235819a08d26aac03100d5354e0af81230521353e1a08d4e8b9f0eb406684dd045f173c07d422d845e08b41cb4d518d16074c3a04d4f86921b8246bc39f0752235a6a5c32f199d2fa6208811a97cf2f9c5f440bf812202fa5f4c8f1100609fc60c85db0aba13e465c8d4b0e5d105620a8118950b03341d68be892e313e44b84a3595362a140c18a349a9b14d448ec52b1239352e130825b02c6))) (q (q (ReplayFast.packedGroup 6 0x1a1c38e81f310061d4c397875100ce330a397c3bf099a0e9419f8a648c8b2004322425b8aba096a343c8f1117d161e397880108fe1a1c1e18b87005222bc16e85868d0f093423f86868c8b0f0c61886448e5f20043978c31170e1d6c4108d5911691cbe400871d100633cc3a9471d805222f2098c9b7026226f238dc4ff14091c5e1a583cc8e2734742cd46ef805220ba362c4cd182d1a1e27f89f68d0724444db8133137919b60ed8b26884f00a43af4137826e109a115c5a70ace08aa32dc0230829191e1378bdc85bf0b1c19682de8503034c140871288e30cdc163808d08e1191601488be88e309ec2388c7a8c6b00f45d645cf865a316229ac0cd0d4d0b7616e88d5086e20c216ec4330862209201ac0c7006a2dca119c4310752164416e8385180508ae1338b6a805308cc0628029100234d4119822b076a0f441958c1f119214d41b0835b116221544614535900234d40148233045613341da8c1f11920f4419586d70c6a173c4618353116210c429a4635850e21fa318c4311ac11746216824a8b9713dc0d8422b900208aa26ec4cd1a4a16445e4422b805208cc2e5822b09b9172e26180c5118d137660c85dd0b22133426e83830ff11696060837706cd086e0f6821a858b0b241ab82c48923293c2e88d0c8667166417c43039a3a170a119c02904660ccc18143bb810e0eea244c4cd04e634ca1ddc0890e790cce4008332870f13346274333900613341c3875501120ccc1dd875709220f041cf82b9091216da1ddc803070e1d541998089099a0eec248c75116de1d6c2d28c0c87770ebc1c3809b05a6348a1c3c803070e30ac3a8438790060e1c3ad84310692133460185cb0b7631fc39b438796de13dc1ac875118820d0c3ab82b907ce2d42181c029046618c44018303070e1a1c266827307761a0c5b7868d06623034046867e877709cc266868707761a342368c510b610eee34382ff09221a241b783c10775124627b8cd6870f2e1c40184910c6a1d842668273066211b427985df0b0a17241c387fa8c6b200c24886338862161e1d4824a892330c43ba8c31170e1d9413984cd065a161c3a1430390060c0c248868d15de19fa248c4f706b20f5c1c684cd08b60214192430384ce200c319835b170e131465983030922293c12585e315c6159c68687290e720a340f281d1159912465c384c51966131a181c26719660d043b1836f0782293c12583bb0bc610cc24883030ace0a5c38b8459051a2b2a319cc31170e1d94262877b05720f046598a4f1886176a318c0290466200c3408b8718621d443ad8431068218c43aa84c506b6134c3ab463198621d6c5c387510c5f0d0442a460187660d4c1eb45cf8692022460645bf839e2a72186c3330619134e15c84d28b6f0d0c17f8c688b4b0a1c39b421d843a0e5a2ccc2b5174d15f627b8cb8815f148c05745359ac621fa0e4c2870391146e218804b099a16fa288c2870d8913862e18c0285bb16442ba84e118520b72269ca0f0b4a284a262c35b172511060b78a5a88570bfc69040ff81fe00b4215437786ee004207cc1cf01f110f60f681a487770eec5274233900208ca1bbcc370246015404882cf008508ce014823281f70cc404680fb188a1ff211cc4e709ca13145b4423783ca0682119c8030eb108ae133827b110100d661b822e805300a45ec8034827b0f8c1f58440824b108422040e381ae349c697859916f501ce1f582b507e2342a01ac029018a00d4266827f183217742ab8c9d194622a2034c291055500d601a8029047e035c155826300d201cc47880e304722df2071cce308922c72039c029006a01a411f80c3055e07ac0898b0914a608341038b21172e2b9a034c23f055e07c40f78c8711e20db46a78b18806b00a401a823f048613e44788237086603141258383073e038a01ac029006a01a409282a509f208dc13f813d047201ca09ec8f1086604f2034c125054a00a427c88f103de09fc1bb806900e708ac5be40358052049415280d7046613e4478843d09a62df401a827f00e5134e2248ce304fe2c3a21ec1ef190e09fc1bbc36d1a9e2c3211bc81b01a60dda092c23700520aa413181250473016c039c2390cda0e7c03941258052049406284f911e2235c671824a86ef306c40d423785520a4427c81250052035c5be88f119c6031446b824a8457133406a82390cda0e7c64d412585520a4401480c3018a13e44788c8711ae04940228059047208da092cc8701ae0aa4078822b0c62351c09283e301ea17bc568844106da0d245094239898619b2115cb8f04560fa45c242378cda0f041bb8d1f0b1634ec4424233847208cc2698b8e8437019466140298052086c21e880309f630141d9847f0a2208dc5718568846f13ec1ea832b180a0ecc20684d507720aac0e382630a361ce4394846f099a08da28dc4310a3614d41e082b90afa2024391453590121cfa28dc8090cfd144660283b30732135c26fcae30495135e20681ef0771135620681e3055d131e218824a882f009c20b4459804a0b0221ec43d1006301427d83b307ce13543bd8765057211640f187310e86059c26344d589f60f5425684e6898f058c552443d9006301427d83b9055a0e641d9840d04c60f9c21e877b08b21d9221ecc91098e0fcc3b1843d0ec1131e38e871b087b0dbc1e0843c8913310c2c044598e3e) (ReplayFast.packedGroup 6 0x22b2416c029115913d613e847309e90c861908478889f0ff44214101883a113c0dd81008eaf133427946f5899a24f2379c27108e61334655464788de1dd432340dd81ba0f22378c27d0f311b9e57782328daf07440ef86ca8dab07fc3e446cf8052233a359c69900521b522e5c949013a24122b8c6190c2e004221ac4350dc9142e3d7827710e9134e2668d24860711bc23988668467211c0ebc84b0466075c2b88722846721040eb87231092212c26986b3069208cc66b8c8b108a20fc218804b05c508ce27d830283af212c11981d70d6508ce2e584d283af172c0eb883d10922f64393826d046620b441f423383be08cc422839f0862142a0ebc849076a212c60281d7190e20fc06b83b5048203c402285cb109208cc4228d1f10811b261da8d188d7b1af46508c4b14fd1af651b8a5902ea28c234fc20d147d1a2610484208aa3291c1058ade8a7b05345cc415581d60552090c015024214f407e4155803a05540588d548083010401f44038806064c2a8455d8afe2f2c45485c884af13343ab42138dea1a7c401868904fe1b2437a869f0426257436b823f196e1b3a109c95d0dae2f6437886f5074a1b9c1df821309f21bcc2668c8e8427257436b82af12ba1b5c5ec86f10dce0efc34f86f5074a133469f8c850bb60d142ae86f303d634c435e41ab8bb617742f1855d0aae159c12b81ab042527e623982ff19ce19724aec9f90b4e159c4ae8b6a93f3280c4fc86f107920e9437a4a0393f21bc41df86e693f31a7c1e186e700521bd23bac7750ac106ae0d582968e9f07443a749f3876a0f424f5c3a51812293a4f2c0d500b62df24dac3a5099a10c46a184d8904320844b7c7fd0b35257e1c4856292bb09c436448c384fa1b12259c32f199e230c2cd4305860a0b5c15842e989660ba42244041844e01024acc4a717651486050894885e3337c519819502fe2562047c2f1089101e603c8baf011e14842a54101823e001408049378756302a486c0c100c2015c00843f98136012c1fc47ff89fa3242223c58b06e9110e2cd8bcb17b5096626880d304c207fc12c437f86e20ae422c890c84df13dc648408d811a09bc07b837f0ffd102e139875b039e1e121f6c33118190cce49882d916690be61988d1a8437086c03280c5081a2df44ae840d01aa02645bd421b8186111c4ae80c500ca0edc10d833319f22e9c17c433392ba01941db86370b3224da10dc21b0816101431b42cb877e24f210dc065076e0314656821b05960fb417c421b80ca0edc0628cad12ba086c221833292bb07a45c0495b820604141218158927b0e9464a40bf86ae02fa49bc5a90232102c17c482f974a06940894757874a10c41e28bb909b1174e0158013013a01420a2cbf500462e9408c81450349060e0c1875686070c0c2e98844860724dc393882d060620fa416c72708fe2e1c615882e860713341818c0283af1c9c23f81fd03ee075c219882d13b230ac2244937899a0e5442345d38466174c42342339726335c23f84fb0e4e08cc41f836106a620be35981f9105d08ce66b84fb04661c9a46bc1df0a1508ce5c9832b075e08cc2ee8a4e88432b945288b0687db0fb41f58b7b01aa10820c3c713030b0e941e64183830e235c0c1818512f9235e0c3896f031e2b1a0c3c1910326061c4b6475791ae1d5c4ad8195158d1d5e0c5875691af28ec4af818914b123261df83470795230e1df8c5c916b09c464048b185260fca18ec31d11530e14276489f847e2fba427c47304e2073c67b431f98a20c7a421c2d9056120b641688488ae30eb4420884f0d66307c5b784f7075e20fc64888450572012c42182df0ae215fc2db8798909f30c442584d3908221245c3883f068210c4269835b10aa210a269c83f10822e4c2698844905f077c416c84308f211b44ee45d38f3208ae416872704560e941e483bf1081151613383a50a8a308c2e68b91015a174a416c82d10061c8a416c0c5108a2f645a5884690432ff41e645d58baa308a40fccdd0491127e1d288d686eb0e741ba4407893e101a404c3a717e50c6613f8089067634041bf83188ffb2f2c5c88bbc8ef311b43bacbcb09e11dce139856117ae2f2c5ba4761834a2e940d0475b97962e441438b7518e51d5e0c6895c8eab002c064410f8816043a06fcbf101bd1d3657c8cd909d11cfe358804b1059165625e859481cb149c072473d850e11bc27887398bc21a9e5dd8c22850b033414284d10d4d1cbe143865c8e3b003c15a80930649192e04e89368b9b03342e6464986a20f322c6c3e307ea1322179c43f05e50c6629b8b910b0a166c66883188b0f021c638425b84b6176a1f9c58710020fcc2c683a90c9222f41da8c3107a222fc1ad84cd117211b46108c668b1b0fcc400858d170e00a4457464987e600a20e6c1cd10110fce400872f07e61c7444f8c6511750fce39783c30b1a161c400871d0c96192445d83f3103e030c2e3833506ee22e21f9c3a507e51c761d283bf0786163419f8a7c8b1b200438e858d0e71137644f84dd1175163639783a510021cf42c688ba8e7b1cbc1df858700ca0edc1d2880101860b142668c9d11860cbc532473990021cbc4588801099a34942e18bcb18f221e2397c0c50b0d1a1e2198be28c8b0d0423682ff058e311a2c3c5871002200c3a984cd00520efc1a283a514c9161e2c388010c8a)) (q (ReplayFast.packedGroup 6 0x17c4096867703be09a405740e181c219d45b78a2d0cee17c412e81df0c56099c044856481c30314304825d04d20382046c387025a023419b83350ade19d432c83a307ea1c5a2b7c387011a0cdc2b7812d066a0e9419c871307990cd632b86770ce60cd40c3456f866e023409e8ad107e20fac339812d08ea13fc2368b5487eb166c5e583f4866f0f0c04683370c4e19dc0148662866f0e1c09683370cb20fd42ef85850b62199219bc12d0ade186c19b88550c3915be1f8808d07d611d409e856f025a10c42368a1c8adf0f0c0148652811b0e1c046856f186213dc2b881b1078617f430480290be515c6096880101e70b1c33285f10c560cb4079456f870e200432c408d870e04b404686590caa0e9452785e117ca352c329408d8a5a15bc09683bf05fe0cd41c385710c560234320457187461c4c6a5456f825a14b419a8387030e1992296c6610cea00a431242f580d60bd21c3c3870bd619441f986188a37133427a43878ca204b4005800f070e15c2179c2b3056a0ecc1af82f281e70334079450d865e13861df8c848897108434f855087eb09a4617438b97120b7a096c12d0c9a2004335412d825a199c1c5866b099a314c30f412d87ea2e3c33583eb001e0dc4261858d0896190c0ff8ae5081a18b40968a6f023a18ea225c3f5171e0dc4005844b047e0322225c3710b1a19ac26184e10c3e13ec22544e1801613ac2108be909aa2e92225cb4b0cd10bc667f82f0871703142ff432788d20c9a19ecc19179a2d72190c84912a50c7e04f88fa862730645e68cd284d70e6c64241d788da1572070c3a71059034e5ba80e081a3177c2c285ce815f1de43c24097815e15bc04b8c3101a61eac3cd87a9099e1e84068856f07aa0d6c32287a281a313ec068872681a7034c2b782d310ca075c39384fb19ae21bc15c84591421075e4288c3110e609ac32381d681a730c42b783c307e613ec5ec8cb519ae0c4c06984cf063e1cc439686450e550c7e2678c2713ee10340fe40d1899e300c2e18bcb116a1e6204bc0af012e0ed460f856f01a21b0434986b5099a138435f40d1878603443cd8851062700a442640d1876a307c5ec87270ade0b4c5af87ab0f5224141d4826d11ad025e0578313064215bc16983ab0096025c3d5879b01a230ec29684cf0a1a241427b826f11f20e2c3d1409786420cf418f826f012e1aec4c9431f86420c7c2b7433d8ade13dc18f432187861ae218fc31f0f92146c428431f819a175c19e40f9819a03e2181c46d187d08961128396815f02bc1e1823306060c7c6188b870e6621cc5ec86c9036227cc237872703ee112c5c5835b03a211e456b431f86060c7c27b81b10e650c7e18183c304661ccc5ec89f303f20cac3608873127211bc3d5808706410c0e181872717b20c4e42c86fc86070f0c119831f09ee18041818aef0e610c0e14981f9099a0f0c11989f3065615bc35b82d307521afc0e783030626217c062853910d90c0e181847910ce2aec3798241171518061388293170e15bc1f983a90dfa1b244f981fd17160cac1ad81cd0de6219a18fc3c3046606c418f8c310ade0f54398832b0d6d0c7e0d883c3046609c4149867d039e0c7c39881f908de2b7423c86e70c021ca2373c34f0d6d0c7e0d884cd16de1ca4137872d0e56022c18f40af8e720f0c119856f0dce1d3c36081cf015e0cac1a783d509ee21ca3a7c6e70f560f0c11982711862191c43946e78ade0f0c119827105261d3c1f98c310f5211bc373474f878608cc577874f0eae14c434947578816073c3d484f713bd1d3e2668293078608cc0e381f9164e09bc349884f0f451ce61e18739046502be3d586c1010e1d6c02580ae8e731c9c27d827d0e9e1eac39c8bdb09e221cc3ff88568e9f335c40184cd0f4a134c60a8c788dcf13346af87568d6f09c43a744e18bae1382293c1d9053d0f4e1da84fd07a50cf6293893685371ff414d431d867a09cc18e8c5a8adf1e7c393856f10ba2bac2b783c30dce216c3cf872718621adc0e782328dcf15bc3cf872707861b9c42e456f92ba0ecc3cf83c3170e322c61583d10e4e15bc37388688adf1c9c35c81df08fe08cc54181f90ade277235cc6b90d8200a4349495d8f3e2dbc5c383b307a20cac61583c310ce1afc393823303f20c0c04581cf06411e7e3cf83b3180921661e1872b00521cca3cfc79f0786217401488588adf0c4c181444785fe15bc22349478112033461a893692731b040e98872920b1ea43d584310f3d22b64f08c1313d9113e00b844e825307bc09448a5803a032210bc4d101a631bc10b42e386560b8a431c2b9127116d608a85b509d5217e431835910bd0e2e163838a90eb335c2064321930e277419089d68303115c0a5417f82da2dc20a5c181129a251c0bf8954803f007c0a548538042214a425c84b134e063c4e1484b82fa05e44d64849939205f44ff41818302272c0be8a00830306540c089c2908f211c424818902e6270a424c94d02e2251a423c9bf129205f44e94537937e276c0bf89d285830314160431d8a76178c29b8585011211b418e48458b0e2db45ff45338a6603da2abc4f91971148e3ad852318e90c7e23982c705fe0c7a10cc5570431210e1de89ea90832fe4239859b179613b241fc4fb07a920b65e2895f05311f2641687c8907b0efc19789f8905b229441683c311e2) (q (ReplayFast.packedGroup 6 0x3f2158c309056109d600b8302835709d40d5431f85a60dfa076c2d307f1038e13885be81a303b407140a39202172c051831e815f11cc06880ae84e711cc139432d85fe0cb227ac1df0325131e0248906897301ac1ae825a865b0cb461c44b397a22322139c32f04e632ea1e5cbc505320e241c08562853711cc068865c84e716841e5426d84da09cc3e5419384e60a6a078c1931299014e06a805301e10c6e15c87de84232b7c538821115f50b16198831a80cb0edc03282c4839b10cc0e6449981aa03c2246c48d1425049e1a7812687071ff42cd864907060e043fc4487814e2742189c27d062507ae0f582ac890701c4492447d88862d721d1c47d0fc20e8c10988e5099a116c043888c8747121c5af88a10906238409883f511c623441d184c711c9121e13f876b150a2392242cbcf17f5120e47287e10906200c3b5448397b211f623e88ba81c3332c070447d8fc209cc220c7fd16ed07d609a8918827309fc61740dd874e0372098c1310aaa090c23e8463090607d427c823f088204e2241c47d08c604c42aa824303ea13e408a896088fb13e4273447784f21eb2220ccef18ee02da1cfcbe90b4613aa191c02d083632fa098c1311a8905c651a817108822b220b8ca6902e228f212dc2b5064601aa110c0e709cd05d613f827d0f7105ce29b8175044205cc1cf422182ea2a540c4896882eb062c0c6817512cd04c612d81f509f20abc11e89710442098c0b6847703ea05b40b384f90262336c40a8715150a1e1a23bc23d0b69096e4b881f509f2155c2aa8221047a04e60fe89df137a04c409c8b99143d04c609889de82c7058c13e825b18f10f1e1d283c688a3114424c8baa88eb07fc579447184760aa2230c04b0f1911561a8852516b9114e4788830847708ec0f183e08847335c0d880c887c3108c1f08b9707d10f861f0842393da278445682090cb627d21f4c9ed135627d21f0c023171e0f8408c438d93ca2dea11dc2a70542108c0f181eb03d206c466b881f180a0e341c7839107660f5427284e708c211941b484c907d212e4539823b17420ca2225c27d1551108e21181e3089608fc13e82791015112e211827d03c61c543c38813019a20241df880e88731abc38f4423854e114a20ec6c9076a307c602841d170e0f4412c835b08460fcc3d887bb0c5e1ed2211c89d10ee22246728894852b166c464427b96022adc14a8b0e84b309a412c827504f61efa200c5c11a250ac6200801b056110864eb890f014e254207ec3ff027e03f207fc01301fd1076448887b11621eca1d0cbf70f8a0e6c1d0878088332cb4576825515350fae1f5891a882707fc5e143f581ae227a1f5ca79027e28aa1eec02119f104de0d9813687a703ac452439f82e225f21c3c3dd07be11da1a6c34d06a223521c2c00f01250cee19d8349068a1b8219dc6df06a2234a19cc77505390cde19b855108410cde344844a866b11dc22a8bb082431074090427784e6191a039c00f012601ca0e0c3fb08320aec2c9843880f3070403c425984d2142a119c27704b108ae11582328633099c4104305874a1b12181c401060902fe02b80be80e701cc03542f59a1e01aa179c3a713d10b8e38e806a830b0e9c5ce413d949604ec514412d99aa1a2c3bf83490ed903d651080f5090a121c50d40f593b612044ec40f3944a28642418a2281c3177418140af88e609c42794095865e0efc1c08385078e16842e4408d877e0bfc673855d09da166c1c083c680d701ac315806b012a19dc046812d015e19d45ec84fb1916182432c80cd08e21902057c06b04fe2f541df8664812b01ac096808d015e038430480950cea0e9c6248b910b36352c33240e197b219d406280f50ce217c41de839b063102be035862a812b0234035812d09fa301c1e780f30cb101b6266806c80df09e4642406d874a3502035c0af012a01bc035808d09f200a4036813d0c0501b6005800f01c2301c03686530bfa108c2f6413d80d602bc09684cd189214ec2f184f50c7902be04a806f00d6023409683a5100613e447c84b30bf9025604a806f00d604b4057813d1006180a09ec33912de0612057c8030c09025604684fb00d601bc09683f107d611d451284cd08da314c302406f811a03d405780c500d6023409683f107d6003c04a847517b201bc044863f132102be04683d3018a01ac096827f015e01bc675827f07a60314337866101120bfc6908532815f03d4046406f8bde33c4109406b811a04b4037806b07a61894057832f0c3902be062862107a618941de839f099a321413e861080d717cc1d6806f011a04b4266806b015e30c44b8861d0c4a098c28640af8be60eb42f280af0c4a0cec1e6859b1796146c30840af8bca13e42f980af06f20ee41ea861b0c42187443a804b0c1610dc171406b8be60234096800b07e20fac00781f503d607c42f2806b02d2183c305861108fa01240b18473123d01be313808d05e60de4096800b001e2f6427d85f31916186c09e843100de135c2f2809500da012c481808b0c2101be27d8c8b0c3610c45ec85f30016003c305806f08250bce09686250c4e0e942368c3f0bc22f946a5861c8567098435e408d870e200404640e1970e02be159800b056a003c1d982f306be0bd2046c387015e19d4096808d01c219c45b1859b179609a432e8640815f0e1c0468b6f145a) (ReplayFast.packedGroup 6 0x23e09686850c761a3a037c4b7072d001e2ab800680930efc1de83a2800f07ac024840d047a0de404780070e2232243e5400781ca001c3868047991215ba003c3a5099a01bc64487c90c2a1f0c30983510c92176464b83bf0b3616742cf87c1097a12fc260893d179615e42958311085e13b415b846b0902333406e830b07b6033c0658047000d01be38383bf00dd039633c8c890d2d023e04780e503ae085e2b7827f1562085a0ebc3830f060a143e440e596be1b4a047c08f01ca32dc2b740e5870632dc3e4408f84d609fc26683a5150a04b42708684809307ac072804906f2301441f84fb0766023c2d883e70a12075c230893e83af1a44352869d04262d4c34d404981ca07ac02487f50fe61c343c98433075a230c3dc404981ca092c0f580490f2a1bec23e8786809309e43f387f70e222d842f880490b360e240428bcb03ae13b419387ea84f309e4187c8f10fc909e61a884330c5a1c1c1df86f484971a8434886a50d461a742668af681cb07ac12580e506f2301441f84fb07320ecc04785b104f20c7c18786270e410c7e41a831f10610c3e40184de84f30f9c2ff830f0c0a01363b7877b0eca013421b886281cb092c0f582790ae207ac1258279087203943c0443983d6092c31e827984f210e41c1883a887309e41c1845284f309e41c187830bfa23aa13cc3831006168a125c1eb04f20f0c1bc8c05107e13ec1cc83b3011e16c41f384750872092c01486ea849711d4198824a88eb19ec40186b088731be41f5843884f307ac135841303fe09e4401867a882733cc3764279874a0c3a135c5630ded07fe47886ea83d708fc0f5823f04022f64121826b05420a9c11d81ff0ade05d423a41ff83fe1d2c50641ff874a07fc3e4827908660e0c46187ac83ff07fc65b841308ee2bca305c34509c109ae121823f17b20804135856f03fe031430588f70dee20e40ee89ce8c1715bc2668cb70fc632743f6456f8ade1f1a2b1c5630d4109ae121823f018a09ac3e48641074a09e41a885c710320b2e266860a84f31a5c18786a884d70b2c5af87e70fee1fc42688279068a0efc13542cb8c86133c6328cb70fde1e441d1835108660b2a321cc65042519063e583830da518fe5748a5504162caa037c3a50e0e1c04266834700dd18f6302842a8c770efc036462d96ba182c2cf83891239189e39f89108873084c37686e50662218a18fc439063e20aa0f5c29103d5187e11f881c8c232a8c579460b874a10cc60e86488c0b31240668d4c8c07095c3c6406180c202dc0608357001117b63f987b90bda1fd2300c7f30f8e0fe43dc45ff87d624422f6c46f0bd915c62b887928bfb03342f8c3bf0be10a563ad82948be30d1c5ac45ef8d860a1c34b45a391e21dba06fc3a7019a037c5e3440188022c2222ac46f194d10d627c8d5686631aac21a40498092077422a408d8e6a1d243a384730119075e19881d686470fec2d14273877e09ca099c13b064503b606d80ec81ff04ec07f4121826604821fcc28307f1156e0b68ca48a5309a42ad4163899a058a0c0c18114450d0e014877685fb0eac1e082b90a522e7209cc8c10272232a01bc3ab00960d0c6164033806600dc17e45ed875a130c5db45eb876a318a2f2c82307e61e2a1c0c029074503960668c5300921ff41c080e48baf0f7c66345cf93aa253c053890a8b971acc36e4487920e121c4a5455b84fe156a2e4c27f0e050b861a7843100960b8460145c18f061c3c014876e892309a4248455b84fa1eba2aaca4f182a2d9222fc0d71a2d11762ad870282cb059444143eb87d60124026876687d71b94027868e8453155433c41b7836e0faa113c22704510fae59b892b05b22cba1ecc84b12990b5e16b8908870f11741ec845e85b70b4c1b642d7929a02744c5411f8002047a16ac02d0b7d070e484894d015227f20dec479070e30f45d141b7837a2cc416d8928810706dc04141bd85aa0b5c49641b7837a265c0db8998837b070c0de8a6a8107267453a81b9152502061f58081026a04ec48a408194ae24b40998a788007020400180828b7f004c02845b18362322c03845498a061502080c549020115060d98aa085870b4c16140fd8136024a00ac0150a8203f22d0c2ed1735140624e879c845308a41cb434d8b420d1c1a641378a0204da2d1c48115b5007e208819f003d16862d083451a6d1686375834b0dbd109e21387048b27223c014889a8a9f16bc2a7433386662cea292c46f0a49163647888f6884f109c3b3446188c21c1402686fa8b031c1c1a1870488c3012423045718dde20e22b7c8a3005222aa2b2c2b90f6d158e01486e886371f9c18d87f08abb1b3c45f455b8ea600a43ae45558d1e00a4342455196be1f2229bc7070e160ae4382450584fe09a43eb442b8eda1c340148780862f0bfc2368331062d04e621585db02710c5e28285810bb622a418b453383022802078ca0101e226b20fcc16d03f1149623688928a37008c08940e18fb21f443e680e10fad143664f89ec850313442de855b05010b1623682c48a1711bc236887c89af0a9c502429b84fa0a6a070c4cd01c1022e045832c88030a8c1528ab287f313346408c150d0d02be3f480af0f750dfe3e086c90f190cbe1d7837d08022e6c204815a811b0cbc04641c189020702068c0eb01a107ae27c81ea86070de426b40fd802a))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc152872302ce27440d789c081f732dc39940f781a6039407b40d381ca023402b80c500d21bf41d380fb0792166c2cf8bcb0a5601a40468057018a1bf41d380d281f701a41df87a081cb09fc37840dd81ba039413f860c81cb02140468057018e01a413f80e481db31f437e40dd810a023402b80c7018a01a406e80ed0bee1c8c62b872d04e61caa076c0ed01ef2fac03440ed811a015c063808500d20396307879918ae1e8c13987a081bb023402b80c500d217d45f5860c819f0efc06e40cb874a344205fc4cd181d025e1cd83bd090a0f22046c097011a1eaa04bcb4b00d10236266839500d3025c43887a700522182030cb6d01ed015e02b809710d5015e3d2804f809231b2026c04d0322063c4aa404d928a06544d940478b2a0fa201ec84b19c20f62003c03d02620234034803d03d2001c027809905522e041318047017e24340308357002230dc0648057045e0514265823102c213bc0af84e90bba10b425e859109b601343fa408d807a001c27d8d04809f2f640274069878600f40f4800701320aa45c08263009e0a4403480bf121a01842cc83570022032461b852f00ae132c05b8085011a14d43f587f707da1f9a05fcb81028a33140608bf506ce04441bb408d800e00f40f482a904c62e040308599019230dc2978305046210b4094814480d300f40f4800701320aa41e1804f04c62e0403880690ee21d141df8bdb107a17843bb8be518020f141d08767017e2dca034c3c3000e00f40f4804f05520a440388263099a0e9404680690c161c1a034c007007a07a4027807117020264065814500d2331406385a48197001c01e81e905522e0403080c9006a051411885d1025102361b884c30b8e03244da834500c21d7a038c5a30f0501a63198762809f00f40f48b81000e02645bd821b17be02dc15e80c0809b226c3c088f711d223b406680fa807b013c00380ed007a01343fa83b909f6322c0f1823b00e20fac492404d97b21fd201ec0ed00d2001c21a803d03d60ee4602883f17b213ec1bc8c8b03c608ec1c7839105d201c422c84c7009900f600380cb009e01a4076803d000e10d4386808d0f7205d426681d308de049c64087db0bba164406780e504761c341d685ed0fda2aec5db8401076211e410482c9045a2aaa067c3ad1009023601e870d019e0eb400384350c0100f65ec803d0f7205d409387e30fb60d2464381cd0f2500f6003808d01ca2f6413186230c4a1ee4093803d16f502365ec87c7011a1ee2076c069009e001c21a80ed0f7a1fdc221835116ba085438880c50fe103b61e18007086a0c3c08e82cb01ca098c076833d0dfd03b62668c810bc22f945ae80ec823b0d4426683a5018a012408e80e504c6321208ec351099a10cc49e40ed899a0e9437f8707077e0472067c29101c901a6067804f00d1033e0278007086a1a943518695074a2f6c2f08be518021a72034c007086a1a9435086a30d2a13ec03482630555013e0038435009e033c09681d7030a23dc1dc8bd909f6322c0f1878301da23720c2c845019d04b61c1889d052a23aa067c04f000e10d436586f908de2f6c2ef85e10b762f9406786f7077220fc27d8c8b038e078c11d832b06621252067c007086a1be4365873d0d1e03140c2404f800e10d4039804f025a13340ff80cf042e314c3a14217811e04b2067c007086a01cc027812d03fe133410b80cf18a61d0210bc007086a01cc027812d03fe1334143806918a610aa0ffc029000e10d45ec827f03d6223c5ec8029000e049c469865f071904b60278029000e10d436386eb009e0a1c034826a809f001c21a804f03fe0e0c096808f899a023a0ffc4cd000e10d40628383011e2d2c44c408f810e116a027c007086a13340278c530786023c33f404f8786013c003843500e6031410981ff077a13341d2821714ca0d143634217877a13341d283c3050e11bc6408ca70bba0d2c2c882170676321c4f285e716f5085e1d2843318a9075e44d8bd909f60de4645874509aa03b4444412d90061d0a067c007019710d427d83791916033c26a81d680d320fc27d832b039a033a027c007009e13ec034404f809e04b410b404f825a013c5af80ca825b001c21a812d07860ee427d8c8b0052078c22482dd163904b665b856f000e10d465b87c90706013e0038435025a0f0c5ec84fb06f2322c027412d800e10d40ff82230da61b2c148812c830b1bb40c28212844732dc26686d10d860e9423785ef09e617845f28c010d99013e027822883ff07fc37c4219876a01645bd41eb91e2239a0ebc4330ad1013e26a8449000e013c58e86e50d561b8a0c2c345042904b614080e4823b0d4422a40e5800e11c2027c007019e13540278482819f001c11d82ae8197229c14a887680b3016424c408d823a16f414183f90432177201ec9e50fb5001e00380e5047a3234072823d000e10340638303048607a45c08131008e0234271803d0c6d02362748047018e2e042bb81a1007b053c05b803d0181011e023842a807b0cac042803d011a32243e187ad0c761f2a046c0cd019d00f619580850196004462b8039007a0d9c29784cb16b602343b8878307da1dda046cb5b074a321404683bf0ab21c1a072c00703d2039427284e70cb6356a072c00701ca138c32d863681cb001c0f484e908ca088c6ad40cf986a0612065cd090be5) (ReplayFast.packedGroup 6 0x32c43b88769099a0224030873a82b313dc1e78c070786056434d86df00521b920acc4f7180e056466b821282b313dc603815902f214c417e86ec82f313dc0ac8c070d3a2efc3524159980e06c41e1822881df060c0ac4061850e11cc03084f2814b2dfc1dd86fe813f027c05289410156261a052c0a50a41010602080ef049904ce07480ef0851048e25d8b8e813f275c4a8809f131d03de07b83a2823b0e9c2ea408387fa0b640994071954a26140bc8a6280cb01c41e185c0808f048c0418551023a08fc5ec804700ca0f84643836d069a27c2091c123023b068c093811d0fae31b41df88be834704741e1855d0fad047608e85050881014e029806a80af08dc02b41a19a2a015a089c11300ad067e5fa8056800f001c02b416d82da14020cec16d0441066e19a805681cf05b4073419982da16d20c8c16d0a79063e3b08056831715f402b410d821a015a0c2c16d084905ee517805682ef05b45ca4173833e015a088c11100ad05c60ce805682df066402b41698336015a0b3c16d03ed05860f6805682bf079c02b41598352015a0a2c46500ad04c60d08056825b05b40b3412983ca015a057c065015e1b6c37c8a4f0bba164409480c509a6084a094c6db149e17845dd868d17c21a8a057c12700ca2e1c05788cf11ba23ac3fb85730f0627cc062835b11ea23bc1b783c1088d02be1f98b870fba1f5c3f284cd02521fbc26280ae825313343f28b870a721f72032c065024f16344734123800e352402b4083823a1f5c04184fb0fe5020e1e18082823b04743fb87bb04e20a4c146825d153a2bec0e582410f2904763dd87c909a21b5463c825d0355046e0b6874c81e305b407841179292062c4aa4115800e146a080c5af0201002e00582188227002c11c410f8016331201ac00b0069043600581608213002c61b408d80162dca008c00b00210196003805709f613942738af901ce00f2023c065008e090c0f7830080cb011c12181ef00c6001c032895b024601aa023c0070186044c5ec80c50212023441b8839008e0424046800700ae08fc30f820113c5042608480c5011a2f6408683f51032304440d410d97b204340628131011a001c02b810f106a20cc413863110220d2c0e4410f97b20234098845317b20234062849f021a043c414880d077a11bc14384cd194e0d14412410f97b202342b884c3077a095a086c109018a04c4046810d0f221e543c98789077a130c1fa8602821b04240628131011a2e1c1bf87910f2a17143c7410997b2043404681090f250436046810917b21bba084c4cf072a02340038057018a08cc3c8408d811a042426b8109025e001c02b851b021a291a084c00704c2015a046c08d0133001c0b3408d825e001c046809881ef1fb401488f281e3059c04640ed85a61112026c04d01e1024e16c80fe81070c3c3fb404988c6015a006c08300920032043c25d04d20f2a041c083100218a2041c26701061dcc083810305320a7412f81c70346015a041c08300920f0c12e871a8107012407b800d81da185c146800d07e6193a006c6390c2e041c0818105021200342f48093010e020c4ca8207133503de07280ed038e03dc54e862881ef03940e385cd01ed03ee12e819281ef03dc30380290bf503de1fb810307ca04244d480c5099103b6024826904fa18e2072c10702062e0404cc96500ad012604c8107020603940e382a505420122072c00700ae041c08182b302e2040c08482a301ed02660038057020e040c0848261013203940768a4102f62a2420c82a701ef138c19b40ed81ca001c02b826104aa2bec1538b2c81cb001c02b8261020e042454682a708310266003805704c2041c0818109056602645438a3104162a6427182ac8133041c081809904aa28e40b78a548133040c0848aac811b045406e4073972e13a2035c00b16f501960af810f02b10126003805714a610040bb8a90801f13e4681400b8016003c024800719ea01ac098806480d70f8c0058049000e046c0078cf500ae0fc423382f0809301cc02480c500d617e4401861880e72004035c04900e619d40358651018a18242b9862a80e701240628609074e18ac13f87fd0d4e166c2f083cd09e20cac234825a80d70de4024c06b00920234039835905c501ce0248072811b023404c862b0c32188442186248133013c296408d8092002c007800719ea019600383f107c6019407b846680cb001c00583e301ba039407681168093002c1f883e30092001c098809908ce103408b80e4809301ac005875500ca02340d8852d009231b4024862b0c32187430d849f04d23092046c08d05ea13fa046c3f1097205ac24d84a3087a023207bc06b056a0b8c1c28329093a1294003808d80ae002c1f1808c81db07c403940e587e205a403440dd82e6069402b40d3935e05dc4e2408d82360aca034c1a705e2015e069808d00ae03140728733019a0374360806905e62192072c08d00ae031406980dd01ca1c9c298867d081608aa072c0e5011a015c06380c501a603b4106880301ee13e41cf89b681ef01a406980dd0cfa0e0c39840ed899a01a41d2808d00ae0314069823518d603b46a140e581a61434143822a81bb034c072808d00ae031407b80dd023a03ec392411d8e6601a41f98305047a07f409884330e6103760468057018a03dc06980e501ba27dc4c489ef0e66)) (q (ReplayFast.packedGroup 6 0x3c40cf40a3816e028c00341ed925e2ccc16c8b3883d7246c53b82d914f106de17b81b7001507a61b1800a83cf2e4c20b407f931a02744a7400780fe200400341e59856002a0d7c2c9001502be1d9800a80ff1a940f281af00fe02bc13b86ca83cb1bdc20986a4815f0f0c05740c396de002a01ec03d0185001e01e800683c700f42e441e1807a142a0b2c03d02c9077601e852883b700f422e41d7807a14120eac03d0c9d074e01e81fa839b00f445c41cb807a1f3a0e4c03d118106c601e88bc835f00f436e41ad807a23120d5c03d10f906a601e87d0834b00f446341a1807a232a0cdc03d0ea5064e01e875c831b00f43ac418b807a09320c4c03d09fd060e01e828c82ff00f443d4179807a21fa0b3c03d1101058e01e873682af00f43ec4149807a1f520a2c03d0fad04f601e87d2827300f43d74133807a1c0a098c03d119d049e01e88cc824b00f4124400f801e255a091c17f02f1048617b800a823f31840054041807a220a005c03d024e047c0928121013630c4057800b09220102005c7df007a049c08f800b02461d9a092c131024204cc093811f00c202bc0928aea8267049c08f812100c22372098c1210262077c400825d03261f7a098c12110021b92093c1211002049c09187de824f04844008767024220040938b4b018a2362093c12110021f7a092c1cf110d01e601e806100f1048e2b98121807a048408f88b7115e0efc1898878824300f43e6800b0ea2200c45b411f8fb600f408f86e1116622c446d411f91b600f44598a4f0bc22eec3ed85871109046e01e81f8822f24a418488fc822b00f40b3410f807a2074400881681eb00f412240eb997a0c8a074c03d0511038625184788143106c29f8503023e2f0203fc18302c501e6005806480032ebc2a5851f00ea0c54050807d000201e2002c1b300fe078400285490aa5035e49180d703ea244a06bc13f027903461a48347024d030e0ab817281130e3c1c94087807a002a040c0811402276c0c48954810302040ca81168103274c0c6894c80af0e1c2d9800280a708140b540418082067c011804101ca2e1c005801100a6037402b80b70076020421180c909c60cba040c04100a6022202bc04101ca014c087808880a7026c5c38041033e05c40b5847b0786139c27b85d701ea02ba020c00b025209341f0400b80a6031403780c3001613a41f7816b01ba01a40948414801715dc029806f170e002c07483b5183e051409281b109c6030c1e180c513e60d6c023804102e603445d286c9051e11e420e8201035a015c0e8813901c1015e55f8209155d0106029806f001a01ac00580eb076a307c4f9835b008e04c402b80b3048e0454146819b0082083c04085e50896097452a892714ea2ca459283ff02410206040891704ba142a037c11b02f1014e037805300e7046c2ad406f80160ed460f89f300de030c074800d00220694112828a80df021c12c80d7001a0ed460f89f302460314037805300e626a41f781a080df021c00683b5183e27cc011806b034a01bc068c02300162e94120825880df0ed400580c501d201bc274408780160ed460f89f3010e040c01180c501d201ac09981a501a201be0378b4081a3002c0628053076a307c02383c301a209041008149031503460118053076a307c02383c3174a0344039818b957e2abc1048ad28267014c00580c507a6173c00340d181a204ca043c053010e03ba0a4c1df03a2084c0a486d700521b1a0a4c69d0d2e32643524139829204e4462414980521372099c1df03161ac2043c00d076a307c4f9808701ae048e08680c3035201aa043c1b109c60804099405380160ed460f81b113e6048c271800d00a605cc03580c301d206941cb8087021a0a2c12c81338c7e04cc52f8209148504ce106820715e1048e0d889f31706002c062814900d201660b583ef09d1014e1da8c1f03f1002e006806b076a00340058053036227cc02c8b82801706c400584e3076a01ac07780590cb503460ed81dd000d002e0058201024603442f5400b866e030c274800b17490456099811483530e5c0d2c2cf0b320da2003c1a50426031400341a583520692003c0070db906a61e185ca800f001c34c85111509069636c83bd0db231b434c417d89ee13aa0b1c3c300c2172a0acc9930142255a08ac2d11a5501ee16c85ab0b5a15ac28a844f00f60b52007c17d1399001e0b186810cf2001c0d284f904fe003c0ac8961054219fc0ce8cae801f13e40078115034f06744b541a580ca08a433c868f074a09fc60c85e117ca300434241638d1e001c12f81630cfd001e347800710021a020abc14d02cd02660ab8958807b001c0ac80990079068e00e801083171ab40148690830713f400383d50306139c2568846830713f40ce800682f300f4073804c81e303c42ad4089905e0222041c0170105056608d8006811325940984087843e324a038c58f0716163c2bd858b0afe0ae41e0830d013a0cb2030c06109ee0f3c0d88071010e1c12038c4f719ae018427b81b102b20f3c03885810e0e0f9c29b8b5106b21c2414d86fe80e301840ac84f7079e012c66b83e70316139c27281d5097a022449d8ad501ce007c0384089863613342aa40618ae613dc1e781b10112324403040898786109a030c4f719ae13dc1e781b107860f9c03083810ef9018627b81b102b2) (ReplayFast.packedGroup 6 0xc401280690112003a018c03f00d200b404e8025018205a40448a050126020403f8027007605740c180fd006a18d425d8030807700ec082808c807f009c0cf402d804a0124078402580d2020c0758081011201fc012803f017600b201fc03f031227da01fc227007d009601380690112024c04c80bb004a035c0268d39018a062a012c37b09d2009c03480890126026405980bb004a02040b48d39018a0034008804301b208045ad810f01ea03a403b82108133056c011406980d2103c16180c7014d01a601282c307be009c0b5806880fb0154003407780ee2a3a00bc017008d01de129825115c101d625a804680cb016c023405d808e03441a8825d036100d63088251049e2a2a018c05d040500b60da80a2803f09bc023401989ee044a00ac0d500c9004e01280c8801f07740c180348003014c00089df001e02ac4ab400f8002000e0728007006202f2000c09f002e0004488800312ae02e40098ced139a003c03b80bb02e601f44db851d0a3200542898a1f080a051c4de8683020200b42df8a25083e03b2001c053013e005c0238a230916287c0008911140a255c0ca83070176000c28e856d04ea2844012837b0812289c08c820d136d000604f8017008e281402980b112ae00040798a230916065450f80bb037900064ab80b1132601d400f89b7034e00640b4807d139a14740008a25025626f40dc80a1143e107c04c89f6813f014c4ab8159015224440aa89f680cf019c003405380a6271c4fe82510306281a029c09f020e26c44fe820700a6279a083c06f02de05c44eb8123142a008c0a9811a813f011c4a889fd013e275c6768a15032a05bc0af89b1020e285c50c84b11426045420185430a0e0aea08aca13136226ec09f8115121d041e2518a18813f071c0838123013e00c601881a282471084003411b891e123208bc0af07a104565da816a81cf039c023411381a60f52081c0af02050436025802e821703ac023406580ca0e5a084c15f008d040e03183d081ff06bc192409b81360b6a078c09b06d5030604d81d2800f030400340b98172001a05ec0bd000d020e041800681d707a4003406780ce001a073c35d000d03861ad8006816702cc00340d386ca001a05ac0b5000d017e02f8006817704a4003405580aa001a048c091000d02c60588006802f005c0034071873a01c2007c00f1409028609a80a0816f01bc0bd40ad82fa01260378048814f0b4c15f400b85f6002a04ec3550015024e176800a81130bbc005408386ae002a040c2e50015019e033800a80ff0bac005407b8762002a032c2cd0015011e023807b00ca075c03f8c230a76178c60c813080ff011c032857300f7051440087f6800b04bc50289ed029e050c0a8800480c7002c1b0800680b70d7c005405180c6001a01ac9830c962692013c02700de014409284171736040c1bd84e9021a00d201cc1db075a2eda013c0270b422e6c20b810300de16a421f843b0226079c0c44027804e0dec272402786f62e6c02d8021004e0224274806f009206241b08487000d009e0108027082e2e6c01c83b10206166417d40738176001a01cc417004e040c5cd82e50a5e01cc01c801080e7016c01080a280b701bc0b9804c80a3031420b402180a20084160805b001a0042028c0510099017610f821c80a3214c173802107ba01441bd83e9001a01bc092810d021214ba028c02100de105c5cd804d02e605c40c7805d02060232026c37b09d100f603f890a805f0d4c005402b876e002a00dc1570b2e064a00bc161002e12ac0a5812d02c1005e0ee8161033a005c0c181f30332034a00bc0170302007c4b540178036039c4a680171095006e0268017824601cc0158017095a129c0db4017824601cc0408017032206da00bc32b00e6071c085802b08ae006c0cb854d0b7224240538963005a048c4bb8017013602cc4a1808312f6070c16c813b00a2143c2d7802f0925006e0398909014e00ac00d803d024601cc0db84110236026c059899f1342265c2a3816d012626640dd89a2803724240158411014e048c03d80ad036e006c0b689b9013a07140dc8a96813b027407f83208037048c00d40ad8056020e01e807280f700ac208854700e500ae48480a70246020c0398a01036e01ec502801b005625dc53b8b31023604ec01680130016026c1ab80eb01c22cca015c00b0236026c059835700560ac42af8517015a26844cb813b05a902b6158855f0a2e174c09781148057005c4a1897b12c600ac09d80eb01c225fa03dc123010606dc03984a5096a2804053890903de05dc59a8b3b130229ec59f807b0645020e03980b7010601ca053c073173e14cc0398141024604540c284ad036d020e0a681148103046c039401b921227fc16c89fa800b02b42548a01094212d423f80ef0102001400380f11212274c053897b12fe0fec2268136800b11fc04d83631736002c0f581ed0106248447e8929022e006c0024083805a06cc5628083158106ce0d9854f0a81070e4bb808312f5020605684a9096a0202078c91b14da029c4b140ad81e203040788007038602b456180a912d902b605680a712f1070e490892b015623f2078c0f1038507be59d8931027629ea0e1c1c3000d05de091833281e307cc0b081b702ee12ac02640b78962281204fc0bd013e001a011c0b70046196c5d284e8816f))) (q (q (ReplayFast.packedGroup 6 0x4e01d800280230994002400f804e0012005c29d0009001e14b80048003001c0058001002211440074001800e004400780110002002c00d806f09d202ec203400b800e06bc00f800b024200ac03d8012803f006c00880b101fd001e00380028037000c008800700cd002612e8004800f00fc02940058006001404380c503ba001c0d283bf0076032c0d04007800a03140438069000600ec10a80070b362f2c02a4005800600140f18009031a0efc01d80cb0325006600183bf05fe015a004c3c303b5001e0b381790b8e0102002c003000a001c004836f078201fc00c8157035a07941ba87fd0b1500660018005000e00241e0836f00fe200c0d481e5007e016402580e100a50036694800280130684401813c800f000c0028007024e2efc0d24007800600ec0044005801a001c0028b1b0306077401e40058006001c006801919ae01bc5c98025000a138c017804b0306077449988ff061224d200cc003006e0024034400d8006001c00680450042023400c80cf00d1006606d83c31726344c01984bd0996314c0ab803900ea010c01781a8800f000c006808d03060774003832b001201a408180e100ee04e440180408013000c0ee80db077e0474065801b0271001e5c9802d003a01b40278b4c8007000c0e580070032066a003c003000e06c40e580c5074633c40e440078006001c08181c900fa072a003c01f000700c4011804700061db447480c509120e8a001c0870ee2021c03785fb099a001c02f871908b602ec04280030012028a023c0cd17c21fec29d85e300a22242011c02300631ecc013804904e20ce2011c007063203ec1958031038e019a004c0b50011006603c817e800b0df4689800500f5003e041811e801300240114007800e003c00c80870fc6102c447400f800e011c00781870ee1011e06283a304d20202002c0470009020604b800480ff0c5c002407d8c66001203cc73d000901d6170800480e714940024071858a0012036c1e10009019618e800480c71adc0024061908a001202fc66d0009017617c800480b718bc00240599a3e001202bcce9000901565ed800480a32ffc002404f837e0012026c1df000901262378004808711b4002403f8682001201dc345000900de1a48004806b10c4002403186960012013c1d10009007600e8004802f125c0024007800a00440078007002e1f9c448831d0a46043446f4017800a077c59380270009001e0028017000e1514013caef0f65005e00288e908fa2242008c053001f00141a7832b022e0174002834906a206c427a87e2800f1f8c07c888e800b003c0038011006223242cf8591074e005c25e8005004e00446798031800e001400fc1cb00920722008c0050022003c09383ad002e12f463585c3179605d460c4017807e13a2002c00f01b600140c583e0800b005c12e8004802f01bc0848042801f007c026803704ba00ec01b804f018a001c02888c90b4e159c00b8347007e28040378011161212cc57f829f04c600d40188075001e073c13d8b0515fa15940e040518fce30441d1404f818a00ec0038037009e1fc407187b6809f00ec003803707362d8c5e988070b3e07642c880bf0f2e0904136404d803e00dc008804d0fea001c07187b8809b01342058006809b00442c94037802200dc0344049811e05fa01bc037007703140274037800e072c09c83bf068e01b40ab401f8022001c00f818d0266066c14a8162803f00442158007003e0d1c00c401f800e0c6437f80e30e210066383873b011e1dc2008c0870786004403c81da8023007c0038011128e016a008c0190092055c1d6801100760f5a008c01f015e0ebc008401f803e00dc02481a8806f007c01b8049035900de026801f0786001c014803703990136043801f07861c241a187688033012400c403781f2222a00cc065010e007c0038019039607344a3819a8033007c00c83c300e500660328007003216dc04581388033160c2ba859100ca0b1c0438007003204cc1d5804b006e0b7c09e82b7075e0df425e802798d6055a00cc5890b0a177c043872f02c614ec62440178a4e001a008c1cb000e04f41e082b900e20dcc25e804c800f005c003806f007e03bc013825d03ba018a004c05f00aa0042003c017008601bc0048007004e00fc5ad8291024a25cc58580571621002600b80c5007e016406e4007802e039400c8139004601440b1800700c2007c03e80090021001e0bf801702ce0efc62680df0b3601142bf80070146039c0858085065a06aa028c17f018a021c028845f02f2059c5f6802a803301fc00c81b103960a1c0e48a850336031467883a280ff01fc00b810b00cf019c011407f803201fc03483bf067e01b2034c069029101fe00c8127077e01fc073810b035a059404a884080ff075400b806f007e008c03e80ef0222004203bc29b00e706a401481ac80d306c4014812680c700fc500818312ea2c8c02bc30900ad011e23f809a80330064023405d88fe0172002c005008d0186069804680b7030c023404d815a011a024c061008d010e05b8046807f0124023403b89ee011a01ac4af008d00c62508046803b11fc0c4400980120074039402d859e02441924025801e01a402d8047005e009423c81e103060774504402580d2003c031802f01122c6c12e82d6801f01340078069005a02740c4400f9a72) (ReplayFast.packedGroup 3 0x1fc2005c0130f6e171c3de40038006004c01b4003800600a400d800b00e6013c0c180091651002e01980c5112e006c0c18023003e002a011c06f00020094011808280670004062806100aa020c2ed8b79006603da014c42b00070f0c04380030206079401d4023804600245914003878600a4043874500c2021c001803f0eed00ee014803b0eed002e00d87fd0ac2002a01fc0e10001000e14d8002807b01c400140058796001201dc065000900e60318004806f0c6400240298052000a019c375000500c602e8002805f016c001402d949e0012013cc9d0005008e15c800280430efc001401f809a001200dc2670009)) (q (ReplayFast.packedGroup 2 0xbc386800d814a040a005c0010656000c0038711099a00b42ee85df0b2216ec005870d0042032a005c0010656000c003871103ca038401a83a9003e13645c68016800f000c04380070c4603143f6806b0fea0034013802b09960052003c0c50016004400780090026169c2b380068027008400983c7042a) (q (ReplayFast.packedGroup 1 0x1c388800b003a003400081e5065600e437f400d8006001c388802d0bbe1614005801d0e1200f4017800c8017077400180070e22002c38480190062) (ReplayFast.packedGroup 0 0x103ba002400240018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17107 : (runProg 6 (evenMask 217) (s17107,get4 s17107 0) p17107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h63 h64 h70 h78 h80 h87 h90 h93 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have good : Claims4 f s17107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,(R u49 Z2528 49),Z4102⟩,⟨⟨(R Z271 u14 14),(R Z5546 u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1589,Z7570,Z1589,Z1589⟩,Z2841,Z4741⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6732 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1899 45),(R (R Z7736 u28 28) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z3318,(R Z4925 u79 79)⟩,⟨⟨Z1105,(R (R (R Z7008 u64 64) u70 70) u94 94),Z1105,Z1105⟩,(R u43 Z2213 43),Z3682,(R Z5048 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5378,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1391,(R (R Z7392 u16 16) u80 80),Z1391,Z1391⟩,(R u113 Z2603 113),(R Z4232 u79 79)⟩,⟨⟨Z357,(R Z5681 u102 102),Z357,Z357⟩,⟨Z1656,Z7610,Z1656,Z1656⟩,Z2874,(R Z4779 u79 79)⟩,⟨⟨Z960,(R Z6820 u94 94),Z960,Z960⟩,⟨Z2032,(R (R Z7768 u28 28) u64 64),Z2032,Z2032⟩,Z3388,(R Z4949 u124 124)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z7140 u94 94),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,(R u43 Z2246 43),Z3761,(R (R Z5214 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5423 u87 87) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1447,(R Z7435 u94 94),Z1447,Z1447⟩,(R Z2675 u124 124),(R (R Z4412 u87 87) u124 124)⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z5765 u102 102) u124 124),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1779 u102 102),(R Z7653 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u26 Z2961 26),(R Z4810 u124 124)⟩,⟨⟨Z1016,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1016,Z1016⟩,⟨Z2061,(R (R Z7796 u64 64) u94 94),Z2061,Z2061⟩,Z3495,(R Z4974 u87 87)⟩,⟨⟨Z1164,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1164,Z1164⟩,(R u45 Z2334 45),Z3854,(R Z5249 u79 79)⟩⟩,⟨⟨⟨Z180,(R Z5483 u102 102),Z180,Z180⟩,⟨(R u29 (R u26 Z1524 26) 29),(R Z7467 u64 64),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,(R u126 Z2769 126),(R Z4632 u102 102)⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u28 28),(R Z5823 u102 102),(R (R (R Z588 u10 10) u16 16) u28 28),(R (R (R Z588 u10 10) u16 16) u28 28)⟩,⟨Z1862,(R Z7689 u28 28),Z1862,Z1862⟩,(R (R Z3078 u28 28) u64 64),Z4871⟩,⟨⟨Z1041,(R (R Z6945 u64 64) u70 70),Z1041,Z1041⟩,Z2093,Z3614,Z5022⟩,⟨⟨Z1224,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1224,Z1224⟩,(R u113 Z2508 113),Z3885,(R (R Z5286 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5324 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1314 26),(R (R Z7374 u16 16) u80 80),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u113 Z2551 113),(R Z4112 u124 124)⟩,⟨⟨Z309,(R (R Z5556 u87 87) u124 124),Z309,Z309⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z7584,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,Z2850,Z4745⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,(R (R (R Z7740 u28 28) u64 64) u94 94),Z1962,Z1962⟩,Z3335,(R Z4930 u79 79)⟩,⟨⟨Z1109,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1109,Z1109⟩,(R u43 Z2224 43),Z3688,(R Z5196 u79 79)⟩⟩,⟨⟨⟨Z88,Z5385,Z88,Z88⟩,⟨Z1395,(R Z7401 u28 28),Z1395,Z1395⟩,(R u113 Z2616 113),(R (R Z4242 u79 79) u124 124)⟩,⟨⟨Z366,Z5693,Z366,Z366⟩,⟨(R (R Z1672 u80 80) u94 94),Z7630,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z2880,Z4787⟩,⟨⟨(R Z984 u87 87),(R Z6849 u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z7773 u94 94),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,Z3433,Z4957⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R Z7296 u16 16) u80 80),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u43 Z2250 43),Z3774,(R Z5218 u79 79)⟩⟩,⟨⟨⟨Z158,(R Z5427 u87 87),Z158,Z158⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7445 u28 28),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R Z2679 u124 124),(R Z4558 u102 102)⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),Z5775,(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z7659 u64 64) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2996 u90 90) u124 124),(R Z4820 u87 87)⟩,⟨⟨Z1026,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1026,Z1026⟩,⟨Z2065,Z7813,Z2065,Z2065⟩,Z3517,Z4995⟩,⟨⟨Z1205,(R (R Z7327 u16 16) u80 80),Z1205,Z1205⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861,(R Z5254 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z5491 u124 124),Z187,Z187⟩,⟨(R u63 (R u29 Z1576 29) 63),(R Z7488 u64 64),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,Z2787,Z4656⟩,⟨⟨(R u74 Z594 74),(R (R Z5829 u102 102) u124 124),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1869,(R Z7697 u94 94),Z1869,Z1869⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z4878 u102 102)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R Z6967 u70 70),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,(R Z2098 u102 102),Z3620,(R Z5029 u102 102)⟩,⟨⟨Z1241,(R (R Z7351 u16 16) u80 80),Z1241,Z1241⟩,(R u113 Z2512 113),Z4010,(R Z5294 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R Z5334 u87 87),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1371,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1371,Z1371⟩,(R u113 Z2555 113),(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z333,(R (R (R Z5563 u87 87) u102 102) u124 124),Z333,Z333⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R Z7596 u28 28) u64 64),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127)⟩,Z2859,(R Z4768 u79 79)⟩,⟨⟨Z921,(R (R (R Z6778 u16 16) u64 64) u80 80),Z921,Z921⟩,⟨Z1969,(R Z7744 u28 28),Z1969,Z1969⟩,Z3352,(R (R Z4934 u79 79) u124 124)⟩,⟨⟨Z1113,(R (R Z7065 u16 16) u80 80),Z1113,Z1113⟩,(R u107 Z2230 107),Z3724,(R Z5202 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5393 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,(R Z7414 u94 94),Z1404,Z1404⟩,Z2645,(R Z4316 u87 87)⟩,⟨⟨Z385,Z5755,Z385,Z385⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7642 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2884,(R Z4796 u124 124)⟩,⟨⟨Z990,(R (R Z6855 u64 64) u94 94),Z990,Z990⟩,⟨Z2052,(R Z7777 u94 94),Z2052,Z2052⟩,Z3460,Z4962⟩,⟨⟨Z1152,(R (R Z7301 u16 16) u80 80),Z1152,Z1152⟩,(R u107 Z2270 107),Z3811,(R (R Z5226 u79 79) u87 87)⟩⟩,⟨⟨⟨Z164,(R Z5451 u124 124),Z164,Z164⟩,⟨(R u29 Z1468 29),(R Z7451 u28 28),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2708 113),(R Z4580 u124 124)⟩,⟨⟨(R u43 Z522 43),(R Z5790 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1830 107),Z7663,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u63 (R u43 Z3018 43) 63),Z4844⟩,⟨⟨Z1030,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1030,Z1030⟩,⟨Z2069,(R Z7822 u64 64),Z2069,Z2069⟩,Z3546,Z5012⟩,⟨⟨Z1210,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1210,Z1210⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3866,(R Z5270 u79 79)⟩⟩,⟨⟨⟨Z192,(R Z5500 u124 124),Z192,Z192⟩,⟨(R u63 Z1581 63),(R (R Z7522 u28 28) u94 94),(R u63 Z1581 63),(R u63 Z1581 63)⟩,Z2797,(R Z4684 u124 124)⟩,⟨⟨(R Z616 u80 80),Z5853,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1880,Z7710,Z1880,Z1880⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z4889⟩,⟨⟨Z1097,(R (R Z6981 u64 64) u70 70),Z1097,Z1097⟩,Z2155,Z3652,(R (R Z5033 u102 102) u124 124)⟩,⟨⟨Z1245,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1245,Z1245⟩,(R u113 Z2516 113),(R Z4040 u124 124),(R (R Z5300 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1385 u28 28),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2576 49),(R Z4216 u79 79)⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R Z5573 u87 87),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7603 u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2867,(R Z4774 u79 79)⟩,⟨⟨(R Z933 u90 90),(R Z6796 u28 28),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z2018 u47 47),(R (R Z7758 u28 28) u64 64),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z3372,(R Z4944 u102 102)⟩,⟨⟨Z1122,(R Z7098 u94 94),Z1122,Z1122⟩,Z2242,Z3756,(R (R Z5208 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5409 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1411,Z7426,Z1411,Z1411⟩,Z2651,(R Z4382 u87 87)⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z5761 u102 102),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1742,(R Z7648 u28 28),Z1742,Z1742⟩,(R u113 Z2928 113),(R Z4805 u102 102)⟩,⟨⟨Z996,Z6864,Z996,Z996⟩,⟨Z2057,(R Z7788 u94 94),Z2057,Z2057⟩,Z3465,(R Z4970 u87 87)⟩,⟨⟨Z1160,(R (R (R Z7311 u16 16) u80 80) u94 94),Z1160,Z1160⟩,(R u45 Z2299 45),Z3827,(R (R Z5230 u79 79) u87 87)⟩⟩,⟨⟨⟨Z175,(R Z5473 u102 102),Z175,Z175⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u61 61),(R Z7457 u94 94),(R (R u29 (R Z1489 u13 13) 29) u61 61),(R (R u29 (R Z1489 u13 13) 29) u61 61)⟩,Z2750,(R Z4612 u124 124)⟩,⟨⟨(R u107 Z558 107),(R Z5804 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1853,(R Z7684 u64 64),Z1853,Z1853⟩,(R Z3073 u64 64),Z4863⟩,⟨⟨Z1036,(R Z6933 u70 70),Z1036,Z1036⟩,Z2083,Z3578,Z5016⟩,⟨⟨Z1218,(R (R Z7338 u16 16) u80 80),Z1218,Z1218⟩,(R u49 Z2491 49),Z3881,(R (R Z5274 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5542 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u63 (R u29 Z1585 29) 63),(R Z7534 u94 94),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,(R (R Z2837 u87 87) u127 127),(R Z4734 u79 79)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z6289 u16 16) u64 64) u80 80),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1887,(R Z7732 u64 64),Z1887,Z1887⟩,(R u126 Z3305 126),(R Z4898 u124 124)⟩,⟨⟨Z1101,(R (R Z7003 u70 70) u94 94),Z1101,Z1101⟩,(R u74 Z2197 74),Z3672,Z5042⟩,⟨⟨(R Z1251 u87 87),(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u113 Z2521 113),Z4084,(R Z5313 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5321,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1304 u73 73) u90 90),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,(R u49 Z2529 49),Z4104⟩,⟨⟨(R Z273 u14 14),(R (R Z5548 u87 87) u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u63 Z1590 63),Z7576,(R u63 Z1590 63),(R u63 Z1590 63)⟩,Z2843,Z4742⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6743,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1944,(R (R Z7737 u28 28) u94 94),Z1944,Z1944⟩,Z3322,(R Z4927 u79 79)⟩,⟨⟨Z1106,(R (R Z7015 u64 64) u70 70),Z1106,Z1106⟩,(R u43 Z2214 43),Z3683,(R Z5051 u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5379 u124 124),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1392,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1392,Z1392⟩,(R u113 Z2604 113),(R Z4234 u79 79)⟩,⟨⟨Z359,(R Z5682 u102 102),Z359,Z359⟩,⟨Z1658,(R Z7611 u64 64),Z1658,Z1658⟩,Z2875,(R Z4780 u79 79)⟩,⟨⟨Z970,(R Z6843 u28 28),Z970,Z970⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z7769 u94 94),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,Z3392,(R Z4952 u87 87)⟩,⟨⟨(R Z1143 u94 94),(R Z7142 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2247 43),Z3762,(R Z5215 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z5424 u87 87),Z139,Z139⟩,⟨Z1456,Z7436,Z1456,Z1456⟩,(R Z2676 u124 124),Z4488⟩,⟨⟨(R u78 (R u74 Z496 74) 78),Z5768,(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R Z1780 u102 102),(R Z7654 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u26 Z2962 26),(R Z4814 u87 87)⟩,⟨⟨Z1017,(R (R Z6892 u70 70) u94 94),Z1017,Z1017⟩,⟨Z2062,Z7803,Z2062,Z2062⟩,Z3496,(R Z4975 u87 87)⟩,⟨⟨Z1165,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1165,Z1165⟩,Z2435,Z3858,(R (R Z5250 u79 79) u102 102)⟩⟩,⟨⟨⟨Z184,(R Z5484 u102 102),Z184,Z184⟩,⟨Z1572,(R Z7473 u64 64),Z1572,Z1572⟩,(R u126 Z2775 126),(R Z4636 u102 102)⟩,⟨⟨(R (R Z589 u10 10) u28 28),(R Z5824 u102 102),(R (R Z589 u10 10) u28 28),(R (R Z589 u10 10) u28 28)⟩,⟨Z1863,(R Z7694 u28 28),Z1863,Z1863⟩,(R u126 Z3195 126),Z4872⟩,⟨⟨(R u29 Z1044 29),(R (R Z6950 u70 70) u94 94),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2094,Z3616,Z5023⟩,⟨⟨Z1238,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1238,Z1238⟩,(R u113 Z2509 113),Z3886,(R (R Z5287 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5328 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1316 26),(R (R Z7375 u16 16) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2552 113),(R Z4192 u79 79)⟩,⟨⟨Z310,(R (R Z5559 u87 87) u102 102),Z310,Z310⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),(R Z7587 u64 64),(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,Z2852,Z4746⟩,⟨⟨Z883,(R (R Z6771 u16 16) u80 80),Z883,Z883⟩,⟨Z1964,(R Z7741 u28 28),Z1964,Z1964⟩,Z3337,(R Z4931 u79 79)⟩,⟨⟨Z1110,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1110,Z1110⟩,(R (R u43 Z2225 43) u47 47),Z3707,(R Z5198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5386,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1397,(R Z7402 u94 94),Z1397,Z1397⟩,(R u113 Z2617 113),(R (R Z4244 u79 79) u124 124)⟩,⟨⟨Z369,(R Z5699 u124 124),Z369,Z369⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z7633 u28 28),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2881,Z4790⟩,⟨⟨(R Z985 u87 87),(R Z6850 u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2049,(R Z7774 u94 94),Z2049,Z2049⟩,Z3434,(R Z4958 u102 102)⟩,⟨⟨Z1149,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1149,Z1149⟩,(R u43 Z2251 43),Z3794,(R (R Z5219 u79 79) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z5428 u87 87) u124 124),Z159,Z159⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z7448 u28 28),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R Z2680 u124 124),(R Z4560 u102 102)⟩,⟨⟨(R u43 Z516 43),(R Z5776 u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u107 Z1818 107),Z7660,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2999,(R (R Z4823 u87 87) u124 124)⟩,⟨⟨Z1027,(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),Z1027,Z1027⟩,⟨Z2066,Z7815,Z2066,Z2066⟩,Z3524,Z4996⟩,⟨⟨Z1206,(R (R Z7328 u16 16) u80 80),Z1206,Z1206⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3862,(R (R Z5255 u79 79) u124 124)⟩⟩,⟨⟨⟨Z188,Z5494,Z188,Z188⟩,⟨Z1578,(R Z7492 u94 94),Z1578,Z1578⟩,(R u63 Z2789 63),(R Z4664 u124 124)⟩,⟨⟨(R u74 Z605 74),(R (R Z5832 u102 102) u124 124),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1874,(R Z7701 u94 94),Z1874,Z1874⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z4879 u102 102)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R Z6970 u64 64) u70 70),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,(R Z2099 u102 102),Z3633,(R Z5030 u102 102)⟩,⟨⟨Z1242,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1242,Z1242⟩,(R u113 Z2513 113),Z4012,(R (R Z5295 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5335 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1381 u28 28),(R (R Z7383 u16 16) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2556 113),(R Z4205 u79 79)⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z5567 u87 87),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1625,(R Z7597 u94 94),Z1625,Z1625⟩,(R Z2864 u64 64),(R Z4769 u79 79)⟩,⟨⟨(R Z930 u90 90),(R Z6783 u28 28),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1996,(R Z7746 u28 28),Z1996,Z1996⟩,Z3353,Z4937⟩,⟨⟨Z1114,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1114,Z1114⟩,(R u107 Z2238 107),Z3733,(R Z5203 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5403,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,Z7419,Z1407,Z1407⟩,Z2646,Z4350⟩,⟨⟨Z389,Z5756,Z389,Z389⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7643 u28 28) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2885,(R Z4799 u87 87)⟩,⟨⟨Z992,Z6856,Z992,Z992⟩,⟨Z2053,(R Z7779 u94 94),Z2053,Z2053⟩,Z3462,(R Z4963 u124 124)⟩,⟨⟨Z1155,(R (R Z7303 u16 16) u80 80),Z1155,Z1155⟩,(R u107 Z2273 107),Z3816,(R (R (R Z5227 u79 79) u87 87) u102 102)⟩⟩,⟨⟨⟨Z172,(R Z5465 u102 102),Z172,Z172⟩,⟨(R u29 Z1471 29),(R (R Z7452 u28 28) u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2714 113),(R Z4592 u102 102)⟩,⟨⟨(R u43 Z531 43),(R Z5791 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1837,Z7665,Z1837,Z1837⟩,(R u107 Z3041 107),(R Z4846 u124 124)⟩,⟨⟨Z1031,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1031,Z1031⟩,⟨Z2080,(R Z7826 u64 64),Z2080,Z2080⟩,Z3547,(R Z5013 u102 102)⟩,⟨⟨Z1211,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1211,Z1211⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3868,(R Z5271 u79 79)⟩⟩,⟨⟨⟨Z193,(R Z5503 u124 124),Z193,Z193⟩,⟨(R u63 Z1582 63),(R Z7526 u28 28),(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u63 Z2807 63),Z4696⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z5854 u124 124),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1884,(R Z7711 u64 64),Z1884,Z1884⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64),Z4890⟩,⟨⟨Z1098,(R (R Z6993 u28 28) u70 70),Z1098,Z1098⟩,Z2176,Z3653,Z5037⟩,⟨⟨Z1246,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1246,Z1246⟩,(R u113 Z2517 113),(R Z4056 u79 79),(R Z5303 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5358,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1387,(R (R Z7388 u16 16) u80 80),Z1387,Z1387⟩,(R u49 Z2579 49),(R Z4220 u79 79)⟩,⟨⟨Z353,(R (R Z5578 u87 87) u124 124),Z353,Z353⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7604 u64 64) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2868,(R Z4775 u79 79)⟩,⟨⟨(R Z934 u90 90),(R Z6797 u94 94),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z2020 u47 47),(R Z7761 u28 28),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z3373,Z4945⟩,⟨⟨Z1125,Z7120,Z1125,Z1125⟩,(R u43 Z2243 43),Z3758,(R Z5210 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5412 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1412,Z7430,Z1412,Z1412⟩,Z2664,(R Z4396 u87 87)⟩,⟨⟨(R Z402 u70 70),(R Z5762 u102 102),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1754,(R Z7649 u28 28),Z1754,Z1754⟩,(R u113 Z2934 113),Z4806⟩,⟨⟨Z999,(R Z6868 u64 64),Z999,Z999⟩,⟨Z2058,(R (R Z7790 u64 64) u94 94),Z2058,Z2058⟩,Z3467,(R (R Z4971 u87 87) u102 102)⟩,⟨⟨Z1161,(R (R Z7314 u16 16) u80 80),Z1161,Z1161⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3829,(R (R Z5231 u79 79) u87 87)⟩⟩,⟨⟨⟨Z176,Z5477,Z176,Z176⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u61 61),(R (R Z7460 u64 64) u94 94),(R (R u29 (R Z1490 u13 13) 29) u61 61),(R (R u29 (R Z1490 u13 13) 29) u61 61)⟩,(R Z2756 u62 62),(R Z4626 u102 102)⟩,⟨⟨Z565,(R Z5808 u124 124),Z565,Z565⟩,⟨Z1856,Z7685,Z1856,Z1856⟩,(R (R Z3074 u28 28) u64 64),Z4864⟩,⟨⟨Z1038,(R Z6934 u70 70),Z1038,Z1038⟩,Z2084,Z3579,Z5017⟩,⟨⟨Z1219,(R (R Z7339 u16 16) u80 80),Z1219,Z1219⟩,(R u49 Z2505 49),Z3882,(R Z5280 u79 79)⟩⟩,⟨⟨⟨Z263,(R (R Z5543 u87 87) u102 102),Z263,Z263⟩,⟨(R u29 Z1586 29),(R (R Z7538 u64 64) u94 94),(R u29 Z1586 29),(R u29 Z1586 29)⟩,(R (R Z2838 u87 87) u127 127),Z4735⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R (R Z6715 u16 16) u70 70) u80 80),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1888,(R (R Z7733 u28 28) u94 94),Z1888,Z1888⟩,(R u126 Z3306 126),(R Z4921 u79 79)⟩,⟨⟨Z1102,(R (R Z7004 u70 70) u94 94),Z1102,Z1102⟩,(R u74 Z2201 74),Z3675,Z5043⟩,⟨⟨(R Z1252 u87 87),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u49 Z2523 49),(R Z4090 u102 102),Z5317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5322,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,(R u113 Z2549 113),Z4108⟩,⟨⟨Z300,(R Z5554 u87 87),Z300,Z300⟩,⟨(R u63 Z1591 63),(R Z7577 u64 64),(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2844,(R Z4743 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6767 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,(R (R Z7738 u28 28) u94 94),Z1955,Z1955⟩,Z3327,(R Z4928 u79 79)⟩,⟨⟨Z1107,(R (R Z7021 u64 64) u70 70),Z1107,Z1107⟩,(R u43 Z2222 43),Z3684,(R Z5193 u79 79)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5382 u102 102),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1393,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1393,Z1393⟩,(R u113 Z2605 113),(R Z4236 u79 79)⟩,⟨⟨Z363,(R Z5683 u102 102),Z363,Z363⟩,⟨Z1660,(R Z7617 u64 64),Z1660,Z1660⟩,Z2876,(R (R Z4781 u79 79) u124 124)⟩,⟨⟨Z971,(R (R Z6847 u28 28) u64 64),Z971,Z971⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z7771 u94 94),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,Z3399,Z4954⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z7151 u64 64),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,(R u43 Z2248 43),Z3763,(R Z5216 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z5425 u87 87),Z141,Z141⟩,⟨(R Z1460 u90 90),(R Z7443 u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,Z2677,Z4494⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z5771 u124 124),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R Z1782 u102 102),(R Z7655 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u126 Z2978 126),(R Z4816 u87 87)⟩,⟨⟨Z1021,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1021,Z1021⟩,⟨Z2063,Z7809,Z2063,Z2063⟩,Z3498,(R (R Z4976 u87 87) u124 124)⟩,⟨⟨Z1167,(R (R Z7324 u16 16) u80 80),Z1167,Z1167⟩,(R (R Z2456 u47 47) u64 64),Z3859,(R Z5252 u79 79)⟩⟩,⟨⟨⟨Z185,(R (R Z5485 u102 102) u124 124),Z185,Z185⟩,⟨(R u29 Z1574 29),Z7480,(R u29 Z1574 29),(R u29 Z1574 29)⟩,(R u126 Z2778 126),(R (R Z4640 u102 102) u124 124)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5825 u102 102) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1864,(R Z7695 u28 28),Z1864,Z1864⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z4873 u124 124)⟩,⟨⟨Z1065,(R Z6959 u70 70),Z1065,Z1065⟩,Z2095,Z3618,Z5025⟩,⟨⟨Z1239,(R (R Z7345 u16 16) u80 80),Z1239,Z1239⟩,(R u113 Z2510 113),(R Z3984 u79 79),(R (R Z5288 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5331 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1325 26),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u113 Z2553 113),(R Z4194 u79 79)⟩,⟨⟨Z320,(R (R Z5560 u87 87) u102 102),Z320,Z320⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R Z7588 u28 28) u94 94),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127)⟩,Z2853,Z4747⟩,⟨⟨(R u26 Z894 26),(R (R Z6772 u16 16) u80 80),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1965,(R Z7742 u28 28),Z1965,Z1965⟩,Z3339,(R Z4932 u79 79)⟩,⟨⟨Z1111,(R (R Z7060 u16 16) u80 80),Z1111,Z1111⟩,(R u107 Z2228 107),Z3708,(R Z5199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5387 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1398,Z7408,Z1398,Z1398⟩,Z2628,Z4288⟩,⟨⟨Z372,(R Z5702 u124 124),Z372,Z372⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z7634 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2882,(R Z4791 u102 102)⟩,⟨⟨Z986,(R Z6851 u94 94),Z986,Z986⟩,⟨Z2050,(R (R Z7775 u64 64) u94 94),Z2050,Z2050⟩,Z3437,Z4959⟩,⟨⟨Z1150,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1150,Z1150⟩,(R u43 Z2252 43),Z3799,(R (R Z5223 u79 79) u87 87)⟩⟩,⟨⟨⟨Z160,(R Z5446 u102 102),Z160,Z160⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z7449 u28 28),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u49 Z2682 49),Z4564⟩,⟨⟨(R u43 Z519 43),(R Z5780 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1819 107),Z7661,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u63 (R u43 Z3005 43) 63),(R Z4841 u102 102)⟩,⟨⟨Z1028,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z1028,Z1028⟩,⟨Z2067,(R Z7816 u64 64),Z2067,Z2067⟩,Z3528,Z4997⟩,⟨⟨Z1208,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1208,Z1208⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3863,(R Z5268 u79 79)⟩⟩,⟨⟨⟨Z189,Z5495,Z189,Z189⟩,⟨(R u63 Z1579 63),(R Z7503 u94 94),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u63 Z2795 63),Z4674⟩,⟨⟨(R u74 Z606 74),(R Z5844 u124 124),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1875,(R (R Z7704 u64 64) u94 94),Z1875,Z1875⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z4880 u102 102) u124 124)⟩,⟨⟨Z1095,(R (R Z6973 u70 70) u94 94),Z1095,Z1095⟩,(R Z2101 u102 102),Z3635,(R Z5031 u102 102)⟩,⟨⟨Z1243,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z1243,Z1243⟩,(R u113 Z2514 113),(R Z4020 u102 102),(R Z5298 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5337 u87 87) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1382 u28 28),(R (R Z7384 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2557 113),(R Z4207 u79 79)⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z5569 u87 87) u124 124),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1627,(R Z7601 u94 94),Z1627,Z1627⟩,(R Z2865 u64 64),(R (R Z4770 u79 79) u87 87)⟩,⟨⟨(R Z931 u90 90),(R Z6784 u94 94),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2006,(R Z7754 u28 28),Z2006,Z2006⟩,Z3357,(R Z4938 u87 87)⟩,⟨⟨Z1115,Z7074,Z1115,Z1115⟩,(R u107 Z2240 107),Z3735,(R Z5204 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5404,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1408,(R Z7422 u64 64),Z1408,Z1408⟩,Z2647,Z4352⟩,⟨⟨Z398,Z5757,Z398,Z398⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7646 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2886,Z4801⟩,⟨⟨Z993,Z6859,Z993,Z993⟩,⟨Z2054,(R (R Z7781 u64 64) u94 94),Z2054,Z2054⟩,Z3463,(R Z4967 u87 87)⟩,⟨⟨Z1157,(R (R Z7305 u16 16) u80 80),Z1157,Z1157⟩,(R u107 Z2275 107),Z3817,(R (R Z5228 u79 79) u87 87)⟩⟩,⟨⟨⟨Z173,Z5467,Z173,Z173⟩,⟨(R u29 Z1477 29),(R Z7453 u94 94),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2720 113),Z4604⟩,⟨⟨(R u107 Z547 107),(R Z5792 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1849,(R Z7672 u64 64),Z1849,Z1849⟩,(R u107 Z3045 107),(R Z4860 u102 102)⟩,⟨⟨Z1032,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1032,Z1032⟩,⟨Z2081,(R Z7847 u64 64),Z2081,Z2081⟩,Z3574,Z5014⟩,⟨⟨Z1215,(R (R Z7335 u16 16) u80 80),Z1215,Z1215⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3875,(R Z5272 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5522 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1583 29),(R Z7531 u94 94),(R u29 Z1583 29),(R u29 Z1583 29)⟩,(R Z2834 u127 127),(R Z4700 u124 124)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5857 u124 124),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1885,(R Z7726 u64 64),Z1885,Z1885⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z4891 u124 124)⟩,⟨⟨Z1099,(R (R Z7001 u70 70) u94 94),Z1099,Z1099⟩,(R Z2177 u10 10),Z3654,Z5038⟩,⟨⟨Z1247,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1247,Z1247⟩,(R u113 Z2518 113),Z4062,(R (R Z5304 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5360 u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1389,(R (R Z7389 u16 16) u80 80),Z1389,Z1389⟩,(R u49 Z2588 49),(R (R Z4224 u79 79) u102 102)⟩,⟨⟨Z354,(R (R Z5581 u87 87) u124 124),Z354,Z354⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z7608,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2869,(R (R Z4776 u79 79) u102 102)⟩,⟨⟨Z941,Z6803,Z941,Z941⟩,⟨(R Z2021 u47 47),(R (R Z7762 u28 28) u64 64),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z3375,Z4946⟩,⟨⟨Z1128,(R Z7137 u94 94),Z1128,Z1128⟩,(R u43 Z2244 43),Z3759,(R Z5212 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5419 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1444,(R Z7433 u64 64),Z1444,Z1444⟩,Z2670,(R Z4404 u87 87)⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z5763 u102 102),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1771,(R Z7650 u28 28),Z1771,Z1771⟩,Z2946,Z4807⟩,⟨⟨Z1002,Z6875,Z1002,Z1002⟩,⟨Z2059,(R (R Z7793 u64 64) u94 94),Z2059,Z2059⟩,Z3488,(R Z4972 u87 87)⟩,⟨⟨Z1162,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1162,Z1162⟩,(R u45 Z2330 45),Z3830,(R (R (R Z5232 u79 79) u87 87) u124 124)⟩⟩,⟨⟨⟨Z177,(R Z5478 u124 124),Z177,Z177⟩,⟨(R u29 (R u26 Z1520 26) 29),Z7464,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,(R Z2758 u62 62),(R Z4628 u102 102)⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R Z5811 u124 124),(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,⟨Z1858,(R Z7686 u64 64),Z1858,Z1858⟩,(R (R Z3075 u28 28) u64 64),(R Z4865 u124 124)⟩,⟨⟨Z1039,(R (R Z6937 u70 70) u94 94),Z1039,Z1039⟩,Z2085,Z3591,(R Z5018 u124 124)⟩,⟨⟨Z1220,(R (R Z7340 u16 16) u80 80),Z1220,Z1220⟩,(R u113 Z2506 113),Z3883,(R Z5281 u79 79)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5544 u87 87),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u63 (R u29 Z1587 29) 63),Z7558,(R u63 (R u29 Z1587 29) 63),(R u63 (R u29 Z1587 29) 63)⟩,(R (R Z2839 u87 87) u127 127),Z4736⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6722 u70 70) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R (R Z7734 u28 28) u94 94),Z1889,Z1889⟩,Z3310,(R Z4922 u79 79)⟩,⟨⟨Z1103,(R (R Z7005 u70 70) u94 94),Z1103,Z1103⟩,(R (R Z2202 u105 105) u110 110),Z3677,(R Z5044 u124 124)⟩,⟨⟨Z1253,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1253,Z1253⟩,(R u49 Z2525 49),(R Z4092 u102 102),Z5318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5323,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1312 26),(R (R Z7371 u16 16) u80 80),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u113 Z2550 113),(R Z4110 u124 124)⟩,⟨⟨Z308,(R Z5555 u87 87),Z308,Z308⟩,⟨(R u63 Z1592 63),(R Z7579 u94 94),(R u63 Z1592 63),(R u63 Z1592 63)⟩,Z2847,Z4744⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,(R (R Z7739 u28 28) u94 94),Z1959,Z1959⟩,Z3328,(R (R Z4929 u79 79) u102 102)⟩,⟨⟨Z1108,(R (R Z7056 u16 16) u80 80),Z1108,Z1108⟩,(R u43 Z2223 43),Z3686,(R (R Z5194 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1394,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1394,Z1394⟩,(R u113 Z2614 113),(R Z4240 u79 79)⟩,⟨⟨Z365,(R (R Z5684 u102 102) u124 124),Z365,Z365⟩,⟨Z1669,(R Z7626 u64 64),Z1669,Z1669⟩,Z2879,Z4784⟩,⟨⟨(R Z983 u87 87),(R Z6848 u94 94),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z7772 u94 94),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,Z3432,Z4956⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z7294 u16 16) u80 80),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u43 Z2249 43),Z3764,(R Z5217 u79 79)⟩⟩,⟨⟨⟨Z152,(R Z5426 u87 87),Z152,Z152⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z7444 u28 28) u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R Z2678 u124 124),Z4496⟩,⟨⟨(R u78 (R u74 Z503 74) 78),Z5774,(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨(R u43 Z1789 43),(R Z7656 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2989 126),(R (R Z4818 u87 87) u102 102)⟩,⟨⟨Z1022,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1022,Z1022⟩,⟨Z2064,Z7810,Z2064,Z2064⟩,Z3501,(R Z4994 u102 102)⟩,⟨⟨Z1201,(R (R Z7326 u16 16) u80 80),Z1201,Z1201⟩,(R (R Z2457 u16 16) u47 47),Z3860,(R Z5253 u79 79)⟩⟩,⟨⟨⟨Z186,Z5490,Z186,Z186⟩,⟨(R u29 Z1575 29),(R Z7485 u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R Z2783 u102 102),Z4652⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u28 28),(R Z5828 u102 102),(R (R (R Z591 u10 10) u16 16) u28 28),(R (R (R Z591 u10 10) u16 16) u28 28)⟩,⟨Z1867,(R (R Z7696 u28 28) u64 64),Z1867,Z1867⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z4877 u102 102)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R Z6962 u70 70) u94 94),(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,(R Z2096 u102 102),Z3619,(R Z5026 u124 124)⟩,⟨⟨Z1240,(R (R Z7347 u16 16) u80 80),Z1240,Z1240⟩,(R u113 Z2511 113),Z3986,(R (R (R Z5289 u79 79) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5332 u87 87) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1360,(R (R Z7377 u16 16) u80 80),Z1360,Z1360⟩,(R u113 Z2554 113),(R Z4196 u79 79)⟩,⟨⟨Z323,(R (R Z5561 u87 87) u102 102),Z323,Z323⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z7589 u28 28),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,Z2856,(R Z4748 u124 124)⟩,⟨⟨Z906,(R (R Z6773 u16 16) u80 80),Z906,Z906⟩,⟨Z1966,(R Z7743 u28 28),Z1966,Z1966⟩,Z3351,(R Z4933 u79 79)⟩,⟨⟨Z1112,(R (R Z7062 u16 16) u80 80),Z1112,Z1112⟩,(R u107 Z2229 107),Z3712,(R (R Z5200 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5392 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1399,Z7411,Z1399,Z1399⟩,Z2633,Z4296⟩,⟨⟨(R Z378 u16 16),(R Z5753 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1677 u80 80) u94 94),Z7635,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,Z2883,Z4795⟩,⟨⟨Z989,(R Z6853 u94 94),Z989,Z989⟩,⟨Z2051,(R Z7776 u94 94),Z2051,Z2051⟩,Z3439,Z4961⟩,⟨⟨Z1151,(R (R Z7299 u16 16) u80 80),Z1151,Z1151⟩,(R u107 Z2269 107),Z3810,(R (R Z5225 u79 79) u87 87)⟩⟩,⟨⟨⟨Z161,Z5449,Z161,Z161⟩,⟨(R u29 Z1467 29),(R Z7450 u28 28),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R u49 Z2694 49),(R Z4578 u124 124)⟩,⟨⟨(R u43 Z521 43),(R Z5783 u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1828 107),Z7662,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u43 Z3009 43),Z4843⟩,⟨⟨Z1029,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1029,Z1029⟩,⟨Z2068,(R Z7817 u64 64),Z2068,Z2068⟩,Z3545,(R Z4999 u124 124)⟩,⟨⟨Z1209,(R (R Z7332 u16 16) u80 80),Z1209,Z1209⟩,(R (R Z2482 u110 110) u111 111),Z3864,(R (R Z5269 u79 79) u102 102)⟩⟩,⟨⟨⟨Z191,(R Z5496 u124 124),Z191,Z191⟩,⟨Z1580,Z7520,Z1580,Z1580⟩,(R u63 Z2796 63),Z4676⟩,⟨⟨(R u74 Z607 74),(R Z5847 u124 124),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1876,Z7708,Z1876,Z1876⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z4884⟩,⟨⟨Z1096,(R Z6978 u70 70),Z1096,Z1096⟩,(R u45 (R u43 Z2103 43) 45),Z3641,(R Z5032 u102 102)⟩,⟨⟨Z1244,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1244,Z1244⟩,(R u113 Z2515 113),Z4032,(R Z5299 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1383 u28 28),(R (R Z7385 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2558 113),(R Z4214 u79 79)⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z5572 u87 87),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z7602 u94 94),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R Z2866 u64 64),(R Z4772 u79 79)⟩,⟨⟨Z932,Z6790,Z932,Z932⟩,⟨(R Z2017 u47 47),(R Z7756 u28 28),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z3359,Z4943⟩,⟨⟨Z1121,(R Z7086 u94 94),Z1121,Z1121⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3739,(R (R Z5205 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5405 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1410,(R Z7425 u94 94),Z1410,Z1410⟩,Z2648,Z4356⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z5758 u124 124),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1731,(R Z7647 u28 28),Z1731,Z1731⟩,(R u113 Z2921 113),Z4804⟩,⟨⟨Z995,(R Z6862 u64 64),Z995,Z995⟩,⟨Z2055,(R Z7782 u94 94),Z2055,Z2055⟩,Z3464,(R Z4969 u87 87)⟩,⟨⟨Z1159,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1159,Z1159⟩,(R u107 Z2277 107),Z3826,(R (R Z5229 u79 79) u87 87)⟩⟩,⟨⟨⟨Z174,(R Z5470 u124 124),Z174,Z174⟩,⟨(R (R u29 Z1488 29) u61 61),(R Z7456 u94 94),(R (R u29 Z1488 29) u61 61),(R (R u29 Z1488 29) u61 61)⟩,Z2734,Z4608⟩,⟨⟨(R u107 Z548 107),Z5802,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1850,Z7679,Z1850,Z1850⟩,(R (R Z3047 u124 124) u127 127),Z4862⟩,⟨⟨Z1033,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1033,Z1033⟩,⟨Z2082,(R Z7848 u64 64),Z2082,Z2082⟩,Z3575,Z5015⟩,⟨⟨Z1216,(R (R Z7337 u16 16) u80 80),Z1216,Z1216⟩,(R (R Z2486 u80 80) u111 111),Z3880,(R Z5273 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5529 u87 87) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1584 29),(R Z7532 u94 94),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R (R Z2835 u87 87) u127 127),(R Z4712 u124 124)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5863 u124 124),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1886,(R Z7729 u64 64),Z1886,Z1886⟩,(R u126 Z3304 126),(R Z4895 u124 124)⟩,⟨⟨Z1100,(R (R Z7002 u70 70) u94 94),Z1100,Z1100⟩,(R Z2178 u10 10),Z3656,(R Z5039 u124 124)⟩,⟨⟨(R Z1249 u87 87),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u113 Z2519 113),Z4064,(R (R Z5307 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5374 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1390,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1390,Z1390⟩,(R u113 Z2602 113),(R Z4228 u79 79)⟩,⟨⟨Z356,(R Z5664 u102 102),Z356,Z356⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z7609,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2871,(R Z4778 u79 79)⟩,⟨⟨Z959,Z6815,Z959,Z959⟩,⟨(R Z2022 u47 47),(R Z7764 u28 28),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z3378,Z4948⟩,⟨⟨Z1134,(R Z7138 u94 94),Z1134,Z1134⟩,(R u43 Z2245 43),Z3760,(R Z5213 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5422 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1445,(R Z7434 u28 28),Z1445,Z1445⟩,Z2673,(R Z4408 u87 87)⟩,⟨⟨(R Z404 u80 80),(R Z5764 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1778 u102 102),(R Z7652 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u26 Z2950 26),Z4809⟩,⟨⟨Z1005,(R Z6877 u64 64),Z1005,Z1005⟩,⟨Z2060,(R (R Z7795 u64 64) u94 94),Z2060,Z2060⟩,Z3491,(R Z4973 u87 87)⟩,⟨⟨Z1163,(R (R Z7320 u16 16) u80 80),Z1163,Z1163⟩,(R u45 Z2331 45),Z3831,(R Z5248 u79 79)⟩⟩,⟨⟨⟨Z179,(R Z5481 u102 102),Z179,Z179⟩,⟨(R u29 Z1521 29),Z7466,(R u29 Z1521 29),(R u29 Z1521 29)⟩,(R Z2760 u62 62),(R Z4630 u102 102)⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z5820 u102 102) u124 124),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1859,(R (R Z7688 u28 28) u94 94),Z1859,Z1859⟩,(R (R Z3077 u28 28) u64 64),(R Z4868 u102 102)⟩,⟨⟨Z1040,(R Z6942 u70 70),Z1040,Z1040⟩,Z2092,Z3613,(R Z5021 u102 102)⟩,⟨⟨Z1221,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1221,Z1221⟩,(R u113 Z2507 113),Z3884,(R (R Z5282 u79 79) u124 124)⟩⟩,⟨⟨⟨Z270,(R Z5545 u87 87),Z270,Z270⟩,⟨(R u63 (R u29 Z1588 29) 63),(R Z7569 u94 94),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,Z2840,(R Z4737 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6723 u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z7735 u28 28) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z3315 u124 124) u127 127),(R (R Z4923 u79 79) u87 87)⟩,⟨⟨Z1104,(R (R Z7006 u70 70) u94 94),Z1104,Z1104⟩,(R u43 Z2212 43),Z3680,Z5047⟩,⟨⟨(R u29 (R u26 Z1255 26) 29),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,(R u49 Z2526 49),Z4096,(R Z5319 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17107 ok17107)
