import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28916 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375433) (lf 90117) (lf 90117)) (node (lf 86441664369572064459407374) (lf 7084306412609045069848) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 6272631650169745866760) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 8781587017975575740452) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499207) (lf 13087408144) (lf 110510650499207) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 13422362652) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 6494019602851450667020) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 8560226095687728234544) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301739535) (lf 13087703092) (lf 5301739535) (lf 5301739535)) (node (lf 4228210727) (lf 8265069173412979130398) (lf 4228210727) (lf 4228210727)) (node (lf 114912858267791) (lf 882808890587643918) (lf 114912858267791) (lf 114912858267791)) (lf 139104664576181)) (node (node (lf 29139004497941) (lf 1134986279256293392) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 113262180548666) (lf 103916265447589) (lf 103916265447589)) (node (lf 679959) (lf 134152230699056) (lf 679959) (lf 679959)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 113259898847256) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575613) (lf 846773496096096264) (lf 12953575613) (lf 12953575613)) (node (lf 7315693637) (lf 1044936279760633894) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 900827138058944536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 927851479636181020) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443753096) (lf 1044936278015803404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307900154029) (lf 104466222612542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927828394321764490) (lf 13691805772) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288670225) (lf 9297996775047603634216) (lf 3288670225) (lf 3288670225)) (node (lf 44535523123217) (lf 828759098391920660) (lf 44535523123217) (lf 44535523123217)) (lf 8389615723)) (node (node (lf 2080563207) (lf 7379508356586416799760) (lf 2080563207) (lf 2080563207)) (node (lf 106115288703145) (lf 7379562422871689527354) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843417) (lf 13960183888) (lf 1843417) (lf 1843417)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 126455112851618) (lf 8265060162915189489688) (lf 126455112851618) (lf 126455112851618)) (node (lf 11953940561512599404548) (lf 828740406157099020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 936849888971980842) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 123156241842204) (lf 13624500363) (lf 13624500363)) (node (lf 11068532859376786243596) (lf 6862963501421172195358) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947140) (lf 91268994875406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 1062977067757174888) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389090457605750792) (lf 927847081589628992) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995944616) (lf 138550008840236) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858316945) (lf 104464611000356) (lf 114912858316945) (lf 114912858316945)) (lf 1711436585663037532)) (node (node (lf 101715094446217) (lf 9297996761853464100880) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104749883086422042) (lf 8265060184905422045248) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056395) (lf 130857722298476) (lf 2056395) (lf 2056395)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 900812289282998300) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 114358605185036) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 103366442483760) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017453136398098436) (lf 918841537642201128) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 846767998940528654) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657384043480219696) (lf 1071986466303623276) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 936845489248256136) (lf 6862873421732043227152) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 7379535397975390371892) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 12617859114) (lf 14564237461) (lf 14564237461)) (lf 2023615)) (node (node (lf 10671579275) (lf 864774695634042904) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187757) (lf 8559919828922833928200) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353229) (lf 8560081973902582349860) (lf 16980353229) (lf 16980353229)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 1138821) (lf 1138821)) (node (lf 104464276209806) (lf 7527046284777389129752) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953575611) (lf 7231862342004387381256) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 8560054953404329705510) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 1008913528579162128) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 16912449564) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013061) (lf 8707628891700623392780) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 8781695110963702595632) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 918833290969448500) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449600043) (lf 98967321215016) (lf 7449600043) (lf 7449600043)) (node (lf 1071971074416656582) (lf 8781532962685419290638) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16980549813)) (node (node (lf 10268876947) (lf 7379409277394614468624) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025317) (lf 112163071557696) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 127555295051826) (lf 1777863) (lf 1777863)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 7527109335172172431384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 1044936277747367944) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 936852087726800934) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 107212987154460) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1008918473160097820) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 882808890453426188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127393965) (lf 130854501679214) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 15033720928) (lf 9346855575561) (lf 9346855575561)) (node (lf 401425) (lf 8265042157312772997160) (lf 401425) (lf 401425)) (node (lf 53331750395977) (lf 882806691967041556) (lf 53331750395977) (lf 53331750395977)) (lf 16980599019)) (node (node (lf 10671546515) (lf 9297969740255699828752) (lf 10671546515) (lf 10671546515)) (node (lf 105565532881064) (lf 9298023806540972556346) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101272217) (lf 16376103028) (lf 15101272217) (lf 15101272217)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 810734797835190300) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369576645) (lf 8781289767206029213708) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 855787294702420010) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 10603487262) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577771) (lf 98966650126366) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 12617629710) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976881) (lf 882809993186279486) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697059469) (lf 918844288233209928) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 8264979109117012951084) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 129753378816036) (lf 123709085556937) (lf 123709085556937)) (lf 16980549869)) (node (node (lf 828746454143238280) (lf 8265006115321614434320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399648923) (lf 9298167925027583557696) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 828753601907441700) (lf 1810525) (lf 1810525)) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 837764092583575580) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 6125057699778824273932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542568) (lf 1062950678941237296) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743109) (lf 11544059948) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 8264979101420431556638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 8560054940210190172174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 9003056057440805912656) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 8264825971336519286800) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 9297996781644673400884) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443285653) (lf 127554758180906) (lf 16443285653) (lf 16443285653)) (lf 2072769)) (node (node (lf 837756402512576650) (lf 1008889885857382424) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021037) (lf 846754804398145544) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 846774597486788644) (lf 1843297) (lf 1843297)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 6494001586253917896712) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8560081975002093977638) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 774708756306296856) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251147) (lf 1008908577555300380) (lf 3020251147) (lf 3020251147)) (node (lf 119310502109321) (lf 8707655913298387664908) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389501029) (lf 103366442500146) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365063) (lf 1135006073083625524) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449403407) (lf 8264952085320225423400) (lf 7449403407) (lf 7449403407)) (node (lf 1071970524325265550) (lf 12617678868) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023667)) (node (node (lf 12147957909) (lf 94567664025616) (lf 12147957909) (lf 12147957909)) (node (lf 134702859460757) (lf 113263120072776) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023575) (lf 13154844740) (lf 2023575) (lf 2023575)) (lf 3440913))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 7527136356769936703512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 936852085713534984) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 846773498377797674) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 1597468) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 1135030259721961500) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 1098981672567603212) (lf 15772278987) (lf 15772278987)) (node (lf 1135037413930401964) (lf 1071961177267748926) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44531361898505) (lf 16913031292) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477609) (lf 6862999537914772619308) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395921) (lf 936852086518841364) (lf 53331750395921) (lf 53331750395921)) (lf 2056379)) (node (node (lf 1261021641035644936) (lf 112159850332176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 864792845361676440) (lf 9298077849736501100602) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761883) (lf 130854635290686) (lf 761883) (lf 761883)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 900806791724777500) (lf 57727649128487) (lf 57727649128487)) (node (lf 15369543813) (lf 90169349013516) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 1098981674580869162) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 837759151492251678) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 7527082316872943042590) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 127552879132686) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 1044942878306795588) (lf 7315726417) (lf 7315726417))) (node (node (lf 97316510998665) (lf 1135019269370642508) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319405306755432466) (lf 102266661453876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322191048) (lf 12349390886) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980484285)) (node (node (lf 972878684850667656) (lf 8265060158517142978576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001260109995) (lf 1507423) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 828755800930730020) (lf 8389369933) (lf 8389369933)) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 12080021532) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 846766899294666764) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 936852088397889584) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 837764093187670060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686631) (lf 7600923336363444011038) (lf 3288686631) (lf 3288686631)) (node (lf 8707854107422429315212) (lf 7674638246268285353998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 10403111059) (lf 810727101253779472) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 8265006135112823734324) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154915709076) (lf 12349472816) (lf 134154915709076) (lf 134154915709076)) (lf 3227907)) (node (node (lf 1279072873654468620) (lf 6641539518842936737816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139100905971885) (lf 91268592222216) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348688) (lf 1062950678135930916) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 102264782405656) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 828755799051681800) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315726437) (lf 828760199111524390) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 864774695634100248) (lf 110512261177481) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 927847081589604380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7969930299079227113608) (lf 8707664920497642422284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 936852088532107314) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955783) (lf 12886237248) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288703017) (lf 112161460944936) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 828753600833699860) (lf 5436465229) (lf 5436465229)) (lf 206716105818200)) (node (node (lf 1677910035) (lf 8264916043329066860560) (lf 1677910035) (lf 1677910035)) (node (lf 9002857885867424759956) (lf 138552156323916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 15973417070) (lf 6510288921) (lf 6510288921)) (lf 3358995))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7527172385566955733016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 78074720927756) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 8707664936990316838954) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 112161125400604) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416805) (lf 7527028273677414498334) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 8781713105571002810380) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 1044949475108126800) (lf 7449927759) (lf 7449927759))) (node (node (lf 44533509398541) (lf 900827140743299136) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 105564659515436) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436416017) (lf 93469494558756) (lf 5436416017) (lf 5436416017)) (lf 14020088513050675347548)) (node (node (lf 1261056275853246472) (lf 7084387473004291375120) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11584834533905444192282) (lf 7600959383852160712768) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 104576584825608356753915930) (lf 129756331606096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1134993975837704220) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912811079) (lf 12349177868) (lf 6912811079) (lf 6912811079)) (node (lf 7047258185) (lf 9003083058147849257002) (lf 7047258185) (lf 7047258185))) (node (node (lf 80999653353768227677749252) (lf 1135014319085289502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 105563719991326) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 6125057700878335901710) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 1071971073140834384) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 792713258540826760) (lf 5829855753602429288464) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089973376486105250) (lf 113261777895476) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1008921229187940496) (lf 130853024677926) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2056439)) (node (node (lf 1946378251) (lf 756688302966538264) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 76974940848136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 6567833613938326896676) (lf 15101305037) (lf 15101305037)) (lf 3162419))) (node (node (node (lf 79791760533807327459983364) (lf 878285499884830736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 927840484519739420) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527523827993837576) (lf 828753600296828940) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040960235) (lf 1098981674983522352) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 1008913530458210348) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288653839) (lf 9298059819944828796958) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644900102929465358) (lf 936849887092932622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566517)) (node (node (lf 1220629) (lf 900799095143366672) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 9298086853637220974644) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 114361021104176) (lf 974937) (lf 974937)) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 7379409281792660979736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1135011022429913260) (lf 12617580552) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 106994141370981130044981282) (lf 1098981674178215972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 90119) (lf 90119)) (node (lf 105014032031887) (lf 94568200896536) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 6493992579054663139336) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 8781695104366632828964) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325703) (lf 864780748316999696) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 13690830876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 828755799320117260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 8707800048277673082928) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080497675) (lf 837768497676632116) (lf 2080497675) (lf 2080497675)) (node (lf 2886000655) (lf 9298086841542593069086) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967695) (lf 936852086116188174) (lf 131405666967695) (lf 131405666967695)) (lf 16443662517)) (node (node (lf 29139004465157) (lf 86871082516496) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (node (lf 974919) (lf 12349489202) (lf 974919) (lf 974919)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 123155503644696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575609) (lf 8560081958509419560968) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 1062950678270148646) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 918841536568459288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053936882281627786) (lf 1008916274136809500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 1062950676525318156) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 114361827262544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394321764486) (lf 13825761358) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 401449) (lf 7379562412976084877352) (lf 401449) (lf 401449)) (node (lf 6510223439) (lf 8707655917696434176020) (lf 6510223439) (lf 6510223439)) (lf 8389615675)) (node (node (lf 10268893331) (lf 7527082309176361648144) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703129) (lf 7527136375461634375738) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777865) (lf 15570796648) (lf 1777865) (lf 1777865)) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 9298077831044803428376) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758963909) (lf 846754804666581004) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 1044936280029069354) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 123158389325852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 7379472335485979164702) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 93468018163726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877774) (lf 1071984267011932264) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389090457605734408) (lf 1008911880586788928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 7379535393577343860780) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 107763145932836) (lf 123709085573321) (lf 123709085573321)) (lf 16980599029)) (node (node (lf 119307280490633) (lf 7379562399781945344016) (lf 119307280490633) (lf 119307280490633)) (node (lf 105016045559987) (lf 9298077853035035983936) (lf 105016045559987) (lf 105016045559987)) (node (lf 1663131) (lf 134156257230956) (lf 1663131) (lf 1663131)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 1008898681950502940) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 127552744914956) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 855785096081817648) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95117487743115) (lf 1008898686447255592) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 138549069316126) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 828755799454334990) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 9002947961154144174142) (lf 7852679219) (lf 7852679219))) (node (node (lf 936845489248239752) (lf 7084234350616960499728) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 29140480991253) (lf 7527109350565335220276) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449493) (lf 104465013653546) (lf 16443449493) (lf 16443449493)) (lf 1958079)) (node (node (lf 12550660251) (lf 900803493189877784) (lf 12550660251) (lf 12550660251)) (node (lf 139101174472891) (lf 78074452492296) (lf 139101174472891) (lf 139101174472891)) (node (lf 794719) (lf 8707655926492527198244) (lf 794719) (lf 794719)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 104464276177038) (lf 8264916047727113371672) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575583) (lf 8560027915313891016712) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 9002776811174164250662) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 1135014318145765392) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 864793387331960860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 828759097855049740) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 8781713125362212110384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301854223) (lf 918841538447507508) (lf 5301854223) (lf 5301854223)) (node (lf 7449436175) (lf 7084360464600666636328) (lf 7449436175) (lf 7449436175)) (node (lf 936862535504150670) (lf 8781695092272004923406) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443547829)) (node (node (lf 12147925139) (lf 9297870661063897497616) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025301) (lf 113262583201856) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 129754318340146) (lf 2023641) (lf 2023641)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 8264979098121896673304) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559217) (lf 1062950676256882696) (lf 12953559217) (lf 12953559217)) (node (lf 15906709733) (lf 1098981674312433702) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 92369915805724) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 1135019264605519900) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 1044938477039058956) (lf 13893214411) (lf 13893214411)) (node (lf 1135037413930598604) (lf 134153036562548) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 26939175854093) (lf 15033172035) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288703017) (lf 9298059825442386935848) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 936849887495585812) (lf 5436448841) (lf 5436448841)) (lf 16980598971)) (node (node (lf 10671546503) (lf 102264245534736) (lf 10671546503) (lf 10671546503)) (node (lf 105565532881048) (lf 7600959380553625829434) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564270233) (lf 114361960628286) (lf 14564270233) (lf 14564270233)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 10603446300) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 828743704692031500) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 1044938479052324906) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 10940039198) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059301) (lf 6862999530218191224862) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114897932) (lf 104463134605326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944145) (lf 1062953978281427006) (lf 7449944145) (lf 7449944145))) (node (node (lf 97316511015049) (lf 1008916280780783688) (lf 97316511015049) (lf 97316511015049)) (node (lf 63225878437907) (lf 8265042159511796252716) (lf 63225878437907) (lf 63225878437907)) (node (lf 114912724066449) (lf 130852890460196) (lf 114912724066449) (lf 114912724066449)) (lf 16980549853)) (node (node (lf 972861642219094152) (lf 9298023783451228373008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399583387) (lf 9298167931624653324364) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 846768000416923684) (lf 6510321741) (lf 6510321741)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 900814488306286620) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 6272631652368769122316) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1071957878195994672) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112709673787525) (lf 13087637548) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 9297996769550045495326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8781415869095107444750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 8781713142954398154832) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 9297843639466133225488) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 7379562419573154644020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134155184308420) (lf 129753781469226) (lf 134155184308420) (lf 134155184308420)) (lf 1843393)) (node (node (lf 1279038238836817932) (lf 1134990677302804504) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557138605) (lf 8781289765007005958152) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 103366442385444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 7379508360984463310872) (lf 352291) (lf 352291)) (node (lf 175926223028272) (lf 828753600028393480) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 8707655927592038826022) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 878296495538143256) (lf 110512261111941) (lf 110512261111941)) (node (lf 7181017131) (lf 1135009369000722460) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 8781442889593360089100) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 855785096216035378) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431687) (lf 1135014320561684532) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600015) (lf 102265856147496) (lf 7449600015) (lf 7449600015)) (node (lf 1712209) (lf 129752305074196) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 12147925125) (lf 6862963493724590800912) (lf 12147925125) (lf 12147925125)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254427353238) (lf 13960151120) (lf 135254427353238) (lf 135254427353238)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 7600923333064909127704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 1044938476770623496) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8707655929791062081578) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 107214866432028) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 92369580261406) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 8707800028486463782924) (lf 13893197963) (lf 13893197963)) (node (lf 9298226494919463764140) (lf 1098982775032021054) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398543) (lf 1008908582051905594) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288670225) (lf 7379508371979579588652) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 1044938477575929876) (lf 5436448785) (lf 5436448785)) (lf 16846315707)) (node (node (lf 10330573011789929414664) (lf 113259361976336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 8265069188806141919290) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 134153170223166) (lf 1007691) (lf 1007691)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 918821190502694940) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 91268860657676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8781587021274110623786) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 864780749256523806) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 8264952079822667284510) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 129751902421006) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726385) (lf 1071964476071067716) (lf 7315726385) (lf 7315726385))) (node (node (lf 114908697043081) (lf 1008919579315667022) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 105565196386356) (lf 102816485367955) (lf 102816485367955)) (node (lf 941365585509941392) (lf 12617826342) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980353213)) (node (node (lf 972878684850651272) (lf 9298077826646756917264) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7010609527555859234970) (lf 15570108499) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 846770199440212004) (lf 6241755165) (lf 6241755165)) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 837768490630152220) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 7231862344203410636812) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1044938479454978096) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 878304193461829676) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259883) (lf 8265006123018195828766) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898083468) (lf 8707655914397899292686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566579)) (node (node (lf 12013723795) (lf 9663905808) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 7527172400960118521908) (lf 134702591025331) (lf 134702591025331)) (node (lf 134155184144532) (lf 12617908272) (lf 134155184144532) (lf 134155184144532)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 86871619387416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787683500) (lf 93467615510536) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1585320401457315920) (lf 936852087592583204) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 21475369008) (lf 846770197561163784) (lf 21475369008) (lf 21475369008)) (node (lf 7047258181) (lf 103366442401830) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 864780748853870616) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431499) (lf 1008911876090232860) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560226109437932765320) (lf 103366442188812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824868412175078228012) (lf 1062952878098710578) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 711647915559436422) (lf 13087801408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 123156577386536) (lf 4362477613) (lf 4362477613)) (node (lf 44535523155985) (lf 828755799856988180) (lf 44535523155985) (lf 44535523155985)) (lf 206716105719896)) (node (node (lf 2080579607) (lf 98965710602256) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 123159127523406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729161) (lf 16376070260) (lf 729161) (lf 729161)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 8265042148516679974936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 6051171644292049518604) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 103366442434602) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 112163272884252) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 8264898036627138740254) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 9003074034455920082956) (lf 44535388872717) (lf 44535388872717)) (node (lf 909415) (lf 1062963873617641552) (lf 909415) (lf 909415))) (node (node (lf 44533509398537) (lf 918839888039215168) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 109962706092076) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223377) (lf 96768029491236) (lf 6510223377) (lf 6510223377)) (lf 1711436586065756268)) (node (node (lf 84122774184073) (lf 7379535378184181071888) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957909034) (lf 8265042170506912530496) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810635) (lf 129757942218856) (lf 1810635) (lf 1810635)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 11274616860) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912860231) (lf 12617613324) (lf 6912860231) (lf 6912860231)) (node (lf 860233) (lf 828760199782613040) (lf 860233) (lf 860233))) (node (node (lf 81000833945388945089052676) (lf 810740302842593320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812916909) (lf 109961766567966) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960662733) (lf 7010501416418004992014) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657385143260479536) (lf 1062977068025610344) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 936828446616682632) (lf 6346364587667236257808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089970077883973778) (lf 123157382692916) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680003) (lf 96768432144426) (lf 680003) (lf 680003)) (lf 2056431)) (node (node (lf 3959660571) (lf 810731499300290584) (lf 3959660571) (lf 3959660571)) (node (lf 9224218816401005428890) (lf 6493884492663606050824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980386013) (lf 828759099465662500) (lf 16980386013) (lf 16980386013)) (lf 3309875))) (node (node (node (lf 79791760605864921497911300) (lf 107212047613968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 1008905279020367900) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485877768) (lf 846767998806310924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 7674701315354766327856) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (node (lf 7449485351) (lf 7600977379558972555294) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929432590) (lf 1044936278150021134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852564533)) (node (node (lf 15944596496403) (lf 918813493921284112) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 105565599039546) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 127555160834096) (lf 729111) (lf 729111)) (lf 3326211)) (node (node (lf 10551960982613777399830) (lf 8264852997332330070040) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1135012671898681516) (lf 114358336749576) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 7231979450987862016036) (lf 1892581) (lf 1892581)) (lf 3260741))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87421510402190) (lf 6862963498122637312024) (lf 87421510402190) (lf 87421510402190)) (node (lf 4228341791) (lf 828752500516749320) (lf 4228341791) (lf 4228341791)) (node (lf 1925351) (lf 828755801064947750) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 878307490117713936) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 13825064988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 846770197829599244) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8781587024572645507120) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 864790088797028387) (lf 43432789794827) (lf 43432789794827)) (node (lf 7449436199) (lf 9298167906335885885470) (lf 7449436199) (lf 7449436199)) (node (lf 131405532717199) (lf 1044938477173276686) (lf 131405532717199) (lf 131405532717199)) (lf 16980549861)) (node (node (lf 10182836929063844724740) (lf 6862900443329807499280) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859493557) (lf 138550948364346) (lf 134702859493557) (lf 134702859493557)) (node (lf 581655) (lf 12617924658) (lf 581655) (lf 581655)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 8781442887394336833544) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 855787294433984550) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399558) (lf 1135014318682636312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 1135017065582231580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 1098979473544347660) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 127555966795880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394254614662) (lf 13826023502) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477585) (lf 7527136365566029725736) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412305) (lf 9002803822876323872788) (lf 53331750412305) (lf 53331750412305)) (lf 2072827)) (node (node (lf 10671562903) (lf 7600869285471334072336) (lf 10671562903) (lf 10671562903)) (node (lf 101716973658265) (lf 7600923351756606799930) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777817) (lf 15839232108) (lf 1777817) (lf 1777817)) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 126455045701766) (lf 9298167903037351002136) (lf 126455045701766) (lf 126455045701766)) (node (lf 125907840344261) (lf 7674485122781442850828) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1062950678538584106) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 138551552344092) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 7527046288075924013086) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827885064449117683724) (lf 96766553096206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976937) (lf 1071986466035187820) (lf 7449976937) (lf 7449976937))) (node (node (lf 79724190736521) (lf 1135012670153392192) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995911824) (lf 7527109346167288709164) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912858284177) (lf 114360215797796) (lf 114912858284177) (lf 114912858284177)) (lf 16980599021)) (node (node (lf 119309428007061) (lf 7527136352371890192400) (lf 119309428007061) (lf 119309428007061)) (node (lf 105016045559979) (lf 8265069192104676802624) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056347) (lf 6272640672762163413028) (lf 2056347) (lf 2056347)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222823) (lf 1134999473395925020) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 129751768203276) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 936849889374634032) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 1135014319756378152) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 7084387480700872769566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 846770197963816974) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 8707908152260916215888) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 7526956208386795044880) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 7600896326860307644468) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 107763548586026) (lf 16443482309) (lf 16443482309)) (lf 137455464202430)) (node (node (lf 12550627475) (lf 918817891967795224) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665325) (lf 6051171642093026263048) (lf 103916399665325) (lf 103916399665325)) (node (lf 778319) (lf 8781442902787499622436) (lf 778319) (lf 778319)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 98966247473176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 8781388844198808289288) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 828759099599880230) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 107212584484888) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 900822184887795740) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 846773496364531724) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 9003074054247129382960) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 927840490224205876) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228177935) (lf 7379508369780556333096) (lf 4228177935) (lf 4228177935)) (node (lf 1071971074416656526) (lf 93468420816916) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1135041812513980596)) (node (node (lf 99516071190661) (lf 92368640737296) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777815) (lf 1540280) (lf 1777815) (lf 1777815)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 9297996766251510611992) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953526449) (lf 1098979473275912200) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 9003083055948826001446) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 98966985670684) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 1008919572671741980) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 1062952875548573708) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 936853188446388286) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361898509) (lf 15033983072) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 9298167911833444024360) (lf 4362477613) (lf 4362477613)) (node (lf 44535388905489) (lf 1062950677062189076) (lf 44535388905489) (lf 44535388905489)) (lf 2056435)) (node (node (lf 711652314142883974) (lf 105562780467216) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716906541208) (lf 8265042167208377647162) (lf 101716906541208) (lf 101716906541208)) (node (lf 761931) (lf 127556100358206) (lf 761931) (lf 761931)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 837756396002066460) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 846758103201513484) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 1062952877561839658) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674763) (lf 10603749406) (lf 42334217674763) (lf 42334217674763)) (node (lf 95119232770189) (lf 7084360459103108497438) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 107761669537806) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 1071961177536184382) (lf 7449944113) (lf 7449944113))) (node (node (lf 114908697059465) (lf 1135017070347386952) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289668610479358230546) (lf 8265060173910305767468) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085556881) (lf 93469628776486) (lf 123709085556881) (lf 123709085556881)) (lf 16980549821)) (node (node (lf 972878684850667668) (lf 8265042144118633463824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911211163) (lf 1062926485121818636) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402717) (lf 8560036937906308562980) (lf 8389402717) (lf 8389402717)) (lf 3211559))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716705222821) (lf 918828887084204060) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 6493992581253686394892) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541313192) (lf 1098979475960266800) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552868493) (lf 837764092583575587) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 7379562407478526738462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 828759097989267470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846315699) (lf 8781713156148537688168) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 711647907975233552) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 7527136372163099492404) (lf 103916265447603) (lf 103916265447603)) (node (lf 120960776175764) (lf 130853293113386) (lf 120960776175764) (lf 120960776175764)) (lf 16913268928)) (node (node (lf 10478164980977407000588) (lf 6198817661073102192664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139101174472885) (lf 828743704423596040) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600517712) (lf 855785095276511268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 7527082313574408159256) (lf 417827) (lf 417827)) (node (lf 21475369022) (lf 846767998537875464) (lf 21475369022) (lf 21475369022)) (node (lf 1990819) (lf 8781442903887011250214) (lf 1990819) (lf 1990819))) (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959775243) (lf 900825483422728220) (lf 3959775243) (lf 3959775243)) (node (lf 128107668971721) (lf 828760197366693900) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389500973) (lf 882806693980307506) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124972175) (lf 12483584058) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567661961230) (lf 105564391079976) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 44535523156041) (lf 6493992585651732906004) (lf 44535523156041) (lf 44535523156041)) (lf 1693418338862825560)) (node (node (lf 810731505810817156) (lf 7379472327789397770256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 138551887888456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 15570763880) (lf 6510288969) (lf 6510288969)) (lf 3490065))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 8265006119719660945432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1071960074534895624) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 9002803834970951778346) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 107215269134364) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 7084306415907579953182) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 8781587004781436207116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413527748780) (lf 1062957276547874884) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 26939175837705) (lf 1008913531397734458) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 7527082324569524437036) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 1098981673104474132) (lf 6510223433) (lf 6510223433)) (lf 16846250171)) (node (node (lf 1261056275853262868) (lf 123154966773776) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576115755) (lf 9298167921729048674362) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 114362363281476) (lf 614427) (lf 614427)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 927828389891653660) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 93467883945996) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8781695107665167712298) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 1008913529518686238) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 9297969747952281223198) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 130851414065166) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315529777) (lf 1044949475376562256) (lf 7315529777) (lf 7315529777))) (node (node (lf 114910844559501) (lf 1135030264486920288) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213615283) (lf 109963242962996) (lf 133603213615283) (lf 133603213615283)) (node (lf 1008921229322190992) (lf 104464745218086) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 139104664527037)) (node (node (lf 1269787) (lf 9298167898639304491024) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 15838576723) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 8560054952304818077732) (lf 8389369885) (lf 8389369885)) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 864790088797028380) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 8707601870102859120652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 1062952877964492848) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828891648401546) (lf 918841537910636588) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485355) (lf 9298023791147809767454) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929465414) (lf 846774596010393614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679221)) (node (node (lf 12013756563) (lf 837748699420655632) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 7600977391653600460852) (lf 103915996995749) (lf 103915996995749)) (node (lf 729171) (lf 104465416306736) (lf 729171) (lf 729171)) (lf 3260675)) (node (node (lf 1279072873654419468) (lf 6862900447727854010392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1135012671898730676) (lf 96766150443016) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101305041) (lf 1044938478649671716) (lf 15101305041) (lf 15101305041)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 8560054936911655288840) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258149) (lf 855785095410728998) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 864774695835664408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 1135012667535654940) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262138234951729288) (lf 882806691430170636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 1098981675117740082) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7600770206283894702214) (lf 13423108168) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 401453) (lf 138549740404776) (lf 401453) (lf 401453)) (node (lf 53331750412361) (lf 8707628896098669903892) (lf 53331750412361) (lf 53331750412361)) (lf 206715971502168)) (node (node (lf 1677910023) (lf 6862999522521609830416) (lf 1677910023) (lf 1677910023)) (node (lf 9002857884217955877012) (lf 138552290541646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 12752224318) (lf 5973286937) (lf 5973286937)) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 9298059816646293913624) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681079912863791333380) (lf 6124958620587021942796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 855785095679164458) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 113254932701212) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 9297915704756752678942) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 846758103335731214) (lf 59928820162573) (lf 59928820162573)) (node (lf 909391) (lf 1071971072872398928) (lf 909391) (lf 909391))) (node (node (lf 10035389073414974177288) (lf 918841539252813888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751733905) (lf 112161729380396) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858317001) (lf 12349374500) (lf 114912858317001) (lf 114912858317001)) (lf 1711436586065756252)) (node (node (lf 101715094462613) (lf 7527109330774125920272) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104751532957909018) (lf 9298059838636526469184) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 130857453863016) (lf 2056413) (lf 2056413)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 837761893560287260) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 104463000387596) (lf 13893181639) (lf 13893181639)) (node (lf 860201) (lf 8707664940288851722288) (lf 860201) (lf 860201))) (node (node (lf 81000834017446539126980612) (lf 11275624488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 112160789856286) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 7231862345302922264590) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260282928) (lf 1071984267280367720) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7674638247921714299016) (lf 6641512492847125954576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929061900174174208146) (lf 138550545711156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679955) (lf 97867943788586) (lf 679955) (lf 679955)) (lf 2056383)) (node (node (lf 3959676955) (lf 10200776728) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 828739306377019400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810637) (lf 846773497975144484) (lf 1810637) (lf 1810637)) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 810737552788455440) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289417) (lf 12482723868) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 8560036924712169029644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 8707746005082144538672) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080514063) (lf 12080930868) (lf 2080514063) (lf 2080514063)) (node (lf 4228259855) (lf 8265060166213724373022) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967755) (lf 1062950676659535886) (lf 131405666967755) (lf 131405666967755)) (lf 13724936101522781798452)) (node (node (lf 29139004465171) (lf 927820693310242832) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 109963645616186) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 129754184122416) (lf 680007) (lf 680007)) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 9297870665461944008728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 127552476479496) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 7674701308757696561188) (lf 1925349) (lf 1925349)) (lf 3293509))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 104464276209814) (lf 7379472332187444281368) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115691405471) (lf 7010501413119470108680) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 846770199574429734) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111943) (lf 900827137522073616) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 15033171996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 8560054939110678544396) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 8707908134668730171440) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080497671) (lf 864790088998453300) (lf 2080497671) (lf 2080497671)) (node (lf 4228210703) (lf 94569274638376) (lf 4228210703) (lf 4228210703)) (node (lf 131405532684431) (lf 1098981672701820942) (lf 131405532684431) (lf 131405532684431)) (lf 139104664461493)) (node (node (lf 10182836931262867980292) (lf 7084261372214724771856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 109964048269376) (lf 101716973625493) (lf 101716973625493)) (node (lf 974871) (lf 104465550524466) (lf 974871) (lf 974871)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 7084387477402337886232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557171377) (lf 103366442156040) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564517) (lf 882808892198256678) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399556) (lf 89620801110044) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053944578863022218) (lf 927853678659469340) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7181295691) (lf 855787292689154060) (lf 7181295691) (lf 7181295691)) (node (lf 130307497500845) (lf 129754990051436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (node (lf 532529) (lf 8265006128515753967656) (lf 532529) (lf 532529)) (node (lf 5436465169) (lf 846774596413046804) (lf 5436465169) (lf 5436465169)) (lf 16980599027)) (node (node (lf 10268893319) (lf 8264952072126085890064) (lf 10268893319) (lf 10268893319)) (node (lf 106115288604825) (lf 8265006138411358617658) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 15973449838) (lf 15101272265) (lf 15101272265)) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 756691601501437980) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 8559928838321111941132) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1098979475557613610) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 756694358199435294) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292621) (lf 8264916051025648255006) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 12349194254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 1099008063799459948) (lf 7449976913) (lf 7449976913))) (node (node (lf 97316511015053) (lf 1135014321366990912) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446778294416) (lf 7600896322462261133356) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 127554355527716) (lf 123709085573265) (lf 123709085573265)) (lf 16980598973)) (node (node (lf 119309428007049) (lf 7600923328666862616592) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916399648939) (lf 9298086860234290741312) (lf 103916399648939) (lf 103916399648939)) (node (lf 137453719077018) (lf 6494001601647080685604) (lf 137453719077018) (lf 137453719077018)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 11543085084) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 130851279847436) (lf 15503777927) (lf 15503777927)) (node (lf 128108541542600) (lf 1044936280431722544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835723) (lf 11543085091) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 7379535385880762466334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 7674611224670521081870) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846332147) (lf 8781695128555888640080) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 7600743184681767469072) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 8264979113515059462196) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832672917) (lf 114360618450986) (lf 14832672917) (lf 14832672917)) (lf 2072801)) (node (node (lf 12550627467) (lf 927825091356753944) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 6493893499862860808200) (lf 139100906021045) (lf 139100906021045)) (node (lf 778271) (lf 9002803831672416895012) (lf 778271) (lf 778271)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 6862999526919656341528) (lf 303139) (lf 303139)) (node (lf 105565935583390) (lf 6272640657369000624136) (lf 105565935583390) (lf 105565935583390)) (node (lf 1925315) (lf 846773498109362214) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 774702701744513048) (lf 92919001325701) (lf 92919001325701)) (node (lf 3959791659) (lf 918836583665713180) (lf 3959791659) (lf 3959791659)) (node (lf 128107668906181) (lf 7674638245168773726220) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501035) (lf 9003083061446384140336) (lf 8389501035) (lf 8389501035))) (node (node (lf 113809185431691) (lf 1008905283517022260) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600039) (lf 7527082322370501181480) (lf 7449600039) (lf 7449600039)) (node (lf 1071971074416623758) (lf 12349243412) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023543)) (node (node (lf 10268876933) (lf 7084306408210998558736) (lf 10268876933) (lf 10268876933)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 1630359) (lf 12752191550) (lf 1630359) (lf 1630359)) (lf 3375377))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 7379562404179991855128) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 882808890184990728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 828759099868315690) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 1335324) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 1135020364117164060) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 1071960074803331084) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 1044939579503476798) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854089) (lf 16912769148) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 98967589650476) (lf 3288702993) (lf 3288702993)) (node (lf 6510223437) (lf 1098979474081218580) (lf 6510223437) (lf 6510223437)) (lf 2056427)) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (node (lf 105565532782744) (lf 8265060181606887161914) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007709) (lf 129755123646526) (lf 1007709) (lf 1007709)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 864777994168942620) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931077) (lf 8707529812508821061644) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 1071960076816597034) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 13087522846) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 7379508364282998194206) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 114358739402766) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 936856487249707076) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559503) (lf 1008918479804039244) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289920812058490978322) (lf 8265069181109560524844) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085524113) (lf 96768163708966) (lf 123709085524113) (lf 123709085524113)) (lf 16980484317)) (node (node (lf 7969822186296669536392) (lf 9298059812248247402512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 1507411) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321693) (lf 6494019616045590200356) (lf 6510321693) (lf 6510321693)) (lf 3162411))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121808009) (lf 1008900880973791260) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 828752500785184780) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108407095464) (lf 882808892869345328) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112711552835717) (lf 837764099630121004) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 7527136360068471586846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 846773496498749454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1126035163149394098)) (node (node (lf 12013707411) (lf 774698303697944592) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7600923348458071916596) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184308372) (lf 134151828045866) (lf 134155184308372) (lf 134155184308372)) (lf 3162371)) (node (node (lf 1279072873654468628) (lf 6346391613663047041048) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 139101174472877) (lf 90169080578056) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348696) (lf 1044936279626416164) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 9297969744653746339864) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 8560036922513145774088) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 9002803832771928522790) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181131819) (lf 918839882200645660) (lf 7181131819) (lf 7181131819)) (node (lf 8560262142083443769540) (lf 846774595876175884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 1062950679075455026) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 13087752250) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 846766899831537684) (lf 53331750412365) (lf 53331750412365)) (lf 206716105818216)) (node (node (lf 1237015) (lf 7527046280379342618640) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 123158993305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794713) (lf 15839199340) (lf 794713) (lf 794713)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 9298023787849274884120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 8560226073697495678984) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 828760199379959850) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 109964249595932) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 7379454321087469649950) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8781695091172493295628) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1098986073566904388) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 900825489529700416) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766697) (lf 102266124582956) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 91270471270436) (lf 53331750363153) (lf 53331750363153)) (lf 2072701)) (node (node (lf 1261056275853262856) (lf 138548129792016) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 67624193450035) (lf 7527172407557188288576) (lf 67624193450035) (lf 67624193450035)) (node (lf 1007643) (lf 127557308317776) (lf 1007643) (lf 1007643)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 1008893184392282140) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 96766418878476) (lf 5302198343) (lf 5302198343)) (node (lf 860263) (lf 9003074050948594499626) (lf 860263) (lf 860263))) (node (node (lf 42334217805837) (lf 1134996726899245086) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 102265185058846) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 134149948997646) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 1062963873886077008) (lf 7047094321) (lf 7047094321))) (node (node (lf 114910844559497) (lf 684626310076760080) (lf 114910844559497) (lf 114910844559497)) (node (lf 837768498751226002) (lf 112162266251316) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008921229322158224) (lf 127554489745446) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9335178535360133824700)) (node (node (lf 2080612379) (lf 711652306021744664) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029082) (lf 5239505895649074839560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843421) (lf 8707628904894762926116) (lf 1843421) (lf 1843421)) (lf 3359023))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 900818886352863260) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 8781388846397831544844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 1071960077219250224) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 1008900885470511148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259879) (lf 7600959365160463040542) (lf 4228259879) (lf 4228259879)) (node (lf 100948774286038799349235726) (lf 855785093800116238) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389566565)) (node (node (lf 801725406134829203) (lf 864770297587531792) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103915996995733) (lf 9298077846437966217268) (lf 103915996995733) (lf 103915996995733)) (node (lf 729159) (lf 107763951239216) (lf 729159) (lf 729159)) (lf 3293443)) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730668) (lf 12349145096) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 123709823844560) (lf 1062952877159186468) (lf 123709823844560) (lf 123709823844560)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 828759097586614280) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852630117) (lf 936849888703545382) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 878307490654584856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837764100167843978) (lf 918844280247222300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769480) (lf 936849886958714892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639725) (lf 7674701316454277955634) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927820697673220230) (lf 13423370312) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477609) (lf 8264979106917989695528) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 6567833605142233874452) (lf 5436465225) (lf 5436465225)) (lf 2056315)) (node (node (lf 2080563219) (lf 7084360451406527102992) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424645268) (lf 138553498501216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729113) (lf 13154877508) (lf 729113) (lf 729113)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 92370185240710) (lf 7600977376260437671960) (lf 92370185240710) (lf 92370185240710)) (node (lf 11953940559313576148996) (lf 6493893502061884063756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 882806693443436586) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 113262784528412) (lf 11476885643) (lf 11476885643)) (node (lf 11068532859376786292748) (lf 94568603549726) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551661581) (lf 90169483231246) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 1098992670636671056) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605750796) (lf 927847087293972544) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446778294416) (lf 123156845821996) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573325) (lf 12617809956) (lf 123709085573325) (lf 123709085573325)) (lf 1711436586065690716)) (node (node (lf 101715094462601) (lf 8264979093723850162192) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957843482) (lf 7600977398250670227520) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 134155988795496) (lf 1810587) (lf 1810587)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 864783491727163420) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 107761535320076) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 9002812845468741419056) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017453136398098442) (lf 900827139132686376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 113260301500446) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 8781388847497343172622) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385142991847472) (lf 1099005865044639848) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 936845489248256140) (lf 83572547584016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1089973376418857106) (lf 7084387492795500675124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443449541) (lf 12349423658) (lf 16443449541) (lf 16443449541)) (lf 2023663)) (node (node (lf 10671579283) (lf 837753097467166744) (lf 10671579283) (lf 10671579283)) (node (lf 106115557187765) (lf 7231754255613330292744) (lf 106115557187765) (lf 106115557187765)) (node (lf 2072797) (lf 7231916400593078714404) (lf 2072797) (lf 2072797)) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 10939924496) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160329) (lf 12885426204) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 8707610877302113878028) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 8781532981377116962864) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 12080144436) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485327) (lf 9298077834343338311710) (lf 7449485327) (lf 7449485327)) (node (lf 114912858300559) (lf 855787292823371790) (lf 114912858300559) (lf 114912858300559)) (lf 16980549875)) (node (node (lf 15944596496389) (lf 1008885487810871312) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 112162668904506) (lf 134702322573461) (lf 134702322573461)) (node (lf 974931) (lf 130853695766576) (lf 974931) (lf 974931)) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 92369177608216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592315) (lf 6125057697579801018376) (lf 4362592315) (lf 4362592315)) (node (lf 1990885) (lf 8781532974780047196196) (lf 1990885) (lf 1990885)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p28916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426e36f884b909a212a849c5e321254266224856a9edf177c3848f6ea12f10347e150958bbe40e218fc31f0835424e828903ca123066c83cc4031f93179c7e4486ba0f221aa7e8c5e7064a03f47e88416a11f3f6c3f4508d8baa06048168ff70369422e0c9818b004542260f1820ca10f1be47ea508583b640b2841c5df0ead420606981eca0ff12ac2e3507d87fe3fa283dc5c309e141e64368858a0ef1ec441a8872a0eb1c8c839c6f90e7940be8178714a0e316940e6506f8b7a16fc1eb506d8f7a07ea835c5e3207a41a641988350fde4112833c5e320ba40f2832c17903dd418e2d2900ca0c30ffc20a505f81a607c282ec833106a1fbc82dc403082941662f18fcf2079415e04b8f1ca0ab022403e80229fab178c2cb85cd1fa91f8643687e0a0a71c443898616a0a33f9c20c504f8b4a15ba826c65b1b29412e19a8d708fe31fcc3f8481d909a207277acef50b6a07c2824c073036d411e3f59045866a106a821c0d318c941061d181c8a07f1be438c503d8b2e173c2f7503b881a3bea81cc1910add40de2cd90358cb61c6a2f5c5950a6a17aa819c1151e1940c67788022a05f160c23d502d830207ba815c631046540a62ca85370bd9409e2c89025880e3bea811c5cf1fc13fce3f387ef10ee20d43da88331fe607ea810cfe1033620dc0fd87bf8fe61efa80fc5d90a9a17da80ec5cf0b323f840da901b905e406642e87a29f933f240fd501790da21ac39f50158fce1fbc43b88350f6a20cc0fd85b10bdd3fbe7f787b4a027140c3614fe58e5a1bba3dec7bd1fca105a808c731081a1d92807c1150a1540362ee856ea017110c2b550099afe356c1828d4e9fa31fbc7e881fca00f18ac3565005894613c2801c0c502b14006193841a9fff20d44194ffd82de0d5a7fdc1db03dd3fe60f78ff78f561e82781cf030369029e0d584610b2502960528007014d3fd619284169fe715ec2f74ff18e461cf27f7c87710553fb619a8d729fd7078408682049fd310547f3c8331fcb20d43f74fe383c63bec1eb81a906b53f862cc85ee9fbf0c9c20b4fdd88ba127a7edc86d10d53f66069869318c93f5e43688029fab1cf42f78f159e2a21aa7e9c6f10e793f4641a87bc9f9f3c5c0f747ab90da1eaa7e6c06b02813f2e419883510c13f2620a87b510ee1f9a7e3c1ef1f8b1ed443b87a89f87069477d4fc183c2081a112c03904493efe2ee84430ad93ef605a8f488ca3194432785929f77010c07b4fb990c23ede41a87a69f6b1f643e04fb38c5619a27d8c62d0cd13ebe31586ae9f5b051c0784fab8cfe02d416882a49ef7191c7bd40f9817e171a07ac0f5001203e27d4c67f05413e9e3a883f69f4b18e43864fa38e9a1db27d0c11b1f3f017c2c94f9d8f36210c3e24f9b8bae15ba7ccc0bb05453e5e13d83449f2b191424c44d38b8e3bc426980f69f271f3c3e04f91843a0dcc374835a8ffb20a43fe4f8f81ee135626a84e70b8d3e3622f849e9f1705bc02181949f13134c2e34f8788c2008a7c2c6070bfe19a221fc431087d3e0e055812b01b13e062d185929eff19e43564f7d83ce07940114f7b80c209123c4c8670f111dbe3b780049ef307941eb4f778c6e1ab27bac6870b8d3dce218862508813dc610b8049071a08e27b7c5a30add138627084d10b8d1f6643287d89edb17042774f6b80c6164a429c0670b251bf621884410dfa1fec42188529ed3085c02282df0461210603082428efb1df442047cb90ca1f2a7b3c217009a18f411b461f8c3e10c401984bf08813d9632086689ec710dc03185070c9611a27b0c6ab1ebf19ec33e85c69ebb1d343864f5b8c8e19a27acc67f05453d5e0b3834c8f3b10d4026863d08a51de60c287790f391f3e43287ce9eab19fc35744f38bba13a2276c4f30b7613b23c6c8290f193d4e3c587f990aa1fe27a8c6e906b93d3e10b804d0c7a08d241fc83f0f8721543e14f4d8c4600d41144f4b8d120304152483b8fea11023b9c773107617e27a4c68505453d1e2eb86b58b4217da358c6b10bfa1ad27a2c78f1e8721dc3da41238c5e199a090c1210022048a7a0c37307553cfe295865b1dc934ce6fa83691a653cf614482810c62199a79dc0c10b8d3ce605d867f054d3cde20c885b10ba1faa79ac65b0cba2ada799c85f1e632134403466f8b4e153c2fb466d8cde17ec3364f2f8b42164a605c2510492302a796c53f1e5712ac2854f298422083c1098dc4891f123c24085929e4f1a143614f258d0e0a8a791cf230dae1b547604f239cce1b447344f2187b63c7e39a87330c2d1a0e780820d09430784011449b8942162424d46818d061a042e34f1d8b56074278dc1e101853c662e781ed0bda3c5e3d58f1590da20b2789c693173d3c4625985109a87350c1368d769e1f31441368c56903f085c10c82868eb3164c3ac85c68eff1dfc40f4f0d88ba12ac29e850a9e1711742874f0988ba150c2854f078e561d5a782c685054d1bb6303860d0dda1b0c3b24f038f6a21dc3cf43d583b60ef20e9c6890b8d07260e9858d03910f4e1ea85c507a53c060d481df04193bfe31686668d3b1a7435186169dfb1a7c35286169df7078c1034ef98d961b1c76d4ef78396073404a83a89deb172c29884c29de716642f54ef1816602dc2e34c7382de0d6a604c20f04492f7e604803100562f7a604cc73004e3022777c04301e5) (ReplayFast.packedGroup 6 0x461e32a90fea30b16d40fc515d8cf21aba405c0d322b91dde3bb86571015460e0238452a303161c779517f88ae03fc42a917da1aa11ea8bdc4c722f316cc39c51778b3a1bc42b9843b22a3454423b51758b8213c28b9c041013d45c606284f0a2df131c8b6c8110f5d45ae02b809ea2d3027c8b3c0130329459640e87baa2c71c9c2e35161836a457e2c38718a2bb174c3d587ff03da456e2da84c28d3b1a748acc4ad09d1455e00c8194a2ab00ec275515381763d2242ac7b9103621523bfc77f10e545462c281b6a29f161423b514d8d1a1b7286dc6f121b5452e34085050969452622e850aa28f12bc275502f8cb640ba8a2c5830e29450e1948140a28318cc356513f895a171a89ec19b03ae07e289dcf43105617ba89cc5cf0bde075c41591379e8607e289acfc503f144ce41685eca2631af4897c4f50db244b63bf884e9faf11d47eb84c0a24b44943b2512b8352008a894d0a30e79449e34986dca24b1adc27d51238d7a216a890c63908a5447e2558508a23b1af427d511b835205da88cc6810d85445e07d84f6a14f429c0db51158ae61e741cf51138eee202a888c62f08a5443e2ea8ff0a05b40b438a5101901a4074814843b0de215ca85cc04d0c7a08e281ecfcb0be540b62c18474a053196c38e501da1aa203432d90caa02b167c2f950058d7a13d27f9c4a509e920a63d588289f5315ac2b7819308a53d5e02584529e9b037411d878a9e33115c0858854981705e480648778de21ce2436c03d008215b2433c05d0b2521960bc857090bb146434984c109ea2064407485b8bca401241dc431107521562f29100909b169485c48438bc6407241ec5e3202920e62f18ff28dfb189437e48358bc63c62376c6eb0dd920a62ea902c904f178c81442258c520892412c5e32079208e10d8fa8902b093c6054215842a3d5a3f9c20f1e9907f62f381fc8be7178c2f9434f842a0d3a1a8c21506a10d3610a834c8533084c14c443d886210f2220c4310881088e10782228453083c11444f78bca13da2f8c5e30be108062f3820083f3179c0fc41ff8bce07fa27dc5e509f513d62f284f489f3179427c4227841e089a3f1c7f30fc516e641a85b88f2b20d43ca47b1906a1ec2404c835101108ee42a823a8fef219c3fb4811909a20523c9c84d0f25203642e885a8ef721b43bd47ff90da20423eec86d0fb91f5643687d48f3321dc3cc416990ee05a23efc8770fbd1f5e43b87d68fcb1f943ff478590521e123cdc8430f3517e643285f889532194254476f90ca1dba2fcc8390bf1202e41e85f88b73209c2dc4799904616e23bdc8250b7112a640584a88eeb203425441698f3205a2002c77b00091dc63ba800484771dc40024211842208ea2f5c5e30bd53d763168f5c83f7179c0fd45ed8bc617b2886c3730dd2442e0b9835aa017168c2ee900aa213069410350998bbe4262869c5ab21a53ff610e8ffc9ee700dc7b94f7b84323dea7ccc21b1f31210610c88409f7b086c7de4f3984363ce27a8c21d1ea1441e3268f269e4b086c7924f0584363c1211cc217047108de10b82368467085c1194235842e08d2118c2170461091610c8244853f086c14f42438432090a120c219048108fe10c823e896b10e425a4453886a114a234c43708d10a9e10d82a68543086c15042a584360a92151c21b05450d7610e835c86bf08741af435b843a0d6a1abc21d06ad0d6610e835898e7087463950f58b4e43d27f2c7111fc93eae10d8faa9e97086c7a551058346072a881c041013944060fc85b509ed43fe22e8545093d3bce2cc85e3036e406c77950fd895613ba877cfeb0045426638290988f4f19843d347e18fc21eda85cc1cd03a2062482a48338d2620ca811c5d51ff5201636f90b910093f864398817906a205a7ebcfd7102120ce35b86d88f47178c7f08833105e20d442e88610f46431a403c5e320451e9e03b859f21de161c2c181b70f4a1e9c4268835100e218423c871d21f710ec378856aa1f304340888022a18f167c03b8661218d43de2d4876ca1eb17642a485f6a1e7126c24c862d0c8a19a22f7c5e30bdd43c63918fd4a1df167c33090eb0e36161442f8861109a20d440387a708f206c4876c43b02f215b2875c59f00ee1984874c1b71f721c6a873c8590e2943962f3819b03f5438e28e90c0a1c314d436f502b842e40aa86fc65d0f6943761ff8416a1b705e42b747278e521c9c30b50d98a8213a286bc5bf0b8a1d5a86ac85d10091ece3f987b2a18f431c0db50d3834a025c0e550d19f961c6a867c0d318c143361918e66a00b1b6427a868d2009432e23a85830e35403e22e8545201d42562d29094a19303ac011506d8bce41b23dac5e708321f9c3f5887710ba1ed442d81fb218f161c38d50c58f561fa2861c8450dbd1e460a0880510ba1e42860c45708f542fe40c878ea103174c84050bd8dc242ee42d90b990ba212285bc36703dd1dde00288290eed42d62e781d72043179c81050958e1242527a4c21b1e9142ce0cd81b4a09f177c82750b183ce42be25785c6a15b26440698b3ca1570ea40e450a98b56025c0b18161016203dc02380430932163c0e550a788f6429679887a4a137426c42f47978fe61e5a40cc87710313d6601d80f08373086c7ac41b1837215ec0d850a38b6e16bc0f750a1a0321faa84fc0d30a3604fa84ec7f10835)) (q (ReplayFast.packedGroup 6 0x3462950cf1703e144ce3d5913286330a3c18c529f8d0a0a8294ec08f0106008a94dc2531b8d43462cb865d21a217ba94cd1f521090c6618c8dcea4ef09bc118524b9de249bc078519d822a1b0a8c0c6370465453e2e980d703e507d6326919c83d707ac2d881f4820b0e9c1d081051419407627c85ad0bd93bd60bc9278820b04141d08a709de7172c2f648ff8e86171a47dc40b21f11e062e5852f0bd904161d08781020a266a405c119022e008a0ecc047016203ca09ec42d1ae504163b59277100e20b43ff87ab0b9e04141d08ac90a76453c5ab80d31dea173c403882d105e23ec47f914f16ae07640bc88370f2e203480e85bf0bbe2d744058b5500e604f477980fb032e0812405c807105e406440685990b4615c4378871d0e3243c432a858716a206dc812806b24c5076606987ab03b2202a8a7c807105e406486a880d0b9e16642ee914f203a05e494781b10b0e01cc38c8b550de2402a8a7c5990876110c5aa8073229e3bca80ec5990ada15cc2d186f116aa1c64039918083b3406494781ed244a06c40cc819d03b2186c0378073203948ae05a80f29deb10ec77a501da3fa10fa480c219042e0a123c0c33d0ed649dc2cc83a1203a065c2c3924b2456081c105890111fa29c42df85c5022a044487c88071066022c417880d0e321c6c3788655050a1e0494bc0490ae540761d081051592102c3b592770b32240447e8a7121f2201c421882f02f2203494b8b550cb61c743788535203a440421d85bf243215c294bc08b0b46112c2b685710b7e1bc4103871d0caa498a94ac049009a15b289dd0d10bd940f6301800d0c2a0654386856ea05319043338fbf8bfa1b0a419c2450e2619343b24781867a022c2278047089615440b141058ed649dc2cb83a70742108c506810516aa14d432d90350be61c3c4178831101a4074912884b0ed240a421d817916ba1bc42b985bd0bba1d944198b56820b0e840fb83a7141a492c216876b24ee165c123878116ae172c89d81048f03168c7df8179108629c2082c1f72496165c2e5852f0bde3bcc4179019251e00a40fb924b14e2075c0bd81f901fa014c07d806b08d623fc47d899b00f605842a2878116b204143b750358b2e14d481e9034a527212c36e522fa45e20b2948c5cd0bd9240e10e821b07a6240a852c59f0cb601cc0db90a508f94a3e2cf81b4a51b16cc27a528b8b42175c94286e918e64a1a944c6330e194a0e2b592830add4a1e38686390ad94a162b7856b02de4a0e0258194a50316f42df83d88dcf1c9c373452d8ca2091209ec0d30a5a04f293fc55724f2155293ec58f0356142c93dc4b3004549e62d18fbea4ef0e845ad52758cfa12d2939c2f91ab149c63028666a4df010c023856ca1f3497487c926da4ba082c10481ab094149ae045807f004548b6022922ca4d316642f752678b8213a2932c1e30411498e2c6858f0939498623281130a15497e6c28d1106c634fa92ec1df0352081a8e8d1d10879446e0ef911aa4b706a481252598e3221ac3a05257833647fa92ac82d100d494e2818554a4a3145c927c4a509f1493607e8329027d492e0cd8ac8a25706ac89552498b4e153c24f52478d261c8c39f5245896a171a8f9d1f30401490e37c90f08b7316e44395241824a151c08d523f8e5e1d923e1c7c30f1548f634c873ea46f48dc91f923d1c6148fe15582b7190948f61588c8ca46f377491b8dd2a4770aac15c8e4ca4730acc73a5237855a31c291ac16b035948ce0248f038c7608e224ac19b1e064392242c495090a164a918c6450c86164a917c7ff098d48869108da8a45b18dc1708238a457066c2058ac8a453108c6ce52278e323f2c2f652258b3e203480c871b0b0e06d2792c3d71e4a0f4a911c009054548866c283651a7d487e16881b8a43b0cdc177521b853a185a90cc58d040d485e0ed85d503e1485661c8be3026a3312909c53b0be148462cb8834a41f173c906c5972371482e2e788251e2e4692904cff90365481e29880d3106948168c684faa407191c12252018012027a8ffc181108547f63f28004a3f7011407851f98176008a3bac7730ee93dde33f8f76a3ef408c8facf17100d47ce8b284faa3e302d415151ef8872171a8f6c43b09d547ae35e84f882830ca407e8140a3d3195436f51e7895613c28f2c5910419478e34480c10545478620281fca3bf18dc8eec0450471199633186650c2d476e39883d6a30b03fc8c284f8a3b303fc0fc51d783ba101487251d58d2629b28e9c22923a31f943e451cf8d821afc30b51cd8c6a114a8e5c1e1022e08128e4c81909ed471e0eb81faa38b11a42c9473990d21ce28e1c7230f314706406871aa31346240fc51bf8c5a3bfc3f1c6070e190ef61de87e310e946f625784f0a37746948dccf170bdd46de7ff85ee8dcf1b9c38651b5816203c28d9c7310ec946c622e8508a35f3fac42651ad8106069c0e551ab8cba1c72894c7ab1fb644a2816c5dd201a15b4378843b205946a62d984c6a34f203486a902ca2f31a4c8bc84c0a34b075c0f751a38b1616440e551a18b2207328cfc5c309dd46760308244a33745d43ab46758cea1e62081c78102061dba8ccc68d0dc1465e7f785eca32b02540e451938d1a13c28c8c4fb025e1b7a0e7c5890b1e073a88ec4572239463e2c881d0a31b2074418518b834a07428c4c58509ed) (ReplayFast.packedGroup 6 0x17f43028668a8030e1c9ffc049046d4ff618e8d7ca7f719746ca53f9a4623eca9fbc23f048201943285111a22246fc9a753f58b423e6c89083baa7e712344368452a7e31b2475e53ef81820a9a9f6c4611f01132e10b821b05c9131626285ad09954fae3849114a7d30a2c14086471dfd4d6e9ad8870a7cf1024217521d84564872586c65d161944462459110a7cb05bc1b8835aa7c705bc1eb4ec59cd23b143678ebaa7c318d433e86aaa7bf18dc11b53dd8cfe1aaa9edc62d0fc619a29ecc6050d554f5e230808709394f562fe860d0e194f4e9e39288a7a3015c04e53cf85c21ac298ec63b05aa4c729e6ce691d821b3476247398e46470c39c53cb85ba1ac29d7c6e9275d4f2631986350ae54f1e2ff860d0d554f161948d70a387179c8e153c388c2127a9d9c6f927654f0628b8ef2a77f044c0b053bd85360f629ddc63b046d4ee62328510a76f3c547f853b5845e0bba9d9c5970bde20bc406901922c14ec608a8208a46b117491a53af8c761c329d6d2df247e1aaa9d5c7311e760f6288ac56f0b4644529d4c05b04894e9e330847ca74b0a3c1df53a38b9649a280dd0b3203649a29d0c86d039521ae4358578a73f0c9c1ff86bd08261b7c42587eca73b07747e8539b882a3f243f485b71fb641ca9ccc5330d7a4e5c8969126a72f1af49275395a11e105a9c9c0070012046a9c8c5a70a863f723dec0fd08061ef40ff532986624ca29c7c73f235316bc8d4538d8df243a6349873a9d97167c8744e9b9d9639341da8e9aa7170a942fe8238a71310dc2c953878bbe1c94778538581c603a401151058b4a062488253839f6618ac9884177834605da8d0c58b23414e060d38068a6ff1184034537d812e4d4c9a2537b8b56072c0e6809b07514de645888af0045298632d8a608e2f06449bb45798e2e15e438e51c383ba470a9bbc3a523294dd61cf83950dd20d7a465c8cb119e008a9b9c1a7010a072a9b8c09b074a07228a4c54522914dbe1968412a6db1c441ad536b8b4e150c2fb4f338ade0eec378843b0e3a3ccc23a52cb8a8e17dc2c4858d0a16170c1024f239e464b2a923c5d1248d417e2e9905ea357167c8d54fd188063f4299bc67f266d4cd61d09334a6d318b47b25239835208128d2c2ab247115762e791a482d315740b444a9886612a278dc4b31e354b2605a92c8a4ef00fc93b536781760a7a112c20f04494d960d29024877716841dd5233872648ca84cc5a321314d8e1aa8fe4a6c30d241e0828d05d60dd4174535f8f7a07f293dc50f0a1a119493d535d8bd614d4418935b90961b829acc51d08ae13d28a5c5c7017a452a234c05d090611a242ec4a50ba221729abc1e30e5617842e3514380e6450a9aac54526794d2e21a84370c1218042d1934aa6a718243008668a6a30e8c217534f8b42175c2b5534d886a10dc30486010b4e153c9a5c4970932026433453498a964cf29a3c4350c2618042d2856d0ad606443864de18376164a6e6cee51d021b247734c1784de08d2450c65b114123fe21a84390bbe23fc2b548159806378440a8dcd04aa305a9a2c435086e16ac24e5343879a171a9a0d33f1c8a0ae4717533f85560acc734533d886a10dc99dc0970b561262708cc8b19460abc6414de19806308c6f0824b1c214ce6138931ea66f0b24357533584560cdc1455333863a38ca91ac10f0966142a893c533224d0eee2eb856c87730eec2db83b88e8348d40b5800703291cee39d85af0e814cc62f88fef03f940862d785b720414cbe0358142a65b087410d83daa43f02d490f532b82a20cfa994c31b160d4c9e00680f6a64b18c411a52b1808a4ac2991c5fd04694c8605a829ea63f18c498ec04504694c6e323824086a31b8c1a8531980624c32872c1dd21c94c5e3188277007e08d298ac07b26271e143e353118c0a1aba987c03101564c3606c8228a1d3066c874530b8c9a0902984c061047d4c1e02d8242a60b016c11f47c3874210ba2a8c46b0aa103663e180d8a60717f4153530184ce016c97fc64d04854bf602a8210a5f7049c09052f9824e03ca350c6a10c2d4bde058811ca5eb02ec78252f383ae173c0f652f18b2e17ca977c64d10814bb605d80610249433632e90cc81b700cc21e8f5301b54bae0158c08a02719e43269012a5d300c460452e7891a1e72972c5a9203d4b8e35e852309f14b86374835aa5bf19e43554f1b822e3c6a8b1c5e122c54b760b680b900454b6e2ca9290a5b316542f952d7945e402c51852d580c220ca969c59b0cb6469a968c5a50112063c0e54fe98b9e3fa42f752cf991a377415e8e74a59b0104317849308a54b2e75d8e650da63ae2594c65d0cb62ca26e0cdc11afe1b4c6de52c9859a011407b52c79bde30a41258e20a527165c94985f2a537212c4185293a52620c2608c46b0ccd298632e8a60961b196c5864c039806095c128825b17fd300e6018259049a3042601d29b18054b1600580f2a587392c6fa82ab1ce54b066fa8cab056e39ca95fcbfd1aae092c6a352bd8cba2c1a954d2bd255232141598c70a5530ad495452bd995a37dc1588e4ca577245448b9052a57309341288ddca56f007400780f6a56b196c4a552b3802a005c82952b18c6e08d2957c94b0a3e254a856d0ad14cd4ab63cb8836a55718ec11952a9857a374a953c04504614a9608283aca547465c0fc4d1986ce))) (q (q (ReplayFast.packedGroup 6 0xa62d481af06c2175c0c8871727ea15bc336800b10da4a54381835f03920e1401447db88023fd21a6ceff0045061634a8dba809f1c743de85a91e8e175c0c881850a924d1c1dd8731089e13342e3804f03ca079c0c8856f069a07340d39378869b0e941c287da809f07940f38f4703220eec26b84d90b52175c2b785490a7e15341d981f70baa25941a681cd034e013c08e891d281a248c32d80ff19a10d361b083851f220e246c28d111b4a316c69f8167069a0af47da87f292cb07547a385490a7e153428989b2830b1ef438e8361035e0ecc0c88f470bae16a41dd856f0c724fcc0e48385220a3e4410a40299b0a2fe46888d3f1b46059c014861d04b206147ce82268fb719b45308da2842b36145fc8d11042a059c01487798ef21f6a3dec7bd12c93f4635e94709723428420d496781a207c23dec9671722066c7a3854d0f7a25ca5c8c9670b3e3d1c29f854d0a26168487a85d528ee05e47cd86f103ae066c4d990a528f22e424b3c9dd1e8e14fc2a681d71fa228e44b354838e2a215c42c88191fb613dc2d9873c809f079c7be908b089e21b40275423865a106a8e0c6950e7525968e08965150547068e08693033617442019422a90319746d1539da4de03ca9c7c45728c6042c42a535f889621b4937804fa52a013a8e0c96513b9424634985d501a614cc0f88fdf8f5e1ecc4088875271d28e6201810b064e4d7a4b2cfdf03ae42447a385130bae16842ea81d72382259419a841b0fd21fac3d59463273a28e40bc936b1f3628fc3789478a383144c2a3854f23813f7e2018f470a261a4c53c87e91fbd44c625284570d2644c2a3bd0b31fee4e72a32c59728dd4e760eb9476a72b147c36f4f378886168c7c3808109312d8e221849a96c33cdc2bc4a7781da058a38ec71d28b520e641c8fde90b7115c42d49a58e464e5439e471d9e8e144c53b94650e3a100c5b190f50a9a14fc1938b6103ba4e744d2935e96c32d844ce8b650cb603f435e845728e142be19a80ff26bd2d8e5b181dd273a0c9c4d1935f0a8e042c5ba471d8e3a516a77fcf7d215d1c76201873128ca1c7477f85d921ea1bc47a3934f099a171c0ea832716aa166c32d87b49dff519453b8b568e8314fc2fb471d94ee51942018b570bb243d439881f71e8e16842a6853f1dfe1d8c38e940b281a46fc806856b28f61334333804b0b8e48c47be81a70e811c760fb812116aa166c32d871d19a236f443187f105fe106277fc1f7024236cc66587e31dfe36b432d80fd134151fe2a78f46a8fb16a42fb547b889a4d3aa3cc33501fe106c3f387eb1e86203482381f8a8cb5194a2d54778baa07baa3ac5b30b5a41caa37c5cd0bdd519e2e692278b2e489aa32d09d28de16a4a3290f525ca17642fb851328cd51ce3f5880d0af1519e5ca94630fd6519c4db54718dbe44b427d546fa13a519487a8f470a2615345ca89b7144a066c8525465a13a29dc5cc541d864e1b7a84ec40322bd0cc6a248331213a218a9cdc65b1b45496636191b2a2bf1be420a87eb101a411c9cd85b11f91411e2bd915e9e67518c82349b3935e3ccc4d951c194723ccc51f50fb8b0e47027d2c56d1f4a15ba4d2c10b134929dea2d941d21f651943498f470a2629dc4b8833514f21fa4201841694f31ffc7ed946b24b21cea53bc6931e8e144c2eb85470cde29e453b84a508ae44c632d9130a1f75074a3290fb28b551b620181fca8d7174439f85b3098151a683b81f0a88b212c43850fb83ae43ec862899aa1f73d1c28981d70ba2151c2a78b5916aa3cce22b865b0b36175c2d090fb1e655076a3284030df25074a228414a11b075c0cd859f211951163f5857b2889519e2018ff4a8cb516c7a385a10bae144c54481d70ba643144db854f0a8e2e545ce859b0cb6518c22b8f339e661eb483250c58ba6034c19a81f1218a106aa31c65b0b36203487d8583206d51860eb8fd0a8bf05e40e5545d880607eaa2dc4110ed951660eb9090a2df034c8b7905e9ff33fe494754578bd21db2a2ac3fd08312146370879710a12c8e32e865b1645514e11582eea8a3069c9f6544fa88e171aa20c0fb288151367c3849ca47b174491e544b8e0e1c0430b54498cba15e2847c4011fe2423c20a54478e624eac1ec84b58d1212d2a22c80d22bd3f5e22b8fd6a887211c37044c9a4b21322a20c31702b150fe2fd86c2a87b16847cd543b83361ef27c3c4371f0d45ee3ff8fdb22f550e621d84c4a86f05e41dd54358b4249bc9fa54339e86475aa18c7890f0543ee40690d50e3a43ec23a542f8fd61062a16c53301aa1a5c263542b9e8a04faa14c54724c142968528fb924b310ec378934e9f73167c039865b036e3ee42bc47398a8e3d1a2bfc5d124b21cec2bf886f101a1c74a1484a50e72196c5d054298cb62ee2a13c62b0ccd509637891aaa84710547e494218fd216dc80b541f8e261d923dec3250f7950762e8939aa8371c1435287569e17151478554198cb614ac36f51658a32042c9cb42018a32042c1009165272d42ee2bc90bb0db1505e25288190f3215f47f954158c06185438647e38bf61f8aa09c6611b290ef61de8ff0a8231804309870c88c70914231864d0a21503e3288242a7b317ec9ec540d8c06182c333540b8c0218243335409a462199a7bdc2811ef60a2aa03c6030c16086410b86670505501616486b0a807) (ReplayFast.packedGroup 6 0x4dec2b7856d26e6065c378843514fe075c2f7882b105e3d0c40681fb0e320ff485989191efa1d34849538f820607b41d481c902f2172c2cb883d237629fa8c7d38f105543ae2c5918ea167161c59381fa83db06d484a8103907a286c0da8767107a2e340da948d03da040a593c40516f52c2e20290b48207040c41e81b5170e152c93c900b26961c24483869d07621d346c64907801a007c0ca4103a92220f40818a1a8f3f3bc407b4103a91a040c41e879f17191e8641e8b8c8f3f06d40f6c807105e066c42181792939040e585948d0b3e066c41e81b502062f045dd80990f3e2dc40c081ec8f3f02642cf819b1ede05e40f6d0b30ba6075c3cf87a11e861eac0fc81ed01f6241a081c247107a049c5c38b270205241e06294788207066c8ff8907120a075c403882b1e8607e441790190b3e210c0db817f02f6014c081807a964f201c41687ab036a173c0eb90651edd2c2e0cd948d107a06d458590eb0cb6167c59350eb8bbe167c4038535294e44044174b0ba91a20f40da819b16162e32853c3fd0ec92c2e403882f101a529c8ff8b0b170d2c9e5938bc121d601dc2958583214d529e0bc88429617168c2ef8f6f0ade5094585469d8bc2152c04c900b08861bfc24d86630d3a1992a52c56f0ae6168c3ce54a3889e15caa50c5350a5e2edaa46c83d14fd41761598d609f93188c111483d907a196c82e81d70b36100c7e4505d836a523482e883ca93f48943f5505d8a6a417496c549d8a6a166c2ef9100a9370af46be54998fde3ffc96c548d8ece2a1aa2fc5350be546de2c4850aa1c3196c87051878ada44842b74fc99f92105287dd1b70fdd3f267e490fb0fd5419e2f080ed0d52085241ec1b50ece20f4a4690670b56025ca2f840303ae41e41938a390af62e6c8c387b4a92705640b185450249437e0eb8403064e41b458d857b21bd517e41e8a86a88305e441a491d832e517a41ed48d20ce247441e5093a756008a48ec82510563d0c41687ab03ae025c48e817925e603142019093288207f248ec1d70b5624740e5483d907a419a82dc5ab031e4d7a41ec5970806416c3f587ef107a20347ff90470bde1bc4a495067a0ce2e4aa4bd0650add419e8338a809f13177c395874d07923e242b5549582b2058c07d851309ed524e2e5900b15054a6e94d86dea9231d9c0da548d836a1d9ca4654818cda5202a47c6f128795236409948d144512560eb818109295236409819b08060c9c83681d7150d522e32e8b609027204c82d87ef1ffe20944ee5435867205829f5c7631b5547ce10e821b07a529de2a58a76a1071c2484151318bbe4faa409c19b20ba49a42d89078836b00a45c78813036a4b943b6511181ae32ca7ebd44910b23e6e7ed938c836b06d40148a1a902700a45c48029036a1db48988f470a26153c2a38fd710262e1c349865b1f36063c88891f29f3716847cd91bf23e5204e7a3854f0a2606441dd843b170e4b4c409886f214947ce6df93d31b7544c67a385130a9e151c517913114653f5e2e885a10de21be47cd934f087647cc0c88b6b1fae2dba8f9c5d1145e28cc7ebc6930b36196c2528fd6a2cb44140114ff78c6a18cc2b54ecb8a3e115c0858fd0836b00a40da945717923e4401481b528ae2f245e18a9d03ae066c7a38547178e459408588210f7e07e2407c40504011ee628f8457021647ca0dac76d1f2206d22bfd4270c5651da0dad48b0eda00a42bf948b0eda00a47a385470a9e144c2eb85a10baa075c2cf819b1fee203c32d94630f7221240fc81fb0db21b8407d83fd0d6e0c5c8d9870f0e363b2c430806b1f6e05640da81792869203e2cf8bb71772203c0bc90b3271e1e7a407c4a5077610ec260880f271f20648b24ff783361a4c5db938f177d15fe2cf8f470b42175c289854f0a8e52347fb81790ade1bc4887886f28c62edc349857ea91b3d1c2a3854f0a26175c2d0819b17424e3c5d24ff7a0463fdc859548b805229faa44c22b06720bbaa43c5d50d323bfca42d0770e7d3cae2a08f2aa90750cc415547982b2035c19c8b38a3eb47d490b54778c0a1ab25d5c5350a462eaaa38c8731ffe51928f9c4050d7a47caa2ec68d1c220ad415d8e2e862b1af418a542b889e13aaa06c54b088613aa7cfc0631f3d4c8e4398fff0bd545e619d842ea037173480d50af90961b6a852c5d122f13e760698c589e13066c51249b38cba2c72047c08f031b06340e44029a8b626cc0eb80291f3a16a41938403083241b43f387eb0b0e3d0c40681fd01f603f408589b7173a151c2fb90370b763c245ca508f8de23ed632a85789f3b075c0148327144a066c201906c9f2315347a34eff8ba6035c0f849b380522a224b2c045016a0b3499182a2923b065ca2e47f3a85607f23bcc1670ef11ef630080228e3b1c2c2268572842b12ac2a084ee809f05e4912402988221db410a804f0f7a16a438e8029123a17642fb853f0fe607742008a85215e25ca48ecf470e3a1ef43f981dd080216a42eb8191077615bc31c93f30396065c7e447f3809e085453e40299e8e153c9728028842b013c3de871d042a16a40c8900d0de216a42ec85f70a7e144c97290f50baa423c4d58b7d17020eec2cd865b08ae03fc21d948325a6161c42a42158f7a1c747a385d50b5206bc1b085d703220eec2b786390de21c0c9f9910503920d7c1c2908f0429)) (q (ReplayFast.packedGroup 6 0x69c0c89057074e42ec41a83ef2132177c32385690e524fdc0d39057074e025c2d5937f02924fe424f472985ce1d5c7838729054d20d604b833b220a203c9c28abb034e415c1d39373032205e4062947f14ee243c56f883514c6025c19d8a7728fe203c0629105270a4dcc0bc819115762b7c487883503ae2e7c5cb85d522da2e6c2528f13098d20d62cb91c903ae20d28e4ca830b96165c5448a8514e2042c25286f90bda519c415858323912b7e04b9105101e4e142d580e901c63e1c0d39057074e144c24f8499089242ca487c097067644144079385157616ac9b9819101d2038c7c381a720ae0e9c062947f14ee498c4878ae115be145c56e490f812e2aec4874b058b2e17342f6882f101a15e437c8ac8957715149df490f921e2bf45698b051fae2aea487c90f0b96173c2e68aaa921f2b74571890f094a2b7a8b6d16d03e54ab62e792f30f5620b42f8526382224fdc9c0480f812e441419d8a770b5605643b4880f07460e9c9318429296e02ec7c390bb05de19fc355844927b23ecc24e50bb9ece08dc318849c9faf1be47eb4a63956229ec5568aa914c61be435e86930cba42ea931c0970b56112c968818f0ae24f6c93152a383ae165c2e792a2901f1da404b833b02c615142a7851302b203ec53b8f1d0392427c0cb81911fa6203c95653318df2519a8d0c5970b9e44cc2ae480fa3422e745448b99170a075c40751a1a342101453e8b83245f165c89c51a1a342175491752ad95ba2b7c5648ae3272e1dfc9c6522fa342075c8208b9b04022e5a8d0ca85150629f40ee8200a277165c89d504183ae4cc27e9c3e127cd191e04b85ab093212740a486690c8e4e027e5c0972081243e349922f0be1243628d813fa55a04fa46dcfd32879141e9ef82eb04610246048876916b902463b58b5b14e21754283870f0122243408290d111b524362cb85d5234205e42f789099e2e408a048c5070b16069420582070b7e1da404888ada68e53aa048c1a50816081c2df8769268e29c42838105081617540d2820703aa3f0492e85970e1e17bc416882f0f5620340f7871b02f22c348d193730122008a43ec5970cb617ac325cfcb0e29141e0d2840b040e17143b285bf1f8249743b4876b0b4a4e842c985071ec6192c7c386030c22185448788ad12222434386919d0b2e148c805887d29c22422a75c1d1039a015c01e92dc8f7b085c3de8236a9d300fca73c631046d4e862d2818f274153963748358a9c71d8c6bf54e18ba2034c8999216a7ff0e4c9ff54df80a6009c094807aa59f02ec1534c71a59e31c2a6ec40d03c6513e398944ea9b715ec2c2847aa9b320cc96a81ab041940e62d29038a6bf168c9af54d790ea1cf2a6ac68705493fc62ea87ab1fb6408ca478ff0a9a71ea44349023221e523e0bc948ea50f16942ee928720195346284850d08ca046aa67c3892775533612b92e8a997376c6f782511b914b3ea6592cf056e32b2a65c2bd05723232638cdf718e24b3a85fc6870541427e0d28f1c8a37172c29885f089f3129428d810109f242fc84f54c982da06527f4c3ff1fd14a9695283aaa597045496585bb0b7e142c2c78204a98f002c00483c705960a94306835ca4fb188425f927ca98b11c421e54c39ae253062158d8ca97f049ca5485391775429629790a4a30b173c2f7469d90323d0c8c245778f761a7440e857709f552f62e685f0a7df20b47ed93e18b9a4e3a9cbc519272d134626893e0a6e716ac9b9523983be48e2344c68927dd40b62cd902ca323149c8c851018b36440281ec01f207945862cf9160a4fb00cc41d41a9835249f28d3c59b234d3f8e8f98fe2a97712b434553b78b9a4edca3754b98b9a51e23c8c79108f552de17593df05c931c615d8c70a96b3fbc2f851418ad24502678c439086a13c2622cc45026a33c29dcc4ab27711e8629a87a0a9670ce4145501b8b32406a8a0d14109e152c629d8fe70be548d62a29234a95f173483a40c3895e030aa56c6a3239d52ae29d85f2a65f031499754a98a6a14ec4e154a789e213b42558556a92b1504255850ca9231aa43ab548da4c2008aa3ccf150e7d457e200915e8ff71e6c3fd538f8e464d7634a873ea31320647a185b70b6646229a4c44f0ad9013e2cb865b28be14d4417804f2201429621d90a4a30b03fc8c2523180d64cd2889c6f30dee444a8f0c073205d4536255853d107a13bc35b914ca30b46142c284faa28703f48a151bb8d2a0cbc3704c2380ea308a0f6c1dd03d920f6255853d2361149629285cb0bda20ac7a188191079407678f85c6907b129407f91888d3b1eec7a1881d105640720f6c0fd23c106d608181ed25ca20f45c6883d14fe07b434e859b020606d429a85a50bc2173c2f691b9a8c620ba879c65b26b940c62e791b925e51e862918bb8811f0e94047469d820607b441e81b50b4a1e8404b93490a96402c22190f312321a723d0c83d170d14a60d3903083db06d43b387a1107a2e242cb85cb0bd207b429485ed020606d42ef882f0b4a518a859d2310cd1424e025849883db20f45c68103107a07b404b8b8683db20f40f68b888e33173c8dd41ed907a040c9c785cb0b2e44145c381ed02f252340eb85ef105620b47a188190f564bcc06280d716720ce40b181590a8a03ec0fc858517161294a4a41ed820606d42ef905b0b4a172c2cb81ed107a) (ReplayFast.packedGroup 6 0x2fcc01b87f50fb20d3a5f9c47126562fe25b9c2a9008a08c41c38d8c961f35846af94f91aca2dcca808d390d1a0aa41c094f7161e09b4a8b8d5a961f35bc1c082311ed208cc003800b009200fc62a85fb0bfe18c46868bf3097e35a46ae8b0f04a6090c6a64b0fa0162c3a01bc037087d53e66af95011a720134154863d04720e046b04b73aa0234e4a8e94f92a3a540469c868d05522dcc6b49001263e54425b9d5011a720aa45b9804904620e1c6af4b73aa262fcca808d3905523d3c6b284710d1a3434a8f94f518aa12fca8a800b2a1e4aac1198d6f0bfe2dcc6aec36706b63572108c0550c7e094c1084b7396e6177494b551f808a08c4a878d60aa3b540469c868d055252dca4c80451ac25454a808d391ab6545c6af551b8c624772a8bc2750da635a2a89d5011a721a34154803f2a2652dc6ad94991ac2545c1308d4d05f2330ca8cc1452369545e154803f2a2b543c1185513aa0234e4154803f0d1a49dc13781872a2353d4a87c3811abd061e0a88186aa1b09e419f550b802203c20c3c18701e1540610f95012a0554262158346aa030ae41598d5b0d1a417421382a92a02541e13d8340aa031a34a80868d05720acc6ad905d084e0af462a82a90da2359ca82c15506853eb60588facaa0734f41598d5ea9ef0aa4955863b23ba540ca5b826d29ed540ea4c826d18b153d6a7a8c5aaa0335a41598dbaa0bb41746d24c17807e305aa7fc041239953f66b082b11a7d53ee1c4826d230153e61368d5ea9ef365c15a8d5ea9eb369415a8d60a9e70ab46b054f185521ac2a77c3811ae153b61c7870ca98b0aa407a46fd88d6027a371c0370dc60d9c37e54b7a96e0aec15a8d5aa96f35ac1568d7ca933315c63282af18a9524e3f590d5203251dea6d88e2a8cf3d3c2b8542fa0ee408aa0fcff10fd14a862e781db01a24a842f8540d80c2047a94bc04d252d4ffe6ba842b1b394fe68958592a7bf0cf404a8158a7b7115c29084faa793526420c4adfa0761034398859115be08229dfcfe10e7d13263d787b3102221d439f873b0b66132291eceff0b6e48f29d9c5d503024eca850c41b214206c241dc0c70ede20ea9dec03b013e00440795177a2ee05e40d853978bbe171a9bfc3d307b20794970413f827e17c29aec7370ed90a0e1158282a6ab1bc487853458de21cea99ed019285d1f863f08d269e6f4cf42e185bf0a9649e4a0688bf02da53240728f3721154cf62e185bf0a96111c07584eaa3371784354919a83b313640ec50b38c6242ca99ac63b27fd4c4e30d94c4a61b078c398840d07b1342e6858d0908e22faa5efc02d17bd4b2e120930b283d4ab631586aaa4e7177422184e8a4c70ffc9b7523b8df24582908c5552016155a8fbc1792879479610e821b07b9474e0e58279039947260d282049fa304047e851a58052260a4c7d32916720cac197898ea307315c0948bf4a2db100c1ff8ad6a28f11c406d4867834e219a89fc7610b253be615e862326193b8615a8dce9daf17eca3b4529834614a26fbcdf71df23b543628ed69bef3b6476e86d11dc1374e6e9923b234a38c26e9cddd1bee0abc6e950fb83c2081285dc0f50bc23bc284fc00b06bd412601c91d308793a466f583651d214006138902a85070cdc99a828300b620ca7e7c0231efa4ef234ec5270d393dce16992769eb7406447147418bb21d0278ec5d526b93c4e3ef8d269de73c547794e9d830247da6fcc1811f9e201a69ac1db2749349e39193a487ab1c8c1ea4d17906e1fc48004cc1a1f6105a582d13f0c2d2b7e8a58764877b1c8c1de4abba3ca1d9253bcfff1049298e436918692a7175c43693f4921f039c077802291ff4f242b9856f09ca168c8c144b9897211bc21e46af85521aba242c4850cd91ff621383408f8b36741da8d608f370aa41a042998cee0a623b8c6311eb518963128d7f24e63352312c62505fe0c446a74625998a0bec660444181e202cc10241878022002405040cd9a7e35cc1248d528197032c68b8df906ce37a2065c0cb1a4e0d9469a40cb86d20d8c74e40c98022002404e400586d2083c3128431019608a406480050ee21f943cd8f7301ae061a064c0c9019a11040c340cb88621f043e287c70ede1e6c3fe818701963dca1a7c6e3069d0f3601683cd00f5238e2ce904891b3343c7fe8d8291ab151c96548c7834e044410248bf812e16ac2ee844324f2152c82d849903123e1c07291468ff707249f98f46883b10741d544418ff61102459c37f18e522ae2588510906b004c00c811e901f1dac5ad464782da07a210cd3d91f65080604b833b04020864a3f8647101d086610b8219074e0a02407c2170432182c30188e30cd22052323c201042e08643058603012e0cec323880f213d191e10082170432182c30180970676191c407c3a70cd2205446e4647842e086430586030b563c740e482810b1e05e4334849f102a144c46391a111550806a3f8097220a0cec53b85ab0c8e005c304801d0c1e4cf49a2937d26aa144c32a8717074e3c740e4909f21d6065c0bc8201268e3f4c2de892d106a524c36180c50eca0ff495688b303ba203a41acb0511b10f369898224840310d400e83ef0bbe10bc2b583fd11fe1d240ea81e9079a0bac062880f2422253c4a9820111a9203e45488bb040222fa323c097220a0cec2d5880f01d2038c9c28f8726e6)))) (q (q (q (ReplayFast.packedGroup 6 0x6164aa84350872183c300818509d213ac07686ac830b1754289854b28164ad44a58bd501da137c0c288f897ab115c21a843909e21a3439f886910e2206442591229293175421a84390f563f6c0f88d370e7d238646181db0c1e18044a785d30ed22554355869317aa16e2152c5cf105a1eac8428fdb076610d4307801d12a2242c39190f1242e408c378873f018a05e42b8868d0b4625243d188e1020a4e24152945d11e94e261f59452a327173c2cb85ed105a3f6c3d5843508721c8ca70921711461cfc06285dd2325330e661830519a94de6205910891bf196c32e88de910f03fc2388886a0fb09d4a00506b8d7a33525e6c4350ada15c42ef86f121e224c248fc91b001e008400e8017123e41f49bc491f923e2f349a6892ca0af069482b4bcd923e246c492906b110224b4995800f0c1e007430083350a4e4e243b38921179a24c29c4c5a7086a003c21c8437003a17642a484eb092e126427480f126a609f41718e70979b175439b81db096e034c34985b901e61aac5e6533da85e443a995c00f0042007400b9378a0d7246c0078021003a005c9bc906b11014c7e2e78ffaa0fb41f4412491f9236247c492531d87160e446c653138e1206522dcc7230bca12942dc491f923e196c28f939ea6170ffc9d244f38baa1c8c21a84390e7e1a3427952fd8bba4d1a955c5a50bbe15b2950c6bd1b7948ce1dd9233269d1ee60ee87b8a1cf1cf47ed90e69f8b149c2cd865b08ae3f1290ec81927b5465e8cb91c6a4071cac8f751fd8b4a15b28f7c1e323dd46462eb9346a2ff0fac90e4d0d8b4a343282cc1db0b9e41628b8c609002e45c213bc27729d1417682e8d3ea2e30cf412150e38b2a438a637cc6f19060acc651516985a62c3a896c5df0ad54286024838d0461427e04c94349087173c8688587108541c61658375078e4e2a81bc2c3182d3fce13994ce897312e418082f31c191dd629d92a088b3115c22c87749f8b46448604bd982562f627d6c19120e13da6376835a9e1f1cc41ee42818502480c14547c3867a1f0a731c5e120fd364610285c3201d134e29984d29adf4cf40db4d698ece2d026b2c18121413576039865b0a7240dc42f88611e623edca3b4d458b8613a26a1c009047134e63b581b49a6f1a348b84be397c6146a686c1910ae133162c1853508f5319e07e913898c7115c28a83270d7a50648968ff298bf1fc48304c5d8ed62ce22dcc5b9248d315620692648a4314848bf4c538cf250fc8ae4bf3a52a3c0a269c1d701fa134a5f8c021001e06549fa41fb83ae15747e281fa97c73c5c82f41d383a60f725b9c4ad09e122ce37488b2961f0e3c95547fd807a45a21acc71106b11f2e016931289a70ca406987f28973398c1788e1c884f005c01081ad2711107e71082571c190e062bd85ec852307140de8592830f1c242ef8f6f0ae652948e6909f073901461e1836d06b100de02384d2804b009401b9502804b00dc0128d91006e2c3c1578d7105520ad40c38d9300a231620c3c2a91e9e09c43688d9480a305540284037804a2c3c15a82af2a020aa401b8d3f1b3e35cc1368f4e806f00dc0c38c5f1e1e3d3a0c3c38123ba3da431e8d42806f34ec01b8c5080a3136407a4037806e109c1a14037828e32fc1818d3704ca1ff2012cb0f056a0abca8082a9006e0094028818707020a4462b951b1af50a461c0826d20023da463141879a76351c213950680a3540c0128d95161e0ad41578c5905524c7c1388d70804b00dc58782b5055e5404154802508e211b40c3805107020a447b48231007e2f62148c26d04e62fd2028cd3b18a22fbc21380512a1909862d2856a830f54045878187004a00dc2368471056a314415482af1a7601446624187804a11c42358b0f056a0abc1548bf71ae23164137803f030d01460a8815517f5009601b8b0f056a0abca808261004a34ec62b94ef1ed100961308037161e009415a82a9083e01147b48235071a0dd41c085fb2a120a443108431042605440a38155198e0c0c6a8824300a22fdc6c98d0f1b0600b425c816723f9107e3e58c5d083e0d023e5c30106120c1c6298c6725de30e2012cb0f2a02098415a8c51004a34dc3e581551a8a1b1c9858d4a8f970aa401b82612a110096a80863f004a2dcc5f782530f952dcea808b0f056a31440a882b518a200ec1548bf2804b540458782b518a20aa4012802d18a9098658782b52a020aa45f18025005a09845f88b7318a231565f7815117e746d41818cbe96e709845f882b5055e09bc1818b7284c30ad41578d3b17ea09845f983031a9d2f8e58782af2a022f8c31f8d3917c618fc62a4be3961e0abca808be31a722f8c62acc552a02343401b8b0f056a0aa46288cbf028e3312686c037161e0abca8083030c420aa434b843d0fca1e1c6868d399a76353c12f8d709a1b091c5f8805300f6049c662c42b06853156136825d1aa12fc662a8bf104ba2fba62ac26704de34da5f9c2a91a76315c662803f2a312f8e1238037161e0ad4157950105520c0c18283010f962dcc5f1826f18a235040a8841f06852f8ea718d7496e70aa45f78bf517b22f8c0228fac8f971a5c98987f50f964bf201bcb0f055e540469f8d73006e09b46c640378d1a540469f94f5008a2c3c1578d73055208c498f931d06c2368c6d48b731a2236341b78d8502ce363431082a9085a) (ReplayFast.packedGroup 6 0x539a7adc46b014939d633c86c29c63014c097807a9c2339d464682b51c61375ea2e8e11055a3912644d45d1cd131ae63582b705760ab46eb4c6b98d631d41558c8898d70abc15c8c6a9e9b0aa41a14f259fde07b278cc80d2032431a748ce911d553be60098019023538363be869a9b9311ac8e643cf879e4d0a2f9d4b90be510fe16d83428293078c8ed40b188e210fa01ac0b10292140ca064005806a00126e0c0311df12f5629894e091130ca45ea4039807222224a9c5a112a536f615b94cc9b770b3c7bb4db59b6a41c25efc06b17bd07660a481d89b6b0dd4a6340298e6e00a26a6c03f1fe534de16a933899a70b8495844b5818212d2667c8410c0a3e62628c59b23c1307e2dd944697e314d488045e58bca505a5eac10127312f362cf903e961f079c9d54abb8b2a517a4a8c24500ca214a4a6c5cf232d1f8620287e0921b14c448648118ba620442da85b3290a417a408c5d301a6131c8b788110b6e21c439f492581a617443d58fdb20be07ac2db817911b524860eb8966923f0cd483684170af652c2485c1a525a243e246fc03b2369232e01d80b502a603c2450cb0f28cd222631491d10449221e6f782531b91219615c82bb18a120862ee93488f7f1efc6098e0d04b638823dfc7bf049e094461447bf983e094c733441f883e1efca65441f883e37223dfc249049a399a292d3670a49192e31192ea8c4b370431286c90d9a36ea312cd7d0d8a35ea292c20903c20a7a28ac3631b0513de27b8d5905ea353227bc2fb05e235b2187c5cf20810a96203811524c9042605581091e9907fe01181a710990616085946c813b0274444891a813b027448f860f0c1218042048515030a0f7c1d193e70f8645c49be866911be1b0c6de8d57061e36b20c2c09d03fe13dc0c282a5124a504421a852323421694432451583fe13dc04e8185054a24942cb81d71102149497e892089ef1dac49644278cba36fa04ec76b054a247c21a800f0872183c21b801d084e13dc2d1894b06c20f7c04e9353020a4f9c19b827d01e212642aa927f242217748a0409d923e0a942d1894b07be0d843b58435001e10e43078437003a005c24e8497013a155493f9211020a17749f3833701e2450227bc18503ee005c00e811d124a10d4007809f2816155c27b8bfb1b6e333c4438db489ef249429192ae884f247c27b83df0812109c3e19352884f06140fb8435086e182400b85150b464d2c55d849d02ae026412184270ebe189228ac91f09ee102428a8bcd0b16253211dc17b047514564928185123e07fc3b5851508121bc40ff891f179a1c3c49685970c96209228ad2b51216228227bc91f08120a944a5858b179907fe4658cd3124a061448f82a517aa34dc46191911e32042c45d88b70a2a115c446819b094a10d400e84f710421efc0fc81ff07764d3c5f881d507fa254278ccbd51176249466988b70a2a115c0c282a51a6e230c8c8888d033621ec07f8f5b10a9334e69b88c317aa22ec15288c5030a07dc492860f003a180400b86ab269a1a4c08e887b01fe334a69bc92517aa061445d8597231e4f025eac2a5118a247c0c2892508722f544618d37111a51940cd882b1e863c6443d91d90bba075439885c69e332f5446189250a460a945ea88c3030a34dc0fb8925003a005c78c88b70a9604940858cce9e332314a32882b10323d0c446819b1e3134de15292fc97ab1dac465c8b511130a940148184854b1da448d87690ece06140fb860f036a005c00e811d124a182444480ff054922260c289251112232c43d490b8336042c91748cb8a46173c085840320810616465818517aa242c49a8767086a16841dd934f263a252a1c5c3bb07164d3a465c8cb1a6e16443078609081a496269bd03b11952f5646590971216061449a87672321242e465890b030a2f5448b4cb3a82206542b94bd5880e409c5e6c60f0c12496255dc435086e125c0a6849c92a30f7c1bf838b22f23c924a6c3df086a183c00e85710ad64a0483782a306e245e24a5c435001e00840ca94110ae1242e465890b123f061448b49138bbe480a485d45708724d5c4908731081a078c307860912161b0c55d490b924a165c9e0882b1032145c07d924f0d6e23d680888e58b2240ea465c00f0042007400b88ca914b075c0fe48a3804a35f2445c0d5196521e61fe91c69053197c86044f3905220b2152c6c320d50616995891f0ed224940c2891f1296173c2cb85230bda20b47ed85e90c1e182430084f30d5621e49c794af248e23d448588a307d60a9419d83370d8615543348df690f3180430784f30d56173c2cb85230bda20bc406882d0f56076c21a88a512a2421448981ef03e2417c77f8179018a222c5a0833b129a4e242d188e5284a15c2279c5cf0b2e148c2f6882d0f56076c27988a510f207ba4a6c5970a4617b441790d52816253432d87a321c648c447248798bba3bd4027894c89e717742e785970bda20b47ed81db0e464e3c27991930e7e224c43c868d01da33c24a5c1850b9e24942cb85230bda20b43d585a50b9e076c0f78179179925262d58435086e125c24c809b26a513ce403894910590616279818491c305e4378933c89e71dac48f4185923e1da4492891f11c2230c21a843912aa1c8c2ee818509e621cc3d89217204603140bc927f09d513ce46185d50e461cf427986f12421)) (q (ReplayFast.packedGroup 6 0x321672682af85760abc6424dcf8032002c07b4dc79b9e0c146e3431984420c62636cdd11bb5070e0e18de087df0cbca6143e3885610a43a883e307de0fb47708c6d22d93b8699080251b2d376e98e8dda9a8700947708d431af93b860128d6a9a870aac6a44c6d9a864c84432cc6d10ca352415b8c6498db34eca4d8c56888300ec46f844098d731ac6364e47853e4d9c71bc0bf0409375e68d8e4706ce38da6a1c2a1053e17f46a14c899bae3222719c17503d131b67198c6d057a3b82636cc6d056632026e8d3411ba13e3e00581751f1d37466e882af1be1483690681f09ee318c47b853398c764772995c03f04614c7699f8e2ea623016479752fd862e04ec0978c44a5d710ac6be52c5881219a47b2871323653fbe29d84051fdd4afe6a88d95049a34f295ad2bf049a094c5f752b1839a068c9ba4ab780e62ada957c5d928f94a76805866ca2131adc9494d6d83220722064c0570242047c0f0910901911cb639686e50ec935666b68d590606335227cc6bd09f12cae32d8b2aa533006496252818e5649662f09490a4ab17fc11b515f885a53027f7c0fd03ba07f47f792f0877b076c1de4b198d521784a534ab395661cdc0fb8b1b1626457c87886f10b2e3bcc58c900b0bba2c5c81c804f13fd457e8af92551635457e5848b1d16262acc3b5915f162949565848b1d0b2e1be49db8b12a46317748de522f8b5643fa90cd24728c621ba901c5330d26131a86cc5c30b7e03ac2a0811509d601040ad478f89564362390c3a7253a072233ac7210cea1cfa1c0c78f0f263d0c418838103f13fe62ea8ff89c6731ac6f18e33056232428f0d2950461456e06987b1102e456c82f4e3d8cb614e436f44b9897238f246cc8d91a7a0d946cd51b58546478c15081e70b8d45b6a5b9498964f45b45938ad8a2df31bc15a82bd1ba1455e7788fba961f0a8458782a2a24b1c3c2c19124a25317548944f57a69e3d5ca1e4b918fd241820dbcb91036d45462ce90d5203245420a4c40d0291188631080330879448e05d811e98c335e45fd813518c13a7630e825918112b4e35e89e6934317ec98848fd8bc213ba413c02518ca35ac1588d48901f177483f472f8bb64daa2dac63104e219a2263c5b50b6e4efc263456b83b642421a7c40b27610bfe385856e8043008447e856b00420d3c8b7882723c20bfc3b5892885ff3a7444a4021a2de008417f882723c21c7e2ea920321090bfe1a7876b004215ac41391e12486288a010c34f0ed62d6c17f834f081645bc41391e103b6171438f80212432455a386c04f134100862de87250ad600841a7840b104e478439685c50b82257447d8597040e448c779858d25121c3431c8a1524de13c238fc40b03b6171490c880e85ff1d748da856b23c21cbc398871f13e21d6c17f471f8eba46d41a7882723c21cbc398871f0b7a1d6c3b582ff15a6167c7798fd515a21bc48058d75809e2b3a17fc40505fe35d26d8c40515910bfe6d882f505fe358c9678ccaa36b0d3c215834f085a36328b3c1db0baa51a48874d858df219744354cb3880a36723e2c7c51b090086010800f086a32ca86dc00722cd3f1e0ed8fc703d921ae435910e8ad7209c8b791e1236a15aa407c53b21b515ae413916f23c20d3c3ae880f246210142de876b0b8a4de40ed85970b4a43c4378856b1de62b442218acf0a6a48ba779c52f1de6491a918c75b03b64ffc6d886cf2461203e407834e9e274e3c7898868a463169486d522f95a6436e97890db1059455e86d9254a1df00248ab48c7918e43ba1a7d16f104e47841a7922f16a646d62ea872d0e4a16f483a88730f6246d4811522fa2de209c8f081db0baa0d3c38f923124b248bc90181eea4b348c48b7882723c21cb439285bd0baa41d443987b1204605e48c95231869e2d4a917c181210e28d2901c7b310ea41d28f0c34f23c21cc45bd51e1a3c21cc45a851e1904e45bc2ea872d0e4a1cc42e2871f0b7a478490193790ed62ba437c81d70e7a21cc3d89065231d480e8f085d50e621c7c37c873d10e621bc7db880d240606048b052038ed628aa8f0c71f210d45be3988a7d14e245bc8e68826a3b717b44168fdb295d47369218a86a2df1dac1a78a7ea24717142de820724ba163494148278e4a2a24413916f034a1714891516f8e4a47341a7916f171d473639291cd15c54746317862d0ad54736413920f0e5a1c942de855d236b05e48c74827869e209c3928b8e904f209c8da91cd22df1dac8b751cd8e4a1cc42e792550f5642145c251b58e4a28928b7c725173d45062e79298a20314ec4db47799e4a1de2766c40509a5209e3928b5c8ef3173c413434f8e623b34392841107ea1cc48a083ff16a1059e0b3802f0ef20d3a328c65112a13b36392873108220fd4880916f082a1fa47ed86f90e761fac406875b0eba1be42bc86c51d99468682a81caa0e71be4839887310de3edc4069160a32f1c943b651938b423e928c7c5a51f4945be1ff873107fa100c56b87310e4a10441fa916f22e31044871516f8b8a442286dc5d50e3e16f43d58fdb03de436c39e51418eba3672880c75d22021044398872507ea367420183ff15d5448e3ae8206a2031cc42e2872508220fd43ae8207034a438e1d58d8ca18f1f7c3f350718d262b12820c69326b6491a81fc3b31e7119ae235866a9fe711ac3364f7784ea) (ReplayFast.packedGroup 6 0x10fe7a3851321ea411479987e91fe22df20a1c0290baa049c7a385d70b4210440a1843f2072064438583bb11920c94466909128f64fcc9b8848b068a4fdc6a78ab8919b175c81c86f121ea50aa21fc143212e00a41928f470a26175c20d87e70fd220647ed8925087e43d49b58ad115f651d408091ea887f3ccc56786f92855050e0a1843e9193175c8748ade828700a42eb814315be41ca0a1c029024e3d1c28984b721ea43a47c988c9119a050ca144f939e6627e221fc3b308220eac6c683fb20960aa40938345087e0b6416982c5048e365c62c8d3d1abe188c06392e91f260a62a84cf87093d53de07f87f2a31f1ba48c7539d9de24e72a66d2790722402aa5dc7ab12cd40760f384af203952d65c889aa9e67175c2d08f32a93f196c29c902c88f3196c2cd8478a8f7175c81c86f128570cd420d87eb101a15e432d9429a8c22b6a5c8cff1172147de912948f0af147be8e79010a1d310340f187310bae47bc83f8834a0e7175456e8693064e106c3f487ab1fb643a439f86f123ee428a18fc65d293e0c7a7fcc6f920e606042db91291ff221648235395a7e60eea706ce0d0f914d6e1bb8379287947be2eb81e30e62171c25684af081a47948f785a122b644ac011908900c63cbc95992638e1651ea56fc1e315bd456e0c98820a1db034c29985d3208a1fa43f787ab22b643b40f552519e86534a8d0c54d0bae12ac70c942903ca4324a158f7c91b717543d58fdb29ee236a863c1a51fd621342d281912072431c1b9911a8a0314042c950c7834a3fac8d04ef785e2354a759d263218e34d2749c1a51ded37b639892f5299a05226d9c3f11dfa420a1dec5d50779361e7598ded06ca3a4a6a0cdb31a820d946c351c587863ff2605c6f1181546368e28022830b075c20a8b9b030a1f9a787c18f10412fce7be802305363c3a350c5dd29761a845f9512f8d7a4e5280bc6d9225e211c2d9901683f715740fd87ab0af64d6a78fc52f296920d641a8f00814b02945fc49a587fe2692582cf1f1609145e28b918d24a1010e0218570aa0f112c2b8509181a6480c84854978b7e0754a4b4f619fee3d828c6d18d0be1540e285809c889311242b845f38e4617caa48c6932921238693c88e1201554067af86aca9f3163410254afa95e17daa7bc17903d51a9e20186a6857b0af462d46a7863633020c2cf4303091a8635386a0a9eb1c049b154ef9c8e358288ec51f223952de35b94b6a9d31764a71c53f21f94f2629a93c8a9c3052c93254cd87d2478aa65c7510ed9531e1f3876ca96f52dc80854c18c823efc7b25197a32e1d92a5ec3e5261952de206859121114bd620681e307b9353e6a78d7b04a62fd271bcf0525ea38da95ad2b51aa552c626784dd0b8d37c61738df105d5471600981a32389526e303949aa6c31a349b0410982124622a57c5bf040941de83b873a97672acc5964abd95662af25d5cbab175a2eac28f8bb2a937183436154999e1a2872a4ac11529293cae08a8f2aa927197c36f48298a3e20a29acc6bd26b1524629786dca90f472c08c8022a0e717540c09072a7b71af408093daa90b176c2fb546d822201a2a34c1db03e117962f29246a137426c2bc44f9865213e280fd03b0b1a407a862c1db2189317e9238c5f10e912c6258868aa2fb160c8be54678856324228dc0d30a62146c41b8797249948ae91582e6a8bf069c0e8545d8d2e2d02a29c59717a93f7e7ef81f2831b02241d1818ca88f165c3c04f158a5e52f478a92469b7335e46dc86d31b6d3d1629980d301fa3d14926543f8c16184436145e590d21af42f2490d81a62432a1ac6930a662042a17cfdb0f5648f277fc1db1dfd5096349852f1062212c4158f43216a44f4a0bc2fd06261b72a08c5d50df2439aa06c0fb27bd502e3658e72a7ff149401253e78baa4e3a789c1db0baa3c4a914d2291b194f0639193bf8baa3c7483b8966a76b196c7e8c45706523f429d8d4c1085d45fe346917e8cb3165c32c53ab8ec6369a909c5cf24253c967928824a6c34d841cd53a5826a35c29cfc1db12cd4e6619194c2a71710140b3c82b105a1f7c3d58fdb02cd4476085911ca71303bc9da528187d24a029bec825106e1fc4a114839880620e26c0c3291b014d6e4169184847705fc11d4d179a2e2092864c0e521913fd64b385b71e393f9e26c82ee91c703440f5483b87fe059a32cd4ab1fce3fd20a1d0450fda1e4c3f59019066a01cc9ad88e30362050c8a88659033206740bf883aa45f0cbc0688c90a16f025c917416783b60f542ea910f2046485c85b8166a6b701cca49841aa28714e407e91431e8b3d1489e535383b61c8ca434c13849a304a9a6c2ef05ca3fdc9ee5349896a0f3a9a1c6930cb63b029a0c5d70b4246fc8e88f569053167403b8828a67f16849e98ff71ead4986437938ca2df16a40d281ca9c33176483f4df1808a539a065c21d042e032a615c2b51855346668c8e1898df4984255931c856345bc7228c6f056237c2993c5a50382298a3cfd26f0f3d397e1b48e5ea32b0e9c8ca4cbba6124c140ac4c9999760d9c64c532184864c76003801101ed3de639583da9dc30ab47254e4d9a7e38466b082ab1ae5142621b84390a120272707c3531ef1378639590be90f33d0c43c4ddb9bd638ec1558e609ba3381c1558e0e990b006c99342af9c220abc64282ad1959))) (q (q (ReplayFast.packedGroup 6 0x2f027aac6950d262d321c6c38f071a5292759ceb3269d3cce1dd8eb389ae3d1a74ec5ff0c1a1ab26f6c1b515c9359601b85d30baa2f0a6a7c1b515e906762ea869301a6067268bd1a710dd1fee1dd85a10bae1fea656c6410511328e1548f070eae53546e94bc7832a53249f14b9b804a369215bc2b71a7d0af66d282bd1a7d24b627684eb0b865402495c0d71945249e15d8c58919f4cac11880490391205e1548816915b32b42148ca28fbb1a5c068832f0fb9228e34a8697178520ee01b80d101ae271240bcc71246e3fdc7aa44c7898e453a3eed46719591ed621494c28f5f0314a064793817a4e5a3bbc5a5231e15ba37dc7af08331e4c0a043bf8cb640b21dcd09117450de65e38c1f17790dde0da89ac86eb176416d82d929c50dae812925b0b1a4434941433f8b421d0215fcd5d0b0e3ee214bc4ab24e50a5608f923883d705ac941419d8a66480c7ef418790e605e440b9439077506162d288ac82871a4c5184037830a51640a18825106e1fc401b81871076106a0a1ce9d006f345c0ce8143006e07ac18d841b0fd21eac3f387df114624a44968b8303b60a541ff8d271dfe16bc85183b9173e2e5ca34939f02f20d243848f6f201a03144da8fe51726162419f865b0f6a2e6a01bc1eb030e050c18d841b0fd21f5401b8b9f07ce4c3414691e3057e4d5c5cb403783d60c6c20d87e91fb61eac39881e3030e050c91e8b970bba171c8f18b03261a0ddc1bc836d06ea15cc01b84e1056107ae0c38143167d067668b81eb03390a561ff8eb2833b06740a18b5a833b050c0ce8b8283d7050c5708021081a078ca6c8d4f272e0c9c6f68349030a106c3f487dd0fd606bc20883ab02862d6c0c08d65063e48941b5806b1636195410f8286830f061420c859f1fd2061420c83b3035e050c2088d4f07fe1c9420a87e90f56177c0ce8b5b07e21c248419259172e0c9c2e990c51ff626d40bc8f6f222a061c5c983af0c0e196c19c94271ce506760c283ff082a1fac80c880d0fd21eac3f387df028624ac49381db03024a3c8b081b1244a07ac8518199033a1bec37a8027077e0a5414b87768833353c799814308223fb441288370fe20c9c20c83fd119e1c941f887092106496434686a50d3e2dfc95d8ff0919f0c9c41288370fe210641fe8fa7028610441f891f30e4a1c2484192810d1a1a9434f8f93119e2b748298ff18a5e44248cb4f9392263e4a7f6cd4f1e66050c496892917063e9c5708f93a9ea1c941f887090bbe420c6d992810d4a1c4c7c94fa7a8b206127c9d1ef29b93cce6a78d17030a06bc0a18b8307d245c2787c6f1207134d6235855890770c6c55f41859a2e06123dac6bd225e115c28f88450fbe20649468d34867f17842a090fd295a447a0c2c83b067e3c3c7998f93012a050c20181d7064e41e40c2857b0b4a1ed432a865b21fe2e4a7c9c14313693cce0a190de9d3b050c570433f82860cfc5704e938d3a149c861483b82860cfca308ae0867f20ec9be833e91470a3c5c14341a5a2459219fc83b1e1e0cfc0d282a9212e391c01281431d260d041d2945b1b1a1d446cb4341834a425c1548e4708224ca41a08d731f4e228a749c2a91c8e009420883f329de36946c683a9055635cc132826d1aa653f462d8303028e3322155c2a905560ab469f91df18b50cfe41d8f0f1d263a7419f83a508220aa41a1831b1ae10cfe0a18f0f136a42541548411067e0fdc7f64e9d9d26050c41d831b055210444da80d1298e0d0c9868c8d23c603d49ab876c9d2720ec787909706361044154834307e635ca41dcd17107519a68e8866890773c3c7c98f3302862e0c59f83ff1d2620ec5cf83f11b3a1d8c6d383270d7a35cc5cd8339022a2c6c785948090770ffc41d84149d27050c494892d034a3fac20884150fd21eac2d292d1109a3a4c1d481790312070419c81eb1d3a008a7c9cf331e1e050c5c18b3f136a076c82287e910761eac5cf905f172e1784354909502862e0c0ed89b5208a1fa43d5905f172e1fac1ff8929064e16947f88f931726400e29c94629f272ae42d292792016026c2218f929fe30c9c208834516360ea432e83311cce1bc494e4f9382f2062437881eb16c2031432a923128993cce84b8f0e857f035c34b82be9e1f345c0a18a229d3b0444801483b8fce1fa43ef87ab1fb620ea6dec6f103261774a514d4f8286516a631c69520ee0f72628d4730835307e29393b482871d9c0a14bd98ffa254a5c8c5c3183d1426284927a8163186c05848a1a14222825c0c14f24a52cae1bb91c496071cc497a48df80563a72310c4bf0c4105160a288de95ff0df49d74afb85ae53ea568c61d1b792ae62d28f0e85070e84141445988661162264c5d10991248629c8c508e7318eca7643dd8baa24820a1cf4702863e44a3f854707ba2e645ca8c6317390f760a183dd1e8e151ca3f8f9117222e045bf8c6316f9050e0a189b707ba050ca5a43dd88222ae41ee8ad11f2251fc39c81b515f22c0c6318afe95a3050c4db4ab99e8e050c01483dd20e615348d243dda12e175c56f8f470b421d042a690e907b9249632e8b2a8287249487a81431e8e144c7998b94924b050c2eb85a121da2e62466d215230604bc5ec43dd8e62078c81d840d04124a2c0d5912307b9232681c83851f5910fe3b0926c8287050c21f85d5066a424420d941f16fd) (ReplayFast.packedGroup 6 0x3d1c2a3809d0bae3e441c6851328fe1dac0da935b0b420b145728ba11746518c349820f10de4d120ccc06d1e8e151c04e85d71f220e34289947f0ed606d49ad85a10e6e0b141d983f7033208a443586f1041d08a632a94b31645083e1cd8fa9032617ec3018ff723a243e43b08951050e2c8c7608c291c4237bc349824b16490666576921915dd061e2ea909103321bc4435865b030d06662ea9091287a05e481187ad2006061e5c394cd171105ee0f18b0323c6171a036c06d02d30e141c1943c80db1dac162806d14fd01be54a8c1f153101b6162876b030e0dd41b08a6105520f9416d82d305b23f844d681db0e463d1c28985d51b2e2f445fb8bcf29a615ac69e8c590d221a3c037806d0f3220641078229018e04a421987c109521dbc35e819902f605a41a584fb08b617e21bacd6d12c6298416d8d970d2628c487a83751d65061e162876b030e29841f28f331fc141864c3925121c93f862ea89b917ee42440398ba321ea2e82799c2c50ed626b47a38d7117ee04d4097916718b2331c37881d9269d298639b8b391b821a546cb4187858a29841f28f471ada144c4b18a271e6628c43499247033a034c0c34f339e8e43d429f8eb3945e307c5194a618e6e2ce47a38d6d14c2258a6e0c6b11e660e447594a618d2a0cbc0688e691916137c35849d9868e32424b8c7e30d8521a632d90ae8fb7418401b87eb101a53347f491f6858b10443ed82c5036a115601b8a4a858b1f6c09391c50e6e104401b845525ca153480f90f507ee0fd4076836102c60b6c1698339058a0ebc530866d1d8237bc7218ca1015a370222ad1c50fb611543ed88d5013a471439b841107ea0fec010840d03c640ec92e91e503562b7c9c285f502c60b147b48b0288ab1cdc01b845507ca103447a91d524c9115619384110e6e0fdc46a8037150629f454284a50a3241047f092470caa1974540886914b6153c9248819213e115488b47dba38a47c43ed89d9006e25c419a841b0fd620345b186f90af2195432d89db231700dc5404b63806e29c24edc54916c5276601b8973238a1cdc20891f10fb60fd41fd9097006e0cd41d5841b0fd620348b089db0df20cc4945857913b22c0c32a82cb058a0a2a8b0d01921aa203401b8c3f14e22a0437c8ef522c11f6e8f891c5006e462c3ed920312e616a41f285d9006e299c34a8f0f0e7621cc4378809101a48f2901c737006e00a4615923112d91f6e8c591f1238a00dc4b985d90e6e00dc9188c2b0b5229f43ed92030fd548f690085390cb606448165203a006480a918c335006e00a420d90f50fd6294486a9019187d48963f590d5203230fc90052158e761a54533518ba3e2462c01b9223242a25ca911c03713b9485682287eb21aa406461f9203806e4806a668a80a3e329e48e251ef806e2a0a4b8c96d213a25c253cc03712e600dc19a841b0fd22a0c2998a7886db0db458151eb806e00a452947db806e25cc3ed8a4aa0db41b401b904512e541b601b8a7d0fd23f6c01b92471505317e01b8a5318be2932196c695065a4dbc83685b1284125be01b832d066a25ba53cc69314f13f8632d852b208113062528fe10981477e3ff8fdb28d545468a887eaa3ab35a4358915316060db46cb51c58ece469601b8a88a33f2124370488b8a661a5c4454c3f8cb601cc29c9476983350cca694733a87a3e949af927927aa1ccc7be924497af04cc09c8bd6826f04dc61f4bdd98322f728c5c5a922de0e0c8c54c2b806e27ac01489d6983330ac60c518f8b3e06de0cd81b688e700ac12c8473262a237a8c1c52f13893b3e0cd8599227111be2378ecea2eb062c7b740b1805a02c221cc439118145c60b983569d9f3b5461884711d9d1bbe39386ef1df9250e01f8236887300dc4a14437886e10e4a8151478cfe451c4115165802248028a3c72b23691dc6a7e8c5a838f098c3b841bf80b606fc0e3940ea0ef41dc5fc5109a99e01341c49335221144be003950aa2470aa415141238886048a88ac0b5059a47ea87fc07317f141de62d812919913e8615480f082ef05dc82a4d458b7e35127c9c05522293db63848f669c9308cc11885fd244538962de8f6c9c0f16f48ba4deb8b7e467a67fd3f91f41309e70d8c27049637aa617c00720ed11be2378ed108e630ba672cce519fd11be236846f186533967038ce106023392703c30d060e381a67fccff1c4a0c0c7244f6b9bd63a9412c8c269c973b74725830b1a093a66120823f0bf6001c11a44bf815604a425f4df3896a4d247c94d318bba4742532ce991be60d8c69840e1a256083206fcab314c9000606f800101c1047608e90ff1ed54456013807aa2134aac1d844ff89fe0f3c96750ff80be047276dc2b91db543b62358552a1d311ac229411b824e046a86fd15f0689431634282c723e1430e01580d911bd41e6245879ca0ef17ec1215073800601ea825c63705ae305a06dc0ab025a036a30ccfdf05c9036e23684bb0c36036a25fc619097e451a812c5031e4d3fc653f83ff14f92ade194832712ed27e634392ce93db06444a9407180e227e403a89ec80e301c455b4fed9fda03f408589c69fdb261c0808af09fd3196c5284fdf8cfe1a247c9c0f9054d2f267c98bc89f732bbc3498af49ad33ee46b4869715553ee634a91d49eeb1a247ba4f559eaa51745e54fa795621a4c5544f938d26)) (q (ReplayFast.packedGroup 6 0x1dac1fa909700de00dc2d4806d00d64b94067898114b20cd41ee40cfa5ca0bfc3b583f5212e01bc01b806d019e12a452483350df203fc7f48c5081ff00dc04d8331148d033e014806e810b1be4736406f8ece01bc03682ff0ed60fd49728095212e353c0da8acd07062bba037c76705fe1dac036806b07f60fd484b806f010a2a744e58af51786075c29986fb20bd0216035808514ea25dc54b86f9271a3f5c299887310de297c404880d01362a542cd902e810b175c2d4886d010a4dac8c3933f26824c9c0bc80cf138a4d0c22d40cf833a41345db4085813a16a42eb886d1e8e154c2438085091a4d3c1dd9415031222cc0e1876117e501be3b5834705fe1dac1fa9097019e01bc52740cf85fe1dac1fa806d0bb2425c2d4806b0e8243d42fb8513019e261c4e3845b08ae166c32d847b1002206488e40cf8b5243d43a09097041e17642d4874121ea17dc289886d013a17540eb80cf16d624dc5dc86f901fe0d2c0f78179250e17fc3038711203a219c8c640cf8bb216a403590970e8243d42fb85130cb6033c5b786f902423fb466b91bf19a1033e32d859b03ae179c2ea80ff2182148440088030b02161c0cf81a123121e6434e88db2822439c21980af094e1ae4067890522250bfe3b3838505fe46921eec5d90e8243d42fb8aaf154a144c07f84570b36196c3c8438585fe1dac3b38b8e86f33b345e14347939616a43a090f506f10bfe03687330ed61cdc036873d07ca0bfc01b896f07ba1ac46b489ed01360d1c2eb9039070a39a21eec5d900da1cf41f282ff006e01ac81c819107761bc421d92010b36196c1ee86950e7621cc4378809101a1dba1eec03714cd0bfe3b587370e7a425c1f285a900da2ce434a877701ea1ac41ee86e50bae064417f939487bb16a42eb886d03223c3c9fa873b08d621cc3d887370d622ce441d83dd0136263c4ec47778e7a0f943b58b390d2a425c2ec877712ee40e40c894cd07761bc454a843b0e76196c29c8d168eef176434a876b00da01ac787873b032253341dd887310de10ec3d88809101a0f742cd865b0edf451423c43dd93860f74576473d8ede1cf401b8a4b00521cf63b58a7f0e7a1dbe3b785d720720e14226476f834a1764464473d8ed61cf42eb8f0f135a0ee48b389ad01a62e2239ec5d91e1e16a43b5806d00d61d0487a85f70a2640e40c883850776073421d8197170e166c32d92d310de443c27d8ae50a422e92399d2e5012e27b2372ca971672222c4bb44eb914620ec63243b9806e17541dc42e389d20b8c2754691927600dc45c44fb937200dc4ba44a9930e00dc4b6446995da00dc528445b938600dc4bc444d8b52175c0c882ff0ff50e6e87a85d90b422084a1e83bb23261d0404f87e308d21b9498843839fae2ad21bac1b513ed0d3660f8b8a86971ea43d9918929ad0b6e4dc840520c10b6632f880510510b160eb8ae48453076c9e0420f95da307c57841998bfa49c20c1cbf51af6096469d4143828628da0becbf718b204a466340bd97ee4e9462c406d80da0662037c1b512ee16a487a874100dd01b63b5806d058a1d9c1fa80bd02fa175c7c88adf1a9d05f6162806d0ed61d9c05e812f07e9042637c81d70baa196c28f857928c6215c42c87ad10de44a40f8873d030605f4084412f8bae16840da8f9128fe3d1c56f8aed0a262b34577946324c102f6036876b025e0eac3b58767058a2e3c036876b0ece0fd41fd82c5017a425c4c381d7110622144cf85a90bae3d1c88282d90a2605e485581cb287a0eec3bb91ad032e1f8c21d8639041e27149e986931b16477c1b187b71a92471c94a83fd17e502f603682c50ed61d9c1fa9097045244148c885d70df217542d483fb0042424416d893b15de0d2c0bc90ab0eee46b41a6905b26d61ccc7be8bf3177e171c3b180ff017a41aa1a6c17907764d045db879d0cb6351c1b18d888697075c2ea90910bae44a40f787b710b21eb42bc9047200619548ec8bb727222efa16dd1052322175c2d490f50e820b6c8948179215650f41dd91ad282a1f8c226820e85b71edc42c8579208e196c5768bb903ae4762114c5d50b522b3484881d716da176487a87410bee2dac5b7851301fe115c80187ad10aa24740f7412f80da1dac3b38021058a04bc1148a3713962fdc03985a10bae2ef487a939d1f3a2f0a114c229133e3fe44b142298ece17548488bf704523fe437c8a311b3643d451791bf209908a65b68a1121ea01cc5b5412f80da1dac3b383f500420b142d49097025e251c4a289cb15ea175c0e481d1220a05e40c78197034e14a47be80230452171c2578d64825f0b14036876b0ece0fd41fd8021025d0b6637c85d5225207bc42c87b30af221d432d938d13860b644e2420f889e083a16cd00b211e276a097c5d5212e16a40e481d102f2065c0d3816b025e0b6c16c85d72322063c1a588831efa008c2e384af017a12cc4e286931fda33f21a5cd970452234c7be80230b8e12bc7dc422983ae2fdc0f78c59025244d2097c9ad039216a40e8816b034e065c0bc85d5033a175c8c8818f025e234c1a68aee825f075c5fb81ef1ae21ea40979136841f40740114169a2a64992036c76700da1dac1628b8e80db05a40368199858a1dac53f406d8bae1684036876b0e6e0b140da8f910332083c39883e515be1e7c59c8dc115de3ee4495420f80da) (q (ReplayFast.packedGroup 6 0xfac0368a0b0b2e224c44883df140a3bcc504810713de23ec6de90f0820f0fac0368a0b0b2e0f7c502938b230901be07a80c7020e0e341f58b410baa0f7c03788f311de2b0447d840b0a4a064c215842902fe53342ee81c301d6456c2278b430b1a24b42b987a3041605341c793e9160d05fe5a086b1168a1a4c11d406f87d62d04403882d0f56175439190f12046485c17f86f102f203140bf88e90d1a01bc2ee8cf10ae6113c47d406f87d601bc5a0438d81ea0c1e1f5806d167d08ee6d78d7d05e635aa0bfc693158a53342ee804f1585041e1f580f51682031c1f5838d0b32066c89c81d70baa201c41687ab03e202ac2ae817f1062212c85a812707be101447888ed0626041c08582fd060e08ec5a390e10f162d0c06e92350a8a14bc14f8d66871b066c0eb85d507d60f7c0368b490e46475c3db87ab1fb607c4923873f018a2d3434694cd0bba2d2c10a87b9169d0e162928383851e0c7421584291c5d0de608a8f2b0b1e082a1a5c69505fd0cc62028f1285ff51e4a3240f5863a1ed2063c3eb07be01b406380f516820bfc5058a0528a6256a17fc06d05fe201c4168fdb286a491c4c942ff933215ac5a440f581ea031c2e983df00da0bfc522896b145a165c29891331dfd0bfe17f806d26a628aa17fd465285e20b207ac06d01ea167c06383df05fe27544e087811e2e3bfa07ac3eb018e12dc35880f50fb90bfe1f580c7096e1ac406b80f50d323192107c5a30891070e2ee871c818f0fac0e1820f168217541f583df00da0bfc5058a0512b6223c2f1853b104a165c0ed872321e217cc415882d105e1bdc379868d0d1e1eac86a94cd0bba485c50380c5018e196ca53843b08ea15f422c879885ff0fac03682ff133253342ee804f13290bfe2148329298508a629c8073101a435480c8330841f070c1ef806d069608a4107896a84530f7c036822905fe2912114c5d504520db6909882d0f563f6c7fa422980da0f7c1148a2a86970f7c1a583790baa0db41a5837908560faca66806d139a196c34a831d25d615fc6bd437980da2754a6685dd009e273a1b6c807105a3f6c9c794cd0bba013c4dd434b865e1ed21a3d46521e214dc039882f21aa40648bb4331a2ee248217fc7751459083e4b4820f12c10b6e9f7880683870fac1ef806d01ea1ac40e1842b08520b6c4cb8b4d168a519429d90f1105a1bc43d5902302f20bfc2ac85a30ae2123405e42ff865235e216dc695245e26f44e8820fa8e24f820e1cb411796274c3ba8bb08363174426041a1a71a1dfc927419f8e46076c3cc418783ba2a2a0a2d15120890426039859d0211050e23b880102021af490e41098a7241146ae865b22fa1faa07fd17322a9033e02e8f2c80df1a4c59e406d819e00dc3b38a89019e04243b380ff0ed601b403783f508aa1034932814d1e8d01be06781090ece00dc036806f07ca050c46a901f081a23d49328c531ad20c9ca70915306da39a20a1c0cf006e03fc525406f82121d9c3b583f700de3e4446a809d030e01b2097c65b150101be067806f006e03fc52687db18bd0426067803712e60424067876700de46948228a7922c21faa084c06d00d6033c3b3806f234a00dc08483e512e600dc82287e90fd63f6c80c9215291e06c2084c0cf006e25cc067806f006e4114912906c80df01bc91180cf8ece033c3b58b8e819f1dac53f876b0e6e01bc03680cf07ea04bc2ea8737021206847fc899f21222db2084c7370385033e3b580ff019e04240a183e51672175c56f86950ed601b457780d70992175c2d085d528fe3d1c531851302f2131a0a1c1430212033c3b5873701fe01b41fb814511aa02740c3c5a10bae21b4a3f8f47071a298c0a9815707224d3c7ab94ff0bfa180c17490f90eba37ca0a2cae515de491c439886f0f622034811817912a650f404c86f123562ad20a1c109019e1dac39b80ff00de01b44fb8a3102862354519851902f6289c1f2840d24ca2ce43588145029a44420bdc5190baa1c8c0ed85e482133e44067c76b0e6e03fc06783e50e622ce434a81090d6203d42eb935b02f6261c8218aee82131dac06783e50e6e01bc0368dc1033d033e067876b135a175c2d0876b030e0ee2067c06f00da176406785a110da53348b5809f002a005c02c805d087e3cba07fc06d00d603fc0848327231d0426037876701fe07dc61540ff8ed629fc037876b00da075c3b380ff07f60fd415481090b3e066c0da806b1e8e06846b28bd924121234a1b410983ae28dc50885d50b42175c436820f021228c47eb938d140221cc04c87b120ca461a084ca37041e049c2eb85a114221be444d8899113a227c01084b7234228cc0848a2f013249e45008179289244a442c420f946e070e4b194351462068687a87fd073503fe3b581b50ed603fc1f28b390e621d9c037806d0b42175c6e0924b09d6067e2eb85a110da43d4931809f00b20174a048f2f0ebe0d0c31240ff9a721d9c3b581f700de01b450d80cf01fe2ea41bc89ca81ff07dc16d8c190771033e2eb85a110da43d49319165013e004c02c805d03d21d6479784ad256501be3b3806f006e0bfc3b5806d00d60fd484b80cf01fe2aac52c81b513020cd4299841b08321fb207fc0cf05fe1dac1fa909700de00dc03680ff1492294c37c938d1fae21bc523880d01363fa42bc40ff8ed606d453c40cf85fe) (ReplayFast.packedGroup 6 0x12a620584a90983116c4af44a992be27fc3b48a250cba165c779886b112a225c50f8dbd11f50ee603783b9081605a450c43b988161da403783b324ba149450187c507720d7c74e8da482d323d40b4930c862b0ca418a42ff8b9a0bfa0dfc3a7037d129e0379374886f01b46c641a9886e06a2243c06d299511de637912e88b701bc3e1441d80de107222cc06f226111560379082889301bc7ae439d80de0e721ccc06f07310e7e037839e872f01bc1cb439580de0e521fcc06f07f10fee03783fa87e701bc1f943f580de0fd2220c06f1ee510fe30286a083ff07fc0ca443386c2236220dc5d7267d106600c8f8e83a71cd40e944178b96145a1fbc06d1ae50fc629c8fd087df37446e543ed8bae464a1f3c53b07cd0fae2168d7a87cf0ca41ee434b880e08ac19b82811ef60d2a1f2c0fb1f9a3dea1eec6df0dba1954346828b265e0bba1c1d309047e0d2e0d59088868728940bf895e841b01b41ef406f80da0834543806d00de0fb410680371719083603783ed07ce083401b8ff1064e105c3f78fff0b2e33042e58343151e2aec1a5434380de0fb41f3820d006e3fc41f883270b2e33042e58343299a2a0a1a1c597064e00dc86e87e70fde1f7c7ff85ef07062aec535431582020c52106c06f07da29fc10685cf00de0fb41f88b3907ce0d0c1ee8ae509f6090e0eb824287bb01bc1f6834307e22ce43ba89ac86870d0c106806f07da0f9c6f6434380de4254106806f07da0fc459c834307ba3bfc3d5882d100e0dd21a1c06f0bc208341f68375299a040c0278aec841b0fbc106806f07da0f9c5bd420d80de0fb41f88b3907ce08341a1828f063a0f946ad420d87d601bc1f683e707e208342ef804e87d7076c2e7806f07da0f9c1f8820d100e20b43d581ef060f05e47b78b86841b076c2e78b39051e0c74412882b105a20c440c87ab10963bfc0f88a31018a17841068a2f07d643cc519868d042908361838b39063a226c44f854b229a28cc35e92930d1a13bc6f584ed09463d2c257844725c6394c89580fb0ec608321f7d09500dd0fae18e86bd21c10f963928f4b053e02fc3a985c687bf2e3401b8a86870b0e144de43dd82062bba1dcc2a927fd0e6e579803714ad0e462df907a871f2424a3743838b6216bc985436d82ce4612198c21b23f21a0a183c5350a4628bc8198a3284771adc34a831d0db5082639181db0b9e201c415882d0fbe1eac7ed9023242e443c39f8179018a1bc49b0419f8866156c0cf41c38412082c2c6949681eb06440e1406f80de02be036876c80df01b41ef83eb00de03d45a080af14de29a439185971de629b40838fd4815f02bc1f583df00da0c1c11d432b957e23a447588fa860f0fac1ef8b370e46175487882ff1e1e16fc2ee937920e108ee47b8b4911f22b1c0c8840b26f206947e0925d0b7e1c8478792bd10d502be0eb85e70baa0fac1d183df04760c1c2cb8191104a3f2c9bb81c9105620b4417866d257a01ac3d58fdb21aa2f4c0f88675166e239c59d8ef321e2470c29a847b0de61bdc05784588477075c2ea83eb07be0c1c0c88825105a1eac0f88b3721e21bc483190ac81eb03d4544806f047603d40c88fcb26ee2494336842b063a35ea11dc23b01ea01bc1ef832b06624de40d285bf11910cae1958775136d0cc64c5877515d50cae0eb85cf1382090e068920c847703d40368b9e82ff17541b640f581ea01bc1ef806d02fe2a442e68695047625d40c887171f9629741958a8c84771a541ef806d1522165c2e6853b0bda20b43ff8fdb0e7e16cc1c1417f8e4608ec07a806d150d03d603783a301ea06947d640f5848601bc0bf80f50baa0f7c03681910e2e3f2c55e8adb0d2a0cae19590f2848701bc0bf818d00da090c20581a50416045404e892921f1090e121817f81ea01bc1d183df02fe0cc41c7937903aa26ac1c2c5d5070a51921c7c3ef13090cc61d183df00da2ba44df89351266102c9bc81a504161a5419785bf0b8a53ac787858b0b561cec3b28bad10e21adc434417f82fe0cc21c2d4bb10590cc607a806f07460fac1ef8d6d00da2b844da81a51c8e110419780d1051e10ac64040f583ee175403783df00da03d41988385104a20b43d5855d02f23f2c9bb8ab30d2a0cac8798b7c870b0f7c0368b82848701bc21583a307d60f7c03686950322169438b8fad1ada3f2c4508ab30cda0164594841f0656090c76b8e8681eb075c2ea806f07be03d4412882d0f563f6ca17896702fe26f434a81070e7505fe412882d1fb64f9a07ac06f07be01b407a89bf286a318c5d781078bba3c3a07ac06d136a1c8c0eb93be80df01bc07a83eb14cd03d603780f5020e296420583df15260fac1c2410781ea01bc1ef806d020e27a44eb89df0b2e17349f08ef310e627947ff85ed0bd614ec29189e312ae40cc4f3410780de05fc083438d8b46541a1c1c3df00da2a44197942d21e62a3c1a5d4cd151905fe39180f500de08ec0368a5700da230c46083eb07be05fc4bf88fb00120a7c1c1417f8d2a0fac19792eb0d6201b4a6685dd1546196c29c8229109246ea07ac06f07be01b407a89e913d6277c0ee946510561f7c0bf423b8b9a0d2a0bfc4051a4d03d603780f507be2a4ca41806d15624e8c55d8aab299a2a9207ac06f01ea041e1ef8a7c81eb07743f091d6818f17442dc406f87d6031c07a8b4100de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x484c29d9243105624bc4d98819290e44ec8928b9c851f26346c289b68507029c0d2840b0416045404e8207074602449bc85bf074e1da49b285a52742242c3058611282a24bc46e89230506467437c83230d7a0cec747428383ee4d9c21691e106320caa103c0a7034a102c10593790b7e1da42e780cd0b4a0614a0a920f292d075682b866d03aa081c20f422989ee4022103c03f0f7907560d285a503a10686003801303fd031e0d280c682ff1b1474240c7840a4e0425040a7814e05fc0638037069505fe0638354814f029c0d080c7850605fc0c080a7018e00840ea81e308161da4403882d0f56081c4718229168247fc1f0819702920d3c844880f065203ec4868b98845305fc9d98282840f4ecc4db417f814e1da45ae82290d6e0a0c4038207014e20c442581d50042031c0bf828e85b749fc6c9428f83c6102c59783e102920d3c4078329224e2d5a114c8f503a9081e05380c7133507563b48283051e029c95281d522be07be205842e83ab029c14188070ed2031c16d822903aa029c06382830ed20b6c5ae943516ad07562e780a703de05e441687ab085607520f7c82d0f5607bc0ed8b5083ab1774053840b0ed200840ea858d0b22252c7d28821207a1d94303860d225649b408b86c283ab49e42ee853b014e102c3b48021018e173c2f48207041607542e181f1018a0c1c9ea87e3237e0d0c3af8f630d86164c281855f05c50d0e312872d25110c1e93c85dd201a15cc2c5844f0eca45ac6308503242108a6403882d1fb61eac1838b411662443c92386f1166a402c2ee8807105a1eac417830704522cca183c5cf02fe4e7c5b442db9352201c4168fdb133a491c4d188e10bba1c32141c28303c6029c01084070ed2031c16d9213105a3f6c183834302920d3c4078a25271a287a1a7c8351ed10d0e1f0834314050b6e063895e850728643b48a252486031c0538a0f12ba00842058769142e43c4a3285970de220b44178831071e2f543d590d5109605e450a9217201a1774470858b0ae6284c3b2843b0a6e1adc870865b026a11f2063c283018e00dc16d834ba28247fc0cb903b16f50b6e06383548507029c06381a1806e2d4a063c1a1018e1da414782db2075031e053840b24ba1da406381e311ea40ec15292650d6e163407d83dd16ae105c5ac40c7814e102c92e8769018e0d3c08a85bf041616345ae928326aa2d42063c34b014e102c92e83570342201c41685990ed20a0c06392a50b9e178c5b48b7703b612946c18d8f179e0edc3bd40c78ed216641418b5116ae076c063434b814e0684952840b06f22d64291834b0a96364a1a5cb550bba013a141cb7916ca3bcc5ba41a1860e102c3b483b9050623d415292650d6e0d2c07d8a251442068450f4283860e1da42e78283069e170c807838c85071da418383b90b9e0d2c22c8282818f031c2ba8ef288b3289478a8a188773029c205925d0ed20de41dc81e311ea40ec2c683dd8bba1a044b892828773102c1bc809d014e49743b483b9201649e422185a30a9650540ca803d09323cdc2c7820687730c1c3b485cf071b289450c8a1d07074c8c83a428394520a0c521434b8a5e148c51f4307814e283216dc19723fd0a3e8a093b317090a0e2cb91da814f0a3c05382830e124a04a7a840d03c601bc395932d12264e5c6d98b910e261b0480840a7814e00dc5bd828f014e076c1c1828305b61c94403882f0b3201bc01b89ad0e12177c92c8b8904520c1c90342db851e0a0c05381db07061c24037872524b211542ef8599006e2e24297834b071a0ebc16d817908b10e3611583390c310e1603794888707029c1aac03714350d2e062944111fd0a3e147806f081a05a2147c2830e4a029c1478331806e2dea147c037167201bc14784551046358216dc03710862c52141c0a728ad08ee1f294b707b9070e90b87230e7e03148bf40a7814e070c0378209865204f20e1c0a70652457c0378e60819b01bc6c640a784760334403882f203243544068599081601bc0e180a7074208ac104887f110226aca5e873102920d2c14e828306aa01ac32a8665135e14d4a6d847b0366160c0bc87150de20e7a104c22b07420cdc3b48209136d029e066823b0386102c03782db135647cca5e814905360d4c403882f101a173c4c6888121a2210c78c91ab0e1e05e44d786f10b460e34053912b06610b6e066823b03861da4403882f0b3226344db8f191de626bc47089b0838701bc205845b067645e40e1925d0ed20ee48f994bd02920a9447a903b24ca409c14d836f013a3c9c2c6805f225617ec8ad9385275a0bba0e1c40b0386201c417880d0ed22c74497893110863c648d588fb02f22e54378838c8387201c4168fdb0f56173c391910f0e7e35cc37881c30da61b2408a8da32982369a11dc0cd08161da4037823b08b60b6c0b48807105a3f6c3d585cf1326270418e86951e3a50bc87985b721460e1477a89ba84770334403883110961da42e7838305b62634868865d0e1e26444d589b70476404216dc99105b626da1c1c40b00de05a41c183b99626201c417880d10863c648d58179122a245c5be86f1071a23ea1c1c40b00de05a4292925d0f8a08741af86e90bfe184c37688fb069e436408a85bf0b86082c807858d1f51033620584c1077212a450c895f00de05242058383067645e41b780cd13fd) (ReplayFast.packedGroup 6 0x83a053c2e505de0a7435540a58e064d8a038c0a501222b8c06481db014a01c40538b9917c626da053c071014a032405380f50b9e209441687ab17323bfc7fd8b4102f208048ca89b30cda368c2148d9481eb173c412882d0f560d2a053c071014e03d406480a517323b344db40f5874606442d2806f031a46547e581cd2562065c3ce8d0d0e1608d419d882507ba21e441540a7814a03240388405014d03265c280a5819202940388f1501222b72064c09115ae029606481af01ea02940489465248636c40b340f5814a01c45bf8b5101a351947cd882c814b032405281af27165192052c0c90b4a075c2e780d128ca20ac4168f430f5650bc07a89ab0a62034c84086931fb61ffc8d48877014903d61d18fad032e471c1fe83dd06762cda068c07116fd032603880c916163c5450f40c994322094038942516fd029e85a85cf1e12290c78f91c6814b05e42b8843b23bd01c60528b85014a029c0eb807101ea2d441db8a190b4a209437c882d105e44a440690d502f214ec93c83bf16f9029605280a781222b5c038809101a203d42ee85cf01921694412882d0f563fec0bc92790ada403421d86f1014d034610a807101ea177404888e124862b3c1a389f0814b3c9407a407181ea01c405285dd20721bc40c892790b4a15b421d8127104a20bc88092d31729029e57c80a706f1029603880f50122034451680a515d5034603880f51e4a0d3a038c0f500e216940f88825105e16940c885dd207249e42b6843b0de214ec9698b7c814f14ec32d91a7105d01c607a807106562864052c5990336319a038c071014a165c05340a580de32ca038c0f511c20244093806f0b9e03440cf8807105a1eac7ed81c300e202920cfc09113e50346048839723ea034455f40f585fe0bcc0cf89ab0b2e461441790d5101a20b43d585a501ea06cc2ae8b7d02f2041e29a83be81eb165c8c2882f101a20ac7a18ab90b4a01bc07a8107074606440fe92b1208e08d48e3833b07fa0f7217fc2f3033e02444c28aeb0122234445f8ae70b4a173c2f5865b0a6a20b4417880d21aa40b40bc819115961be489442f3833e16942cb82f3077226dc2cb9185105e4354406882d0f5616941dc85cf05fe06cc5ca865b0a6a3fec0bc902c85ff165c8c2882f21aa20344158f430bba0e8c81c819103fa35b43789279136601ac38a8cc517290bce0cf80910b9e0bcc4c588d7117e2be42d285dd06f214d48dc42f3833e08562d281f18b2e0ee20d9d00b282a22fa0cfc19f170a08540f8819f135617740d9804f16f906ce412882b1e8644f407d819b105e406441687ab0b2e02442f492790a9605e497981b3108603140358ab3067a057210ac19f143107c60488ad7033f165c0cf918510563d0c8eb81f10b2e4614417882d0f5617742e78ffb02f249e45f88a3c83e3067c2cb918510563d0c8eb938a833f024457185dd012207c40cf924311c2105a0f8c5dd01222564470804f1311067e037872303b6165c2ee84b70122173c41288e121e20e3c17f882d0de205e434687ab03e2031410a819f06920e641d0866d1e6a368a0cfc597071e076c2e78825105a1eac0f8802f1062212c2f1882b033e1f7c87886f30dee1c8c17f809107aa0f0410980ad056a19dc06e878b06120bcc3b990e10cae2bdc291838c882f35d44f843dd80de4d421dcc38f18164eda1dbc4f3100d0e5e04889f50eea27ba1c6d29b0bdd0de62f58af883fb075c0fe436da272471c07d82fd02160c4ca4890e11442526450f41fda32a116c0bc83fd20621ebc0fe435580de383a1a7c09115c50d2e512908516b90cae0488ad6819302444fe914115a9029e1fe90b506da2892048c0a7212e0324048833083e701d49d34185834a231a08bc06f271103262cb81db0122029c2e780370696032408b85ed105a1eac0c281f317c62e220f9c09101920caa0c2c5cf20ca49e208bc53b068649e455c8189022d03261a580c90b2e076c04880a7034a173c01b8feb21a6415c04b818502f202741d4834f0bda20b441787ab101a0d54913871b0de2195480581f3018a0de4480893b0672453c59c4379a1a606240d292d1030a027404b90571fd60d04141811104ca05621aac0970e1e4fb448c8340869f14bc291893f117e2efa1a5c5970122173c01b834b295217b441687ab069e05e498f434f86960d3c2e78597006e0244a5485ed105e17a4a4e876c869f00dc0488b86869703242cb8091014e06942e785e9006e3fac3b6834b012a169496885df220a0d3c2f6882f28c62e1a1a7c5130f42528429a84ab127224dca46434b814e06947f58091006e0ea448d89191099045e44185230686045c4e381191e19045e289853b0a460d0c4a489c70046045c78643438a76460a064c0a7212a0322195c03713590c662e1850c860f1d8c1bc42e3843a085c1cb428fa4560bba141c0231f0e51b2103c5eb0a6a197c94d4185822a3642064d4570123024405393650b9e081c1418915034a4de42df93a10ed24d1c2d2840b041607840ef93650bd20614a438023074e032403185930e1e1c4c334828f266244ec32e8b20851f144c24f8baa85070244053936516a2029c20583a300de4ec2103c0a7034a102c1058115013a02449b289151215024614180a7034a102c1058207074602441d380fb26f2077c2e285bf0ed2173c9a393a1051e)) (q (ReplayFast.packedGroup 6 0x183c30086b3256e03c44aa88c3129e1a6406b88ac81e310d4036923305d5003e00b809d086a003c307801d0c021774176832b01e1033606688b085db183c30082ec819b005c04e8435001e183c00e8601019a4adc07885dd06571ab43c740cd802e183c30080cd05db177417640cd802e003c30786010d660cac06682388657005c175842b06550cde19b88b086770c9c87043378ed200dc48d432b802e21940684309913e00dc44642ff90f600dc44242ed8d5a33c2175c60f003a0a8c10542af855e0bac06842ab9bb2379c1b38d148503005c18e80d0842b00946d28d61055635ca105c2ed25520342083c74d24bd03460688a67006e2ce43b58b3e81a303445338091157d03462cb8a6704164614416882f0f56203486a8b2f24ae280c2d282151682421c851817901a22cf493c81071675082e1058b3f14ce00dc59c8769006e033459c420b8416299a10ac0370ed22ce20c2c185040643e2105c03718b9040618b81010209082624184910b2508065e08037155107f601b8aa683ab2e9c2028af2839b177ca0d417f8436486a09cc0e5095e23f2095c1111d023a1c3638e888223044436886cb1d1504460bf8e82820b373436786d51dd9040636686d71dd503ce079812b0266327a079ccf90272310206fc3651a7902161108d3e80e306948d7404383ce0a6c7bc40178ed2005c10a806d00862e7a00bc017042a01bc0368043039a2a1a021c21507c201b403881fd042a0f840378100802f0214100821500de0cec02180df232a0254a0382ff05be038c14080170341037e10a8421010a0854037802107c201b419d80432596037c0d28fc124ba044410540df842a01bc01092cb010a080433683e100da0cec02180df083e0b2c0798105097103ce10a806f07c201c40798100822304440ea820885ff0214100806f00420cec021809527be43ac210876525aa32b479e42f38bba0982152c32329250a7629a8a80852f15149a5410180e229c2079ca8914fa2a042e68382803703f40808a54801b006c00680f3099509562d28f67252a4eec130424f92e602444da424993ba0244511423b8a7a0a5a042c7690109083e80c880d247502163b5824f010a083c0388b9e841f0214021820f066e4f144c041ef9eea0a9a0f6c6d11ce5064e04393c2830714b414440858ed60212070c08328bd021604280e100de083c19b804303dd0216042824f00e2083c070822b008604142ea818302f22b844da8fc71705060e1ca839f06921bc41de8b8281c30214070824f03262d6c0f681831ff21be4a1a886b1482196c4708a3a83db09244b441cd96b63fe45114193849e021407089b50b4a2d6c2ea8b83286a1be483a933d172e21cc437817911c22024406949f172503861078337039a01c2042ca870b9a25cc10781ed08160cdc021853b115e22c419485970bda20b441b88311fb61e5c425808514fa41d4538806f04560f9c1f286b70d7a3c0454284a7032603842c784650d05038678885110b860382042c329066e010c1f08149047608ac57f808514e107b61278a4b12e62a1c0f69464849f083c19b81cc8493269c7fc89d4820b04145c1421580863632107c76b041e457c0e68208841f010c9cc420994b601c458d40df976601c406f41ed90563d0c0f68a7c839b010c7e941c3809e2a0209ec6d71b4504162028ae080871dac3b4813d0086041403881c307422c6a0e1c071039a070c104418383062ed2104c07116222c7c38f8b2c820b010c09e8a5b020a07f653e91cd151107360e681fd00e2288a0fec07103e30e9c58d41cd93ba0e9c52d418394563fe45b3413d88520c8c09e40c9830603245f7825b1a8d06ce1c394a480871da4021419f89ae3f9a021c76b0085059e2ff835a81eb1bac9f24019803a00440048019032d03260c1825704aa2ff2053c5230a7625f2021c3e10086029c2d280c901ea059c0cf40c988123e1406492c527ca41bc8e8419f8412263207ac4090e62010c96580a707c20804336819f0cba03d20cfd39b162d03d61d18d5707d6093c1248bfd1a8e0224a67819e814f010c1d680a700860eb407a81678cba0c8c1f540f59636033452d40a7881203d433640438ed60f840b381e3080e010c2ef872b03e1010e0b383e102921cc40d985dd261a0a6c20391f3066e0e8481d902724ca3f8c0e6858d0b1e443430993c719fe08b4053804305dd059e3b481fd02ce292a0fec167074e041454389dd033607f42e485dd24d22a0c415883115121a4c2978f43109652e42db9021282e07e20fec5971512406ca3786f9009e05e44168a810ffe3f6c2d192790ada429454141678ed2059a0f8c3d703670e9c1d0836a82cf108c3b581670366070a0e6c7311fc60a9437641c3820a3fe45cf41678e62070c0d983a707c227ec0f194d902cd070e3b481b3074e04143b58a23211a2e7a0d9c769074e04140d98769074e041492b81c30df228920e1c59724ae4614415882f10623d0c406884b208e0db451241b3812227cc2cc80910b9e17bc417880d13e647fc2c38bcd15c5029e0d98451008e029a0d9c0f3051e18d4053419f8b4a3d9c130857120de063c92a8c72819319b496285fb0191033603884090199065e8f98fce819b01c406683a100de1cc49658167a45204f417b8d5281eb168c1d0806f258a17ec8e880c906e241ba064d2c51f62) (ReplayFast.packedGroup 6 0x34208bc11701a10a3e14780d0833f067c0684019803203420cbc19701a1005e00b80d0870b0e140684169855205a22a9c2a91dad14de1548f5887730ee406845318552451a296c2a91d390e8e1d180d08a530aa4a8041b9855206e2292cdf101a114861548dce8a2f0aa46424477855211da28ac2a91341144615490ba8a1b0aa48ab44fb85523dc227bc2a9267113ce15491fa89df0aa48da44eba0ce0342265cb1901a11066154841889930aa458744c78552401a260c2a9119512e615490a089530aa481544a5a13e0342250c2a91f5d11ee154915c88b70aa485c4459a3360342228c2a9200110fe15491dc886b0aa4a6a442f855242fa216c72901a110ae15491e2884b0aa478144238552208a1c3c38701a110861549382883f0aa498b441785524a7a205c2a922a510261548f48880f0aa485443fb85523eea1fcc2a91f790fce1548f4e813b027406843ef8d3e0342170c2e101a10b5e16b80d0845b08b4068422f845e034211cc2a904710b4e16980d085bf0b7c06843e987d20342166c2cd01a10b5616a80d085bb0b7406842d185a20342077c0ef01a10b3e16780d085970b2c06842c385860342164c2c901a10b1e16380d081cf039c068422b84560342119c2a9046508d6154823484630aa4118429f85520a7a07bc2a901ed0bbe17780d085d30ba406843eb8d4a0342172c2e501a10f9e15486ac87cb0aa41fc43e385520fea1f0c2a907e50ce619c80d081c7038c06840e981d2034214dc29b01a10f7692c80d087ab1aa406843d1902e4d3406840ed81da03421e0d0fb00450d5e92e8356844f00ac98a82268573369469f82b91ae506163428088801f003c0c2417f801e05fa038c00f00e10efe007890e877b003c40540c7801e031a141c00f0505065e00781968773003c37743b7801e33fa1dac00f27f10d060078340875b003c58243a7801e10fa1d1c00f1b650e8600790c6873f003c86441ff801e07fa1cbc00f24d50e4e007944a871f003c895438d801e14a21c3c00f27090a8e00791628543003c96e423f801e3df2110c00f0dcd07c600790f883cf003c93641bf801e473a0c6c00f0e4d05de007908a81e3003c82940d7801e3c8204ec00f1df9022600786168047003c0114085810a0e9c1a340858ed2021458e8089010a0d1c1d18a5b002e034458486f9238229dc43940898ed60d1c0f8808581ae02241238017010a06341d1809d26364c94613409d8cba02141d180891d490216042842d013a035c0448247002e233c0788f6a813b021404480d7085a027400b8247254e08fc61340f1848e19b4a018f85010a005c80080d7011203442168425039231cc07892a91f32478c15082a302b645240f3906f0a96513a078c0170ed2401a06bc085085a021406b80f1012e091c33640f1a096091c98292be81af005c0688089010a054415e8247010a005c60b863b1e9e343493b4089885602161a38429048e005c042866d012e02241c693830a96058a044c01701ae0d1c1d18247010a40ac0688c71016a500c151408581ae0d1c1d18247002e39241a383a3048e005c06880850112032404b81bf01e22c3411092b91b9503c66fa8edb1ce5021606b83470746091c00b80d12582021440a8ccf02b102161238097010a2c32044c00f01ae0d1c1d180cb002e3eac05a80f100fa022482a8f7d02ee0f4420c40f1848e005c40a8ccf02c2137c4d0932081af091c00b80d101ae005c0688247068e0e8c0789237043a0e1c1c6cfb3270619b422f84e509be4cea1c3c247068e0e8c00b80f101a20fbc95c92c281af4c1406b4177801e07040bb4383881e2c9c6a0437f971e1a4c5c4437995de00dc529436d9eaa3e9c00b803717910dae3d08bbb0a3e2f121a7cd0f0a2a34f21a5cd0f1a7a0da46cd4349a95252fc4e443478502530a19fc9271ae10cde19b8d8306ce366a19ecd2d1d2e0d9c763433798960aec690432b802e0caa00ec017003a0342195c3e301a100f601e90928197032c159891885e700dc45342e7a0d252aa159c037115d08761738dd301a1032e065842b002e034410d82171a8618440658603002e03441f186ac8197005c06887690436087419e8611042e180c065832b05e60cdc6f482b30d5a3a6a195c21b043a0f4c48a40cb8436085c00b80d1246e374c30186110ed21acc272832b0c2a4a24065433d8ed20cac00b80d10c2a086c10b821d084a374c21192891d210cde17983b5085a3a82179c21b085a38ea065c0cb05e6241a195c7690656240c00b80d10c22086c301821d12221ab434a8e9a8657005c068821b042e10942118dda86134a0406842ff8bf63efa176c06d081a3f8a175c5bd24cd0a5e007821b23f106862328113270103c68c08231008a0aba06bc23f19763a64030931d1ba6137c0b0409d802a01f404e81c8819b2dc401b8a7a813b003c00881a0803b0f8c1fc400f866e035c007809d0c1e182430086ab003a033433382971272251c49e852b0cb61a4c0788ee4852f00dc3008609003a033433380d70c1e1aac007809d118a22ec34988b71e7e03c62a3876c819b0a5c04e401d801e00748c8876c803b180406b860f0d56003c21a801d019a01b42d083bb269e252c777837f07260c2417f820b054e03c44a3893d1fb222d2078c0372876052445440d7813a0cfc066c76d001f003c066801701a2))) (q (q (ReplayFast.packedGroup 6 0x9e01381dd006e08e4017806f04ee07ec0e38a4b059604ec88d80370e9a1d4c03780cb00da3fc41ef94a5209e4a5c2b78659049e15742c48572804f07ec53f80dd03f608e4017813b0e9a009c00e9141209e286a06ec06d03f60f7a017c23903f61002013c2d305be104c165806f04ee0074254833d1bae02b414c87d10fa61f3c3fc878d005e2fb46978d21004e04d430f80dd1a5212dc25e90791a5500be00e82df0952104c19e927d003a0b7c254802f08260cf41658dd7015a0b4c0378277066e30b47368eb7026a037425b84bd20f23afa19bc2d300de00741b38e5b1d2a3d9c13182f11a3108e60fd8429003a01bc21a845107c613ec11c843f067e1d440048c891b6a0cdc19e44a98952312a214c62f0c5a01bc03685c90852178c1d545c98c5a18c42ff806f0b9218c4316834b869600722f1c76d0ea609822e4cc7301bf037c00e45bda2be09ec1d4440180da16f2053c0a7006e100227bcfe507861bb225fcb6f0a4e267a254cca506ce3252220ce8d1a460d9c72e443584ea12a2156c01d055a0aec72b84411a3a12e421a8e4488830d841b38e451c72059c21ac26d266510c67a683e307c21cac8b68d430a2213ca1f2c33f09ee0aba1e6c023078b02fc79d431b80da0b9601b80fe819f0f141e380ce856b0b947ef81328563000c1e642939ca20c14715413b87ca04ea06ac83b01a9084e395843481ab25dc06a8a968423094c6e240b188ce4e0203cc0791c12092c60e407984b2093460740539932313a016c2b106363224058802d17ba110464d82b51c7500b6058829319120ac401684710422084c15a86211c0a1f9471d825d0f0e01bc00e84b90466346c2fd884119c604a402984bf030201e2109cc7904ba326c0378233185e08c2108c0b10526084c108442f824e1712149cc8905620a4c15a8e3f0b9238ea149cc890562327464185c9085d084e3e687f70d2e1f2a058cc890562391475384410b922f7475a82131d8e45a412e8e2304221f343fb80b084273a9c2e48eb50c36007403786f1042612e40b3833c84273a9c00e843104260974711863f0dea02c43fa82930bf117563428679043908ee80587490475093e0368973049e260c2be895e8ba709c43cd45cd89ee0b522e4c06f08b60b4a2e2d15f1e9916fe01b8aaa8b7b0fa43b645b98a5e14ec4bd439982ea05b41cc45b7802e1da4a7845b3832247f2294c5b31ebe14a4357874509a916ce3a784e729e116c66758ce90d96339a2d7d25d077a079a217cea7056a326a053c42f014e149c556442f814e25fa215d4c51f42139c0598ef10e8a14a214fc637009208d207cc42b079e10ac21780f9053d16665b18a7482cf08c4119800b02cd160e25a927504390a8e2fe82a285db1cc417641f38a7207ca283c7692211088628383b8810b02140da41a1819608820c2c21b030901f603e81a080870fa4021442d98d60ba21e5d123002d0ee691b82e485c70b8c06543a78c220e9a0ffc0cb03fd0bbe651842c85b3147c16c413787d60ee2099cc7105dd04b60778136813f12ac2ec809e81e703cc6458ced025a3992098c13117f60f2c0998be6826f08b41774131826204da15bcd73056e316a296c3d509d9143611f83da8797143497e8bfa867f14b4214806f09ee0f2c19f452d8e9a0f8a19fc33f1b2d143697e8bd687971d542968738830b19040c24169881a05a20e9c5df0a1903fe5c6809114fd033e1e581d2813f033c07f809e819f015c067457d83ae173c6fc801c886710cc7348e670d8a39aa219d3cd0d921b4c76142fb9c160bec72c40a388d6028a1facdff08e230321b1ce351d1e0c1470b413b802e0fd2099c133025a2f6a098c1310af904de622813b026d0aae15583631a3e0d94692436386c6397a06cc0d91811104e00b848681bf366c06f8d8286933b8c6fe83651d3d0d0e208834306911046297853313910d0e2088401107a0d0a208cbc1107a1002202c52f0a4607f4202440188022f1429389c8880314ec29189c686d70dac01b812a868f10141a38519080110162978523177d10060368b0103ba2f121a3c06d15fa07745e0431b9c863b0415a8ca0853b05e421941dd868e0a740ee8401123e0ecc01b841107c20fd44b988391472172c54284eb15050a762c1859900da104412183df0b2e0fa4202803700de032c201831b0d4e104c2e587ef15063ffc45f829d25e1166601b801d213a2a222c1c037082201b41ef858192e60b9e2cb82e6880b204c1a3c4110419090e01b8a7c819b0624011401d80de01b400e81fb019900760fd806d0eda01bc2cc81fb080a16041a3899f003a160c1f485cf048510162cc81fb00de10121a3c347012216040fd81b4868f16bc0fdc429068d007600e81fb0b6110160488a7483f701bc1fa859914ea2d7c202874d216a07ec5088179209d16c62c080910b5f16640378a748b3301bc5b1458380de0cac53a458180de2b222bfca73006e2d7a2bed2fd188a04a46474575974e00dc5484573871e51b4011455d821a1572277c3271531074e0e984ee8ae31d9c1ef456b8c6e1562095c12b155a147c551412b8a6a148c5504105871e0812080c12b02021b4c08242a38c0a12b4151455d81ca078406142a9855237822adc2a92a0915661548f7e81a30aa49534043808603420e6c1cd01a105fe0bf80d0801b003406843bf877e) (ReplayFast.packedGroup 6 0x29920c7c00b1b45061e0058bf88307002c5cd4181801639320b3c00b0579058600582b8827b457c3cd413b8b4a49bc1c64027804e0d8a090cef9024207a483f41358d7e12c2095d2c70256304c602412b84b2221a06cc273128500c601880d8809301247bb40df8ba60b5a06ece71281639da068c67f07cd033e1af835b053608bc01140cd86a6008a063c24d1c2502be37f8705011101f603e86d503d901f676a86d31ce101c66558ee11ce501160228637085501b68af828100da01c403e921f1afa02d400b92c909e60f2c3428d7f0c4a1b1c0cc854b1af101f68af806d00e2005c027c00b009d01c6036915f002e002c5cd85b709be35cc7088d3f1ac2334c0058da11dee002c131813c80db457c00b800b00da01be62d94f31ae501b6005801722be014415b8dbb002e014e3a7853080a336946b982bb18b5013e90f82b8804b00f42d280e0801707ec005401d854e3c1491f400f8da21b1475e400b815e002c067800e80170cac066804f001e002c0128339006e0b4c1f4832b0e9a007403780531fe20ea41ab8d86801f01c4068800f004a0fa4195801d00da037c195802507d2003c03680510e9a0dd4063895f104a05e45f1882f293a4b5a036c06d003a0e6c51a859f01b9003e195806d07be0cac068802507d21d348278179241604aa005c32b00fa29fc038807d0016013c068400b804a003c1f487510016069471b862480fb0cac18d832b004a003c09a82cb0e9a01bc03e83ab069501f6012800f05961d4c3a8874700fa0fa43238689272d04d601283e906561d34036904f02f204ac90583de825700dc0368af320b22b92067c32b0505003e067800f018a00941f4832b01a2083404885cf00a2483206fd1410255033e00780cf004a0b7c1f4832b0e9a007403783ab053a0d2a067c00f004a01bc06580cf00a601c407481f0819f0cac066c06d007f037c1ef400f819e1d4401282e9026a00dc01283e9001e29f4195803700e201bc1d5874d00da0334124400f80e20094195806f0196037c00781f1007e012411690aa826b0cac10640cf819e0cac068820d0122165c38c8ad8825715f457240dd83aa1252063c32b00da031c4fb920b1469033e3a8802505d20fa419587530e9a00740368179019e013ca5284b701a2060406389f7144e28d496b81030ef2257a068c32b14fd013e01b832b0e8e1d4c3a680d1009e01bc19583ab006e1d3406640d186560372067c179038d014e195800e804b0cac1f087530e8e014c067802480a7014c19587510e8e1d4c3a6801d1b8635241b483651a26362c09588271de203441fd83e10ac23e22095c32b078e0f82068c06f04c23e2a029c75100a6365c13693fc80a701bc0b3832b0ea21d3400e806f0972034402982330bfa08c40049123055a1e6c22040df806e1602007c06d0ec21db43a6800b209e037c84b83e1001d037e03881b515b101c601b81dd1495003e0c781890b4a01bc06581a500e2003c1d481c10ca20ce40ac82df050903764f0806d03ba09244eb404f83ba03740278a7d03ba01bc03683e9019e508c3f78fff288e4bc406f85a320164a14581802e81bf11a454f812b03c6398a06ec06f00da15d452b83e9019e2c0c942858d2075033603783b302761d4c06690db02f20f84005806d07be0b9c027831f12e62a0452d80df0132168c19c816b03050336036856f0b46070c1ef40c793c2024451a405180a2076c1624051830e293a01ec18f0199009e17d82f505e238b2005c027007a07ec214806f00da1db4010800b07d2031c06e8051083a45c4595860726f6199a063c02703f601b43b6800b07d200f421486410cce01bc1d58ffd22e24dea005c1fb00da1db43a9806f090e009c01e800b08520f841e383c90786031c06591b30b7a1c44389936d085a0eb429040c7804e07ec1f083c900de01b4010876d0ea610a401e84870b8e0f1c21886411eca446413d827f0a0a13f40b0402783f601bc0368027090e1db40108753018e0f840678430818f07ec0e9831b085207ec036806f007a009c0108f9703a606f41d4826b04fe06943b683e90ea6121c09a800b0196007455b8ff1055607149d0818904c201f4a04848b0902123c01180c70ec204640538e7a83a707ec036876d07d207ec00e800b026a0e0a0dec1fb00de0eac01e4027807a07ec03783ab007a10a40e981c5037a502401e81fb00da1db40e9823904d609ec0de81c503821d4c0378135001600741278283031209848058027091e122c20383470ec20fa4593834885070c6c53f424f80da1db43a9806f019600dc0ee8a4b1fd64e840c48282847301bc1d441d383f601b43b681c7a09e04d60fd806d1f4500f601e81350dd2112209ac1fb00da1db401e806f026a071c6398ffd078e0fa4303816f0e8e1d4400584290cce168c11c842d1f12074a11cc06f0b463e1427b8269004d071e005834a826b00f4037800b026a3ff41a5413583f6002c3a8803d07d20f1c7a68c6c80fb3bc403e40df8b464a0a03ec3c505d100f601e874d0016037a01ec1fb015d00be1cd852f06f1009e91a845d0a8a032c01e819500fa008a005c02f004e08e40fd806f29ce002c7c2840106b900be11c82cb05a6098c13a802e81bb0d643b24027847201bc013804929ce098c214907d05a60b2c017cd711abe0bc46a8402783f601bc01382750751)) (q (ReplayFast.packedGroup 6 0x425c20683e302920fec0f1873111aa407c0b4903b24ca23d40f8925d29b203a40d581d31e4e526c06793d905da04cc1c2814b09720ebc095420d80da0832273c2af077218dc3554035a02600d2152c6bd0a3a0a9410388450b5a20649ac44d5864612e2264c69301a912fe8c5806d170d12f6036935c897301b452d8037162912a6966907902c5129e0d38852838f01b4a50852f0a6a071a00bc06d042e086c00b440f80da103a06ec0c5026502c6058803c8017002c06e446f801611ba03ec00b00f901be005806e80a3002c0284071801601c215ac00b0569125600592b48527002c149448780161752096c00b025911de005858288d3002c28644598016326a006c00b00191126005845887bb002c1ee444180164eaa21fc00b21fd073600581cc851f002c147419f8016067a21ac00b26fd00660058018832f002c0cb4169801605a2218c00b19c910b60058e4a8857002c83b442980162f1a20ec00b21ad1066005852487a3002c1e8441380161322110c00b04410abe00582ae8293002c0a4440780161f12200c00b29f90fee005930c87d3002c6fb42ef80160bba1f3c00b1e0d04ce005813287c7002c8f943e18016497a1dcc00b07710f6e005922087b3002c69940d78016035a1ebc00b18f50f4e0058caa879f002c6fa43cb801632c21e4c00b194d0f1e0058ca88787002c68043a980163b221cfc00b1cdd0e760058d9e872b002c768438d8016389a1c1c00b0ead0dd60058d0286d7002c769436780163b621b1c00b1ced0d760058c3486b7002c76e4359801632ba1abc00b1d510d4e0058da68417002c105434b801634fa10ec00b04390d260058c4c868f002c68843458016325a1a1c00b19790d060058d9c867f002c1ec433d80160f5a19bc00b1da90cc60058c328657002c739431f80163b7a18dc00b1d490c260058e78860f002c75542fb801636a217ac00b1bb90bc60058e7085d3002c71442e78016316a172c00b18610b7e0058ce085a7002c6a942cb8016386a162c00b18290af60058d728577002c64642b98016308215bc00b19e90ab60058d068557002c682429d8016310a14cc00b07b50a5600583d28507002c72742818016358212cc00b183508560058be883ff002c66441e5801639820e1c00b19dd029e15d80d4812b1a5406a401f80da005e04a87492016002c00b801f012a1a8c3a48745014e07943b381c309be07fc6d08215073e11dc1b541e583ca14a210ac439036a14d423441ff89be041c1b58307292907960b684190739070e00580171e9a3932083c00b1b4103be00583b909be087204ac00b20ba005a00fc769003e005c0058214803f029c005801f002e1e6c077809520ba007c0778725020e03ac07281c903fe05b426a41078016005c00f879b04f603bc04a87670e4a032c2f0877101ca03ac0aa84e5071a368424d836b08ee0d02077c00b21c5029e00b803f80161dc200fcf4d002f002c1ea820b007e03bc0f287670e4a0f740838707002e03b4140801f0386039c2f08259072a38cca58907f054603c43b28b27014e4faa140c017094e096600583730f8a08361988a7c8387002c92e84a706e61f142ba809114f9041e005872507ba1d9c0f280ef007e005c0e1925d020e08320e1c00b0e4a0f743b380ef007e0f5410580ed002e070c5b1899f0afe2dc47f78acc846742541d4422f8ce638320f2c3d503ca08b6392845483cb002c077803f07aa087410581e501da03143b3800b07fa0c5c00b87630e4a0f74378822d29ca497a116c59916c608bc5668b71068620f42cb894d0b9e2dac2c3887c83cb03bc01f81e4820f3d4408341e58016005c3b38725041a0f740e1d4e5020d03be0778709061103be005872b007e0f5410580ef0bc2032c116801303ca143483f817304663634005820b043a03b400b83a926f6474c2d481c28467002c395822d01960f5410580ef0026143418480171e8208c60058d8c845f16645b1899f159a2dbc25f81d729ed08b6184803f25c20c2400b810704b104860058ea2807f002c1ea80170242082c3b380ed007e005c07f4119823206fc9dc4121801608bc00583d5041608b411983bf002e03b43b380ef043a4c4c2b4834500161bfc2d2801701da039c1ea802527ca020c132827b27ae08c42ab846505224e04090876107a5098600583fd07a62c9a118c00b05d63514407823084b32d8c5a9424f9b32357c00583051aa504862f08743024108c67bc82308493002c1d48d8c8467002c1ea820b045a032c0c882328473002c1174233801603bc989822f8e4a0f72116c00b02da05bc7bc801307aa082c07380ed0e4a398c11692f7045d08c6593840f06d636aa117c017045e005c392840f106508be593840f1996358c1818d54845b004c14a420d8b322d8c0488b7083f7124c33641ed8c6e14c406841dd85ca3fc20edc2a701e2404201ac00b0c9a00d4812820a83ab02ec10183cf03dd074e08a9028838f00dc54f41818016054c973813281ab002c6d2404f801603540c0804f222a2e6a0c0c0d5298a1cc42738ef10301035606a800b038e3d3403741c78016071c6dd8f4d056d071e0058f4d00a1035639880d50a220606279804f9e9a013c0c040d5801600dc0e380d518b5071e2f0800b1e9a01bc2988050838b00dc4b941c38016155c0538da0837b01b43b641998016) (q (ReplayFast.packedGroup 6 0x4e20a3c5bf0b8a051c2df80b7243e0d4c06a81550d8e041a0a3c3530b7e171405b85bf028e07fa0b3c02d016e16fc06fc55b08dd02de05b80df005a059c23780f900a653c20b3c0b701be06e4211867f098e12843a782a9216103e633f84db01f102de17380b7080104e623d801f0ab1037e0b380b7849e00b42df80df078e146405b846f04e2114414f834908b22bec1b783cb084204e40de8345096e1cdc37140b78a2616fc18b821f049e1a3406f82c10faa211c05b83d7029e0a7418886dc81bf16fc0c380b7049e07b406f802d0b7e11bc1298519029e0b2a129c637097e17140a7854b05be4cdc23d8cc283db061c1278637016e00b409481c503da094c23782ab097e152c23d82d306220c0c14142ab805a0c6a129c24f01be16fa0f6c24f1b761d3c0f6424f830e02dc016803f0b7e0354237831b049e0e341ca85c5029e1b141e1830d06d61d8c1d4424f8b8a049c0a7824f0c421f943c3833d05560b7c1298f92867b18843f2878729be091c09e424f853a0f4c1eb86c5061a0d643b183c8827309c433685b50a9e169c7ca403f807e16fa05bc5bf04ba04f201fc271027900b628c85bf005a05547a385bf005a055401f80b71a6e0fa48628182816f06f42df802d02aa00fc392824f0e9602dc09c801f0812448c1f48605024502de0238ef101ed00b601f802d046a02da127c5df070508d62ef839c816f06f401f80d50d2a1a5c7c88412805b00fc0b3803f01aa1a5434b80b7082616fc22d83f304e20df40168235049e0fa211ac409017e105c11a824f8a9a06f211ace250ec60cf2016c3f30b7e09c401f802c816f02dc384845a816f059c01fc0b70bda00fc31a82350b7e11ec2f683f304ba09b412742358bde17b431a85bf0886113c00f823504e2175425f45efa9e214647c881bc8bdb18d4068c05301a117ae09e85be8a3317142df45158ece101205bc04709ca18d428b80f7016602dca788515031a4e5a24ec49d097d101620282010a3213f627e80371559167e0c6859e8b7f0c7415e459f8bc20e0a209c5bf0b3d084e2f0821307050e7639283828637061c0c7847107390c2e15c85eb065506ce1c481b2805b082c136802c81f303e420942cb855611c41e14281826618cc2de415982b223340e241ff83fe0c2c14042518636079412882ca8bd711c41cf45e78e8a3bc22f2c7490379126e178832b08da0e7a237c49b08de12fa1e0d2390781178e25f827d0bab196c0c745d38616311a2e4c36904560eaa2dec13327ba0ee22aed391097d1496153820a8a43414480a450d88ba12fa11dc23b097d07160e2852489f7169c25f44118822157429d8520835f143401b8a54820706bc08141dd93ca00dc27d406d80da0772119c06d0465013e036804e84c301b4130424980da0922017c06d005d037e03680de8b3301b42cc437980da0de21cdc06d073513be03684ee882301b4208440580da10122adc06d0ab50dfe036837e887301b421c420180da08021efc06d07bd040e03681028b6f01b434845a980da3fc22cfc06d11450dde03683768b1301b48cb458380da2c9a2c0c06d21ed15fe03690aa8afb01b44a0457780da234a1d5c06d075515d603689188ae701b45df457180da2db22b0c06d171115760368bc08a4b01b44d6452180da271228ec06d153114460368a328a1b01b4578450580da2e2a27ec06d178913ee0368a3089ef01b454d44f380da27821d8c06d0761106e0368ad8875f01b44fb436980da0eba1a5c815068f0a1425c42fb85f60d2c1b4834687e3025c25f43e38f7e12e21d0c49b097d0e1604d84be869b43d425f433b83ae173c2bb81f90af6161490285ec836b117478685a70ebe1d6c1db80b91c31033e87a80ce833b12ac097d1b1097d03fe03681b4819f01b404f812f14fd027e03680cf025e2e3c048c06d025e03fc06784bf0b42175c04881a52742027c4d6819d0e820b96036834c833b01b49fa8179033a2e2204fc06d0bae06949d092e527ea064420d837f01a9024603680ff025e027c0488b891e8e144c2eb85a1243212fa121c06d1435027e036809101fe04bc7c889ad0486534c40c84bf0a72027c9ed8b8a813f14fc04f82e4848701b409780ff1f2226b42d084bf00e6196c1f88741146504be01b80ff019e024425f8243067616a4097838525ca1d044b983f115090e1601b812f115e12fc54186930a56410406a83350836175c1d08972867700dc4ee8091048600dc07f84bf021225cc2d085d71f223d1c54185132431090e01b80cf151103fe036876d019f01b43b380ff00da1d9c1ef824307fa033c25f4243897e1c9429a865b206a2aec38788310eca212c35b941c819f0c9c9e44091819e1d9c048803704862a1a067c091006e033c5444243848614d425f42438486024425f92d91062212c1c286b706750e1620691b30e1e40d2121c24301210c9603680fe8123033c04882ed80da29fa048c06d012215c40b4c06d171d033e03680cf02d22dea0e9c06d16f505a612180cf819e12f40b4803712e6033c25e8169212e00dc20684bf03a646cc3878d5d13b9074e06784bd02d20c9425f8037212e1adc0e98e3d109e202461f89dc83a70c943d2884b1c7905a60369097143601b425f88e520221adc4d680730a72196c19486df109e21247db8809101a24842eb9176819f083439b81bd00da) (ReplayFast.packedGroup 6 0xcea037c03b031a01ba022c045008600ec2e4406f813a0e0a029c07d01a901163ce85a30c7a177c10b803b00a641e424080451eda1bfc384866304c6027404481a100de0b3405e859301ae085c3ce8053008a3db4131866300761bfc04e863d01121c240d0806f059a177c83c80bd0d0212c4075803b059a1d9c2028e1f1c820c0475640eb8f3a168c240913e81af170c3af868a817b18f40d082cd042e022405e84352216035c2e187630d1502f6778804d042e0e3c2c8879d0b4602f434084b101d604747a3802f1b2503ae20785831d6233dc1888e1c817b013410b838f02e207a2037c0450f3a014c7b6863d0cc61c242ef81a100de00343ce85a3095202f2022c0530c7a177c3ce8217007601147b38663031a0e0c1f780f10f3a177c02185a301e6123a022c04d0bbe5294029907900de1e742d1800d00761c941c182e101ca00ec11582172166017c022817681371b543638e6a80a7085c02685df0f3a168c037800d01363db43a4874301d63e3405780530b463bc4a8481931fba00ec080868103be4e7409284a480a7014c15740eb801a01bc04d8f6d0512085c02685df0f3a11fc07580f70e92193405786850d023e0415780b302e2019401140f78e9210ca075c7490ebe10ca05ec1c5273a02f204dc2170c7a177c037800d013603ac1c1818d0c9e0a241f140eb842e00ec1f780f0813700343ce85df008652941ce8745013600ec2d182171f1a04dc1bd928481cb04c4070c15d0389026e02685df294a085c3ce847f1f0205ac04d805f008a008a04dc03b05c201bc006815880df00ec16b85df00de00ec16b879d0c7a177c04d85690739026e01d833904e2097416182d7042e52943a1876705520b6c37f8135037e026c05740d99b2a365c3628d988137117c389865280870034026879d0bbe010c04d85a3212a0954a52821726e644140e581c904da03643a1813a81b30abc14b815881371d24a5240498e26164a022c2a10f25010e0c48569212a013431e85df04aa1e742d18217001a00ec021801101c2012412f826d043e54240ec804507060fbc9599450808b168c0709095043e1cac4fc8745055d010e10b803d0ad2177c006803b00861c941c182d702b202e43c94043842e4e1c01e400d801a010c3ce85df212a026c12a4043801a010402291210e9200ec02140878276068c1e6820a808b003484a804480a3176ca3e4045801a00ec065804507de0faca7f904f03760822021c097051e025c0214045801a010401d8045012e0142022c04100760114028c4530e4a0732022c03b00820a3c00680438136437a006c00d00864b34007c4b907624fea006c5df0086032c0068045259a010401d8051051e09e406c848d0922120c84c808701d61cac1f3823f273a15a437f85c7041603040bf802301ca03dc0b985931d763ae4324800e81ef07141a7859916c6433c2b840eb801a010402280510bbe036424680870922010c075820b273a4a643a1928281d7177c06580eb01ee008c0f781df0b06103c0728daa81ef177c3a183c481d7177c20e856f21de07ba06cc00d008a01042299121277a45942fe83e70a49014600692cd0076026419c81811e8e071c6dc4043845a0036022803b29fe177c0288f6f01b20dc4075800d06d2021c13c817700861c949c382b4801b00540068279220503ae04c836881b353fc028848d259a0362072c5f70551036638482e31ede036404c8081097205dc32e92350a2a3ae206cc1211e8e0aa2028d4ff0906177c3a4803b07d6168c1f780cb00a203c42c9405183d615ba022d2cd008200ec31e879d25ce177c02880e5008a036407540f383d65292075c1c500760b5c17080f301d63ae473287450e921b34a528ebd2992452a075c1c502ce1cbc1544045838a0b8416b804481cb00ec02882cf05c20b5c3ce80410bbe4b9c10b92cd013202047b68221294a05dc25c865d246a19bc2028db680a31e7431e8217008200ec072805101d60264040823722ea0e1a075c79d046a039402885a30bbe1d0c9ce40e58bbe09bc037cf6d073901463ce80410c7a177c97392cd00a2026411b81b31e450146020863d0bbe4b9c966805080a71a1408040518076014406c8f2280a30714022c1b304564f44079403b85560114028802d0076177c3928ef10a6d011602982ab00de487c01d80e5008a007a072d4c5007700ec0c1803b05820394155829e81cb00ec16082ab01ca03ac0b080f70426061e1c4823081ef00ec0c140eb85820aac075803b01ca061c07b8212830f0b0401d82ab0bbe08741f2845b07060bac0a9802c81ef10940b0403b858200ec07281b900760b0435180e5005a0b2c00f8cd3245a061c1cb8749073214a201dc2c1005a00ec07b85df0bcd0b2e00b851685830aac02882ab0bbe14c403742ab805a04f42e280990bc507f60fe857282cf149c2998167006e15ca053c32b014e0f4a154c1c5082214cc01b85b90401071e25f81c70a56080214fd2c902c105a6544803702d10a0e8cc94e884e7150c25f42538bd206f2127d0f50b4234c4a04420981e2082210fc46127020eaa0ffcc3b05f231a20f6c5ab097d061e1398cd282cf14cc2938aa6828f292c01b841a827300dc4eb402f81fe00ba06fc3bb037902de1ba836706220ba2016c02d0b7e02dc09c8d3701bd04e62df80b7028e43140b381830c56))))) (q (q (q (ReplayFast.packedGroup 6 0x15a432d81271c0e0abc407826d04e2047c67d8c2902523282093c089003e17343788019057a0afc19a84f28217007c0d1803b04de0abc07690db024d02260ba810b02e644b437f801f0c76178412e81a3067602240858173225a1d0c00f85e104ba4cd40d1803b01960e140c480ff015e035c256875f09e20a0c1df40ff81fe04e424e408981960654a64829502d607bc3b082a30111036600f81a3052a1d8c312826d01b105d61a4810b069217840d1817506ea05cc278437580fa1784266837482eb01f43a184cf02ea4e5a1a4c07d069205d60ba92e086931c941a484cd272d0d261a4807d0bc20dd6459856c869301f43b385130bc21d0c2d2834902ea171c73184a30de2196c2bc885710c220647ff835906d713f480a803686b3115c802434580321adc1a24349a5c201f21a2c6df10b613ba19ec3d9063d0cee94a926f04150ce604c82d2865717dc2dd81150a16163ca57432589720c8e0e282ca862716ec2e083828507069c1414311812206f2167c63701a20b3a187c4d721d10c0e19482bc86030bec0b783da85e702640b142e9803213da171cff3182206e410942e1842612e20c6c63503190b7e27182b303790b6e00c859885ab068c0de42d389720b2e15e824709a90b061688c56816b02d497c4295880e0a5410642b5831a00340c942b389f6013c2fb42ab89560952154c03b01da07aa152c0911e8d0a8e07f8592853f0104025916e851f14340ae850e851308d495741d3807603b40e942838206164a0e5c1ed046e072a131c4410681097608581730ad90956286850a824f049c37e40a1824e0282129c12721d908fe0938d348343049c0d0423b824e155208fc127023d08e60938f5a838b049c86f416382c607120adc15b0389057e0af81c482cf059c0e2415d82ba0712046c08d0389026604c81c4810302040e2423787e20712076c0ed038908d62a681c4844315040e2421f8a8e07120a7c14f038905560aa81c4829b05340e2415782ae07120a8c1510389054e0a981c48117022c0e242138672071203fc07f0389044e08981c4822b04540e2410d821a0712071c0e3038903a607481c4821f043c0e2414b82960712104c5d122f500be01782a883b7086c0ed41f986460a9208cc03b0379005600a811883e3068c2cf406d80da160a0f7c611054507ae01d852c83d300ec2b541d7807611220e9c1a311f9027601d809c839b00eca7841c780760f720ddc03b039906e601d8552836b00ec1f741a380760f52050c46b0141068623585568327127c25f418d892e12fa0c1c44b097d060629e84be82f7122c25f4177891a12fa0b9c443097d05c622384be82cf152c25f415d8a8a12fa046c08d097d050624184be827f11fc25f4099813212fa049c093097d04e633184be826f111425f4135892612fa098c489097d047624884be8103020425f410b8b4612fa081c461097d03fe22f84be81fb47bc2b040fba446090a07bc139075d00de288803713cd03ce159857481d70bcc2bb40dd8afa00dc45e40d78c1a0e9a069c291076102f601d83a2813f4e34a229126812f12fc33781c4812312fc2a781c4810b1d9c0b4407d807608e2021c2c705aa007a00cc0190ece021400c803707be0c942e7814700fa141422e80910ac2511c297882d10621ffc425851b038a040c2a282430b56025c85b84990caa10ec021809f01f63c2c8a486b709461b7c36c84c3062e1a3406e409f806e0c940a383df0122158428d81c50206090ca23882f101a14bc951857b0b0e02f2048c03707be0c940a3807d0a0a021400c803b09d63c3441e81c501f61adc29d80d6810b006401d8037097e027c0a381d70e4a02140e280fd065214e48a1824301220f7c2e7890d027e0c3c06b83810ac203141fe86b70282132c1ee858900d615a48d140918ece0062042c0190ece027c0a381d7097e006401d803707be01f42ca8abb02061414415882f1062090c2758f43101a212c2b080bd0b0e471c0fc82fd0626506200cc1690032024401b8019064a021446a850502d215d487a856102f6074c46a840d02920fec81d88f503e21bb42c782ff030a02349244085838a00dc04285610a660dfc4088168810b006401b80cf0649013e2a484be8033013c00c8147006e021412190b507be034c07f814681a7051c01b81c509a603da042c04f0032051c01b857504a60f7c0798377010a042c26985050ac2047441e80090369013e25f804f028e00dc075404f8032051c0eb8037038a03f419482530a72134c45287f307be15843dd80c5103a212c079911d0506141200cc14703ae00dc1fe85830e6206f40798135097e03fc0e2804f183e0ca429c80190a0a04dc2b0837f01a604c209bc1c50a720ca407e859b0bb214fc25594d10d6e38f4422884f1e8620243ca81f9249a161406291ed08e904d60de90f5006e051c09a85611e8a03fc0e24135837a00dc0a380f30b061cc41fe857504860ddc0428329009e00640858505023a15841bf80d30a6604c6428924c823b11742d38f0d107a1d7c9c983b682170ca435e8e9281e7051c01b865b097e03cc282837709f203de87a856081e7150c7a340eb824e0dda06bc0370b9e17c4418884b105e203495185870af63b3c121807d0a0a02f40e28329121a38f411d8560817b00dc03e85050e36195432d90b7097d01f629186bd0216) (ReplayFast.packedGroup 6 0x1ae19a843704da0fda01ecf4700e9002e035800b0dae1b3c1ad402180ea028402d8045009a3d9c051865b255e135c26c84cd014a418c0b482db0df20a242ec80210b8e00f40d3824f1b7d00f610b803d05420f14215826f055d029632d863d008a1f8c608818e81470d34050c05b1ece013431e90e900ea028413683030549028602d8f670c7a0134022816921d202842b482db0df20c1a050c385039101d602d81bd008b005402240698292083202dc22b009201140de84b90bae3d1c0d9907927f5015e15281bc809308ac026863d009216840348049069a08ac7f980a1045612e432f80570472016603a833080af015c024822b009a12e432f85a10bb20284076823500b20b5ca748eb90f4e147c01b4059846a12e407280a300b6094202bc0490456013425c80a100ae016432f8333038a308a02cc2351e8d012602480a50586016420780cc80b30294161805901da013410b810b071e078408680c28217016405280ed05ae06f40c3841d038e08140a78e2480b3016418140cd852a0dbc11840a1a12a06f4085863d009a16941158289069a0334050410b8456042c25c82890c7a01342d2834d00ea01a45fb410b845603fc1c49335039103fe03e81bc819b069c0348fac80930124052c22b05a50126024805984560712024c0590091015e02b80a280931cc402484d7046a11540de4069a99e5004806404981da01240ad405d83a606f202cc22b097201640a782ca80b3012407680591bd60b5c0b14059809203b4398805909c20cfc14c836f1b2e041c363844080b30b0c0b14049845612e4024814b05950126398822b01da03fc08584e103f6013431e82170092016481b829b0202008c3b1835480b311a406180cc8093138431e821700b201742ee80a508aa0eb40348048821703b46f582d702bd03fe0ab82d281b714ec29384fc81b308d40de401980324c6206bc019261d00c600c803081a70064277401b8032006a065c019218502c600c80da815f0064569409b80323e0a000c0190001024e00c89e881070064176406b80160cdc366836680d316840de4063812a05a200ac1a3002a018c0298015008607ac031801d02e6196c29c833680c7007400a806300d2010c13d81eb02e614e4090406980c601a413a93c5003901a60d1801d0652005409980690a720bc2034c03b01ce17840d182ef00c6005406581390bc2068c057812322b1018e00e80150bc2068c01d81c51fe6106403180e712ca0bbc7d8936904ba191432180d30049018e00a81a303d63d9c09940438076010a012cec501364fc4732401d802a0aa40d181d306261bc421d85e1007603b487e8767003a01ac012821309721974a24885f1e6205cc23c859b08ae11f429a84fc804b04cc6a682771e45007600a803b01da058c00a82a90346074c189803b042612e47b381730abe3fcc9fb812b04660ec200ac249003a01f43788063051a144c2f081a300761d0c00a82c7042600943b38069030202c406a80d701b21adc04983fd0af2215c3eb80830cb20c5427e40938302018c2f087650b1616441e2809303a2436c08f817c8127018c2f081a302ee024c1c284f108521a2206cc3172135035e32a86c506ae441c3428763050e0f14049838508520a9a058c07d004a00ec0318015058e084c378801d062e1d9c0348181048e144c0d184b704f609e405880d71e4e05cc2b180fe81af03543628352816315e442f884b0dc21b7c3398d4700761cdc31183310d3620fc3254015802a009600c801d0b3205d41f040158bc205d403e801d034604cc01d812d01da039c2678025033e1d0c03180cb0b8e532437f87050ac600f409d81c10de20a3401d8767002a05fc2338048802b006432385a9002a0684081849d0caa02262bc88570fae020c19a8b608107006418a851c804b00643a1859901960d3c2e38025299101a62f081a3034215a48f3401d80c601a401d82cd0bc201f43a183c5046a144c37882c302ce088404180890c7605d406581590162035c0a4868903aa007206bc0cb00fa018c01d82cd0c7601a40b380830a261bc416182350442022405881590bc21d0c1e281250b4a3e7a058c5e10346468c078856916e5022632d859b0bc2068c2bc885710be218440c8f311ffe0dac22b8475087613c42518358810701a40b3807d04ee3534826406980c600ec161830280c7007c031858b0b1a01a42428275046101a603e8089003e05d406c8507282612e2031c07d0346178419d8089003e05d401d80cb2776042c09480e709b215b40318743019600f40d185e10676007c9dd823d015e062425340638032018c00f810b0076032c0ba80890346178419d93bb0252039c26c856d007a020c3a181a7024e1bc428980690162119405780d70d6e196ca3185791036212442f8e3d1e620cd47e2851c80c7007c085803b019605d404481a30bc20cec9dd812901ce13642b6803d034e049c031816b076a140497d416b8bc2007c08580cb02ea02240d1833b277604a42e6803b01ce13642b6803d00c21d0c0b580af03131d7c06b416b8c9208a2094c01f03460abc136826f04e2196c0d185e106761d0c0e881a7034a11a4130840f1d5d042e00f81a30bc20cec9dd81270112042c2b684d9055e09b4138904c824f068c01d80ed04260aba085c1a30bc20ceca6490ef21b6022400f93bb0216)) (q (ReplayFast.packedGroup 6 0x12b4078839327ee194a039c06b00e501961a6800900ca01ac039813705aa06f4109808300d6008410584b9062e074c18984af095a1bc40ed800f291501ce0f581bc80cb0d34032406f8c8239d2032c009042612e4035803f00ba0e84010815b25de125202ec2ff293619040c28e7500ca13b201fc4ab00b90026004813d013200b2004c06b007e002c035803f001206e473a81e90cf20aac1dc810f2245002603584ed02660abc08083f30816002201fc03b02d21a5406a862b01a200fc1dc406b81da01bc0358339005901ae076803b02d21a5403580d50c5606e4608406f80de03b2035c0ed00d601be0a8802c80d703b418e803b02d21a54035806f09ca196c743406f81da0c7424d806b81da01ac04c803b05be0e82035c5eb01d9004e00984ec80cb0084105405985360832025c4650226142a009c0210265002604c80e0800f001c004804f00261d9c0b480d50d2603f2009c0090ece18d40038009009e1344355867b002617d42e3404191ea0832009c0070012013c9e3804105920b74048827302ee10ac97d80130406078c1af8294808f1af42824041800e0024048804f0262008402c80410c6a16f402392f90166175c7b040418ece002201ec029028d00461fe806d1f86003e20181468013020c008834108060ffc1068147001e002402c80071df649740d592650b2240443ad8b8102e2065a008c00f000e05ec1fe818f01aa1b14131400f800e04c4004804b030603cc008800f027e16bc18182c91e361d841da400f800e0104004802109720c0c164817b027e05dc098800f0bca00f2007c1bd0ad2159c0078191031618d40da806b103e0a1c078859300ca06b2035c1b50ad218d413280f306e20a547f280f10ec6194c04e400f85b60c041ed8231001e4a0a008c04b09ae0024003817b02ee008402382dd0021004e05c801303be046a008c34b03b24be400884b308c5012e26b823b00110106004800702f605dc01082470082012a02dc079180208446ea4041800e091c020404b838a2052004c04b000e05dc0bd80210012125425c404b800e0024020c13127ed0026003817b02ee04c4010821312020a2c00485690082159402581bd0e121d0c1d581cb235a021a025c5e50011010602385e5026500260048007026200f62b785df03790026004800702ee05ec0108213050a012c01e81d900c20ee40c58296807b001c0bb802102f6084c145800906e20a14480815d02ce05640718477009606f47f28725272e05b4011823d017900260038177004205ec109828b050a05740b3813f05b6002417d82db07b63e2c007c0f5052100261dc813302b212d431a8f3925da16f439581e3272d001e0358009000e003c01e90e90bfa0a9c0de872b037500f6007800700b5003e32d80070a26008421d800f033e03fc37891a7105e06f400a92d9007a12e4109808f057e024a01ec65b0b36144ca24885f1e6207cc23a822108ae13f2007c0470cb601bc0038513004208fc039813304263fcc007833d037a08b416d400f9fe6011c09983170cb6166c21d86f1007a469c417800f02d24a441b6400f80821c242bf800e80e7001c2a88041008e01ac03780210c6a0b2433f804502b2177c28184ff0e92177c2b7858b0b1101ae2cd80090a26008421d806b008e082c1dc868d062e196c370884f1092202440690ca80d701ac10e820b02aa136497c4009800e0084004806b00e6038c10580c1017e06f4392939680e70024003823f00b706f402d807c80df01bc003856901fd01be2b3806f009601ac0038021047e038c10583c50e4a06f2037c569009601ac03783e7000e06f2037c021009601ac003806f047e1364105821b054e3c1434381a120fe05b43238023077a4ee202cc021033e0162037c04b00d6008403784d902aa43a4981821c80df012c0358569000e0084105821b054e17f4302860d00de06f2035c635061d016e31c90e90e120052003c767000d0166099821d008e02d2026d3db0a0900f632d92d3233d001e0b48021007a001c0cf85610d26035431a8045a1d2011c2de4007808a00f40b4804d0a7e158434980d50c6a1aac96f93d9059243a402080590cb6012c0208009000e016c0398243053e046c455842d04f6073a02dc25906ba0cc418282690589016625c866b0cbe0162026c045007a0b92022c03d02d210ec11a821f0ac2141422b86bd10b900f60b48513004210ec01e8235043e011487480470082012c2eb85a107a20c5c10984b90cbe013434991df2885013632f81fd1d961af41bc82d922de0772022c0210c6a18bc06a869303fa011410984b905fe197c9504045826608743128153220e0d2a01ec51302d2011421d804d008243a42eb85a10c6a18e406a856f0d26016c01e81dc80b70704118404d82d201141298335087e013406a86930b6e07748f581a5053e472c97c9105077a10aa026c43f02d218d426886ab21d219ec0038009008e012c2eb85c7085650f492086f122de078c0ee820d0ba22692022c021033e0714010819f086e09ec2ea403d80e60512010c43b0c7a013402d8f67004201d401e8513008a43a411a853f00d60cd41fb826f04da2fdc0398c1f006d01ae12185050b3a01cc22b8142808b00f4289807500b601140b482db1ece10ec027827300d60242050c56111121412035c06b0ac214149c686930361) (ReplayFast.packedGroup 6 0xcc12d8e312862026a01ac075059e0b241a580351a9500e603a82c900720b3c69d403980ea0b2416080750592000417880390c3a0b3c03a82c90caa001c06482b906160e7c15880308073187403a82c9007202ac06b803106c2091c33082370762079201cc075059200040e1814d05e100363a4808880031b5c000803900ea0b2433f805d001a35da02ec03900ea0b4416782c90dae1b2c2898655003603840268c931bca3094065800308e501361678075059207d41a540398da20352000c6d70da2144c0268001007204442058cf301620fe464840398036195421d851308da0e8400080990279000602686550876144c23683a10c361b2c368800100ba0b1c1618cb918ea4c0463f824d007214cc170405d8036013436886d70c3611b40008c91059a378c28981110caa10ec1d08081013212e497f80c6809b01d416886d70592186c23682bb0003006c25d8033087a3d4c000400d801a18d40124037a0e600c2007c00f010a023c3498737064a0cd406a803705b6012404f86f906120c1c0268265052500de1928037074a01c4007403d8c6a1344014812e806f488c02f805d0cba12e400d800f003a0cd40b4803705b60fdc21b904504da1fac1078179287a0eec1f680070dd2066201bc169006e1a4c047403782d200dc82287e91fb6491c047403782d200f402e800f0cb613ec00d801d0126175c01b806f1b2e0dcc0344093a69e001c083405f8ece003a02ec00f066a017425c83f7086e09ec0c7405d848e0c9201dc3fd25e220c4425882f101a165c36f871b0d6e1c3c2c4400f80760f7c007865880770f7c29d805f00ba196200ec03b003a05a202fc1070126017c28180408013002405040458012011204ac00921d1024e004823a8123002415a400d80120032047c00901f902260048280810f00242de407d8012139a017c009005d01e6004840480eb00240e6407380120802038c009089901be0048f6080d70024956404f80120862026c0092809012e00493d8809300249e9404380124f3a016c009279500a600492de804b0024355401f8036041a00ec009039a025200dc0090a6603f200ac1a9002a081400bc5c3009500560d483c080273724004c009002614e400a401380260d340de40158036041a009c1a300361784009804321fa00243b3801c8027004c00a801b0076068c08b8029002e190c32080250e86007c14686f10012191488f8655214e0222012c22b299e0092009c03b0036068c00980e70bc20054177838300920baa00bc0290076006c0d1801301ce178400b802d05de18c40f8402d803600240268029005a30440ce801d0bc20aca026c029002e005401d807d1f620e4c11584868053068c2f08017002a00ec00d8101005201f41c984ad090e012427440298ece068c00d81010d82006c004801d81b6041a00dc01b09720c8c004401b801201bc29f804f00360ca400e8e3d0052211200ec047021202ba00dc01b05b601bc027801d02d2196c37c857900de0024027853f10ae00a640c80290099006e00d84dd00d616ca037c01d037901b6081849c803b00741948008803b1d9c00d801d002a137c073822b09ba010c177802d0e020d8400b8737048e01ac00484b700da06840df806f05ea18a411287c90efa035434d867306c501be73e8ddf1cfe3f24311822e80db005400e822b0036010c1b0801b09be007403584b71a7635f46bb8623209101ae00e800680bf3154106405d876601b201fc3b31e0900de0f1820c805b1c1c00a401b805a06f40048325003a001c0d18e070722398c01680090342178427891bd002a091c115820b0d12006c81d8c5500be047a00dc01d000e002425b92fb003632fc01c8ccc805b013c004853f05ca00a6004876702d200a460f80cf035d0076004842f005a00dc20f801d023100de07784c101f204ca00ec03b02d20024027832f0d2a196c01f84df1d0d002601b8009046a08840b3851300ba00ec00e801703461784076800709e2075c25686f107261c4c32d806f062e084c25c806b2892215c42f88631032212c3f8834528aa1622037c13304560e2486684b880d714140fc82e880bb0364004403f80e20b3c05340378012088401b868d0caa08d42898167034605a4037803f00ba01ac96d883110961b6435e80d280d70c9c174405d82d21b844278fff25b613f435e8362806f00dc02e821300123fcc0b3405d801200dc0768167026601740048235003a06f202ec22b1fe500de32a80090442059c11a8513007605a418e86950dc2211442788191ffe4b6c27e84570d7a13d42d690168013002402e806b006e00fe31582e2806f020c03581a302d200fc02e8317001201cc29a851f09fa0a240678037035e1674201819b065a084c25c80771add01ce035803f00ba00240398213037200b473a814b04ce02da039c4b90cbe0cda035c00900ba00fc0358073010612e432f8317066e14d428f84fd0512033c01b81af0b3a01dc0db4073842600ec031406b80ba01ac109827d005901ae7f98008807f00fc2ec86b480bb01ac02e80659e8e06f202ec03b0346004a004c06b00120b2c17984b880130024035806502960aac039805d010650fc980808d0296084c25c876303ce01d40078d5480eb1974668830d1b5901ce032834d0012084c0398135026e050408e81bd03a6007400b81a30626))) (q (q (ReplayFast.packedGroup 5 0x91c13f826b001a1bcc338803f00820c9c61280391c2901061938de4807f3ca401f8223064e371a01fc7c10d7a1aec06e85f88073015411340378006031432a868d02d20014047800f0a660ca42e886e1108e213c3ff8fff098a10ec013c5f1269e0ba2001c06b0cfe000c027400d82ba04ba001c27504f60ee2000c003001a12e4000862b04ea09ec0434001800a36fc000800f001a12e40b4802704f2002432d855d0379009e00080051b01000600684b9000601d40028213006e000403e83b90cf2097c0134037800a0c7a006c247009e00142134003837a023c0258005000614ac01c800d006d00e603a8007269d00de002865b1dd1000e01b84fb00ea0b44016804b000a000c73a80290a1a09cc0c64003804e4ea41228067000601b201bc03710b23ed201bcfdb0d1a1cec0b4400d8c563042002c6f1001a19540b4857910b23f6c01b800504ea0224062803f00721a3439d403f811e14cc3498208807300dc006800504ea0584044862d01d2015c60880950fc60e2c0de4005801a1bc400240378de2003413d8005800a3fcc02b400d8056003401b801d006a06f201bc0490fc64f54031821300a606f4312821f0d8500ce0b484c9011d00ae0078082801b00ac25c800d0066125201ac38b000e3d1a019c389266a3d9c06f402b86d216049fb400d8de212e4006800589720c84002400d9a9a0034044815700c900360a882ca800b05a425c808f0cba15e434985332179000e0038192800301d4000861d0072095c001800505a20b9a002c0ab0061000e01c86cd006600ac0a68cd5005601d416480330072000412b84b9011601fc0a680070c3a0b44167821b006a01640118165053a0f0c5688031001a1f0400182ad0fb200141a1816f00ba0ada01ac02b006600e400082570c3a053403a82d1187200c4054803e8057196c03a82d100721b3400082570066001c01a804102ba441c10a861d11be00ac3e38785006e01ec02a8c3c808319545f58d091a16312415880ca806b01d401c800104ae0b3c1648655017600d425c8285207e196c030815d00820492019c03300ea0b4416480e10caa0134005405d86ca0d42000c0010067196c04c84d50071000601c86cd00ea0b3c164865500661984000800707ea00d402e847119ba1d8c17e8dfa80bb2f943b182fd180d00d68098346800300e4366807505a20b3c16480010caa00d2019c0390d9a01d416882cf0592000432a8033006b03840268e00806700e4366807505a20b3c1648655000e057401a8033220e300c02e8be505f22ffa02ecbdf00ba336417b876319b5017671887830f12026c0ff40338d9a37fc6068cdf18ee) (ReplayFast.packedGroup 4 0x214000c737046200cc000807500420012000c0030002012c03a816900121adc0098005000e18d4012867f001a0f3c005802d0df2071425c86b70c4e006464385d3029621045f0824b18f9006606b8019015a16c40a5884100b50036002863500ea001c0048003001a011400f8212800b06f4002934e80270024001865d0cb612e4006802b0972026418883a0801b1adc03a8007007a011c00782130015002600081690df2009c31a8029001a00b403a82c9000600040b486f70012006c10984b90cba39547018013196d002603a86350052001c0b48ee71c02394c65a865d0cb602b401e8031001e0022013c00d062e05a40028035011e003c29991270ba2009a01ac00d000600d403a82130592012c237814b260e10c43b18d58806b003403a82130972000c025815704821252009c0ad00310036002801300ea0b4404386350019009e4278fff004d004e00981690df20002009c3b90106004c01a8037020e003c0a98003063500de01a8083001e000c1888036806b004c03a8083000e18d401483271d09004e1dc807505b6020c00780e9000600142898039002600f401a80788073144c01b852b0a6a4d3c0394037801e0ce41d0400da69e06f2001c08300d619e40018043005a01d401b8169009618ac33f867d1822000437c86f7009e)) (q (ReplayFast.packedGroup 3 0x23c000815b00320e6c21c8015000e0232000c001011e007410984b9062e05a40a880e9002e014400285cb0012081c00f86b706324722004c3170a1a0a3c0f686b70011007e047801901d6172c10386b7220a1422002c019000a0e6a00bc001097205a400c800d000a0e6c07b85db012e3fcc00f4005803a03a40718005247210e401180170209007e047852b0cc201dc61b4019811e001c000801909f652140b4401b805e041a00cc10703ee00ba009c32701050036047800b8a5e041a004c08f0a5e172c25e85f102d220c4048884b23d1001e2958106800b045400285c3043e46dc1954005843e0454a7c832a8007) (q (ReplayFast.packedGroup 2 0x4c15e4001803a084c25c8317000a197400083df0076002a000c513000201e2002c0fb00060f7c00380090be220dc3f880050022020a005c521010500262e5808e800f14bc0474005882a020a000c083001e023c0038009000209542dd809702be003400240018002002608a80030035000604780030016) (ReplayFast.packedGroup 0 0x1802b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28916 : (runProg 6 (evenMask 217) (s28916,get4 s28916 0) p28916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h106 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s28916 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z750,Z4942,Z750,Z750⟩,⟨Z1575,Z6780,Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z7476,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z174,(R (R Z4004 u27 27) u91 91),Z174,Z174⟩,⟨Z1036,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1036,Z1036⟩,⟨Z1866,Z6959,Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z7673,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4424 u27 27) u91 91),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1159 23),Z5293,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2029,(R Z7138 u30 30),Z2029,Z2029⟩,Z2979⟩,⟨⟨Z471,(R Z4766 u78 78),Z471,Z471⟩,⟨Z1344,(R (R Z5656 u27 27) u91 91),Z1344,Z1344⟩,⟨(R u43 Z2218 43),(R (R Z7341 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,(R (R Z4995 u27 27) u91 91),Z894,Z894⟩,⟨(R u128 Z1655 128),(R Z6820 u30 30),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2528 49),(R Z7526 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z4088,Z190,Z190⟩,⟨(R Z1090 u87 87),(R Z5158 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1889,(R Z6996 u28 28),Z1889,Z1889⟩,⟨Z2770,(R (R Z7733 u28 28) u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4484 u27 27) u91 91),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),Z5371,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2056,(R Z7228 u28 28),Z2056,Z2056⟩,(R u45 Z3113 45)⟩,⟨⟨(R u43 Z530 43),Z4829,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1450,Z5708,Z1450,Z1450⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z5031,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z1756 u42 42),(R Z6891 u28 28),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2602 113),(R Z7591 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4170 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1121 u30 30),Z5211,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1964,(R (R Z7054 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u127 Z2830 127),(R Z7759 u28 28),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z378 u16 16),Z4563,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5452 u27 27) u91 91),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2079,(R (R Z7299 u16 16) u80 80),Z2079,Z2079⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z605,Z4857,Z605,Z605⟩,⟨(R Z1491 u30 30),Z5763,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2325 109),(R (R Z7392 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R Z5079 u78 78),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R (R Z6926 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u60 Z2648 60),(R (R Z7643 u28 28) u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z273,Z4284,Z273,Z273⟩,⟨Z1140,(R (R Z5253 u27 27) u91 91),Z1140,Z1140⟩,⟨Z1986,(R Z7086 u30 30),Z1986,Z1986⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7791 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4740,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,Z5599,Z1307,Z1307⟩,⟨(R u106 Z2196 106),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u106 Z2196 106),(R u106 Z2196 106)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u109 Z659 109),(R Z4911 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1547,Z6726,Z1547,Z1547⟩,⟨(R u109 Z2363 109),Z7429,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4958,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u127 Z1602 127),Z6786,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2513 113),Z7496,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z4032,Z178,Z178⟩,⟨Z1040,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1040,Z1040⟩,⟨Z1874,Z6967,Z1874,Z1874⟩,⟨(R u113 Z2726 113),Z7679,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z4438,Z318,Z318⟩,⟨(R u23 Z1163 23),(R (R Z5340 u27 27) u91 91),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2043 u111 111),Z7155,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u106 Z489 106),Z4775,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1348,(R (R Z5664 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u107 Z2228 107),(R (R Z7348 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5004,Z908,Z908⟩,⟨(R u128 Z1664 128),(R Z6843 u28 28),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2532 49),(R Z7533 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,(R Z4124 u78 78),Z194,Z194⟩,⟨Z1095,(R Z5167 u78 78),Z1095,Z1095⟩,⟨Z1913,(R Z7002 u30 30),Z1913,Z1913⟩,⟨Z2780,(R (R Z7738 u28 28) u30 30),Z2780,Z2780⟩⟩,⟨⟨Z354,(R (R Z4494 u27 27) u91 91),Z354,Z354⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5385,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2060,(R Z7250 u28 28),Z2060,Z2060⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z551 107),Z4836,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5715,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2275 107),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R Z5060 u78 78),Z990,Z990⟩,⟨(R u106 Z1771 106),Z6898,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2612 113),(R Z7597 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,(R (R Z4205 u27 27) u91 91),Z255,Z255⟩,⟨Z1125,(R (R Z5235 u27 27) u91 91),Z1125,Z1125⟩,⟨Z1968,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1968,Z1968⟩,⟨(R u56 Z2844 56),(R Z7769 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z383,Z4592,Z383,Z383⟩,⟨Z1254,Z5459,Z1254,Z1254⟩,⟨Z2086,(R (R Z7303 u16 16) u80 80),Z2086,Z2086⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z612 u80 80),Z4863,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1498,Z5781,Z1498,Z1498⟩,⟨Z2329,(R Z7401 u28 28),Z2329,Z2329⟩,Z3496⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1022,(R Z5091 u78 78),Z1022,Z1022⟩,⟨Z1833,Z6932,Z1833,Z1833⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7648 u28 28),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z285,(R (R Z4322 u27 27) u91 91),Z285,Z285⟩,⟨Z1144,Z5263,Z1144,Z1144⟩,⟨Z1990,Z7102,Z1990,Z1990⟩,⟨(R u113 Z2928 113),Z7835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z429,Z4746,Z429,Z429⟩,⟨Z1327,Z5606,Z1327,Z1327⟩,⟨(R u106 Z2201 106),(R (R Z7327 u16 16) u80 80),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R Z665 u78 78),(R Z4916 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1554,(R Z6739 u30 30),Z1554,Z1554⟩,⟨Z2435,(R Z7435 u30 30),Z2435,Z2435⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z6794,Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z7507,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z4062,Z182,Z182⟩,⟨(R u23 Z1045 23),(R Z5143 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1878,Z6978,Z1878,Z1878⟩,⟨(R u56 Z2745 56),(R (R Z7688 u28 28) u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z331,Z4462,Z331,Z331⟩,⟨(R u23 Z1167 23),Z5347,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2048 u111 111),(R (R (R Z7179 u16 16) u30 30) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u106 Z501 106),(R (R Z4801 u27 27) u91 91),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1352,(R (R Z5673 u27 27) u91 91),Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z5013,Z930,Z930⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6850 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7569 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R Z5185 u78 78),Z1101,Z1101⟩,⟨(R u109 Z1930 109),(R Z7007 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2784 u120 120),(R Z7745 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z360,(R (R Z4508 u27 27) u91 91),Z360,Z360⟩,⟨(R u56 Z1219 56),Z5432,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2064,(R Z7259 u30 30),Z2064,Z2064⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4841 u27 27) u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1465 u124 124),Z5730,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z7374 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨Z996,(R Z5064 u78 78),Z996,Z996⟩,⟨(R u106 Z1777 106),(R (R Z6917 u16 16) u80 80),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u113 Z2617 113),(R Z7603 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z4210,Z261,Z261⟩,⟨Z1131,Z5239,Z1131,Z1131⟩,⟨Z1975,(R (R Z7063 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u56 Z2852 56),(R Z7777 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z391,Z4644,Z391,Z391⟩,⟨Z1279,(R (R Z5587 u27 27) u91 91),Z1279,Z1279⟩,⟨(R Z2096 u120 120),(R (R (R Z7310 u16 16) u28 28) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z616 u80 80),Z4878,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1510,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1510,Z1510⟩,⟨(R u45 Z2337 45),(R Z7413 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3521⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,⟨Z1028,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1028,Z1028⟩,⟨Z1853,(R Z6937 u30 30),Z1853,Z1853⟩,⟨Z2681,(R Z7654 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),Z4327,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1149 23),Z5270,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1994,Z7112,Z1994,Z1994⟩,Z2946⟩,⟨⟨(R u65 Z443 65),(R Z4755 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1336,Z5612,Z1336,Z1336⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,Z3321⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4924,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1563,(R (R Z6765 u16 16) u80 80),Z1563,Z1563⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7449 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4991 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6808 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7512 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z4081,Z186,Z186⟩,⟨Z1067,(R Z5150 u78 78),Z1067,Z1067⟩,⟨Z1885,Z6988,Z1885,Z1885⟩,⟨Z2754,(R Z7699 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z344,(R (R Z4474 u27 27) u91 91),Z344,Z344⟩,⟨(R u23 Z1202 23),(R (R Z5355 u27 27) u91 91),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u56 Z2052 56),(R Z7205 u28 28),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4808,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1356,(R (R Z5685 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u43 Z2249 43),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5021,Z934,Z934⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6885 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z7584,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4158 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1108,Z5200,Z1108,Z1108⟩,⟨Z1955,Z7031,Z1955,Z1955⟩,⟨(R u56 Z2793 56),(R Z7754 u28 28),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z369,Z4556,Z369,Z369⟩,⟨Z1239,(R (R Z5444 u27 27) u91 91),Z1239,Z1239⟩,⟨(R u56 Z2068 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4849,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1487 u30 30),Z5754,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2312 45),(R (R Z7384 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5071 u78 78),Z1005,Z1005⟩,⟨(R u43 Z1792 43),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2640 56),Z7630,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨Z1135,(R (R Z5248 u27 27) u91 91),Z1135,Z1135⟩,⟨Z1982,Z7068,Z1982,Z1982⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7784 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4734,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1302 u91 91),(R (R Z5591 u27 27) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R Z2101 u120 120),(R (R Z7317 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u45 Z627 45),(R Z4905 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1516,(R (R Z6715 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u109 Z2357 109),Z7423,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3553⟩⟩,⟨⟨⟨Z163,Z3976,Z163,Z163⟩,⟨Z1032,(R Z5120 u78 78),Z1032,Z1032⟩,⟨Z1861,(R Z6949 u28 28),Z1861,Z1861⟩,⟨(R u113 Z2708 113),(R Z7658 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4352,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1154 23),Z5283,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2020,(R Z7131 u28 28),Z2020,Z2020⟩,(R u60 Z2959 60)⟩,⟨⟨Z459,(R Z4759 u78 78),Z459,Z459⟩,⟨Z1340,Z5636,Z1340,Z1340⟩,⟨(R u43 Z2213 43),(R (R Z7337 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3326⟩,⟨⟨(R Z746 u16 16),Z4928,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1570 u78 78),(R (R (R Z6770 u16 16) u30 30) u80 80),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2505 49),(R Z7459 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z764,(R (R Z4954 u27 27) u91 91),Z764,Z764⟩,⟨(R u23 Z1580 23),Z6781,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2510 113),Z7480,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z175,Z4010,Z175,Z175⟩,⟨Z1037,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1037,Z1037⟩,⟨Z1867,(R Z6961 u28 28),Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z7674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u23 Z314 23),Z4426,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1160 23),Z5296,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2032,(R Z7139 u30 30),Z2032,Z2032⟩,(R u106 Z2982 106)⟩,⟨⟨Z476,(R (R Z4772 u27 27) u91 91),Z476,Z476⟩,⟨Z1345,(R (R Z5658 u27 27) u91 91),Z1345,Z1345⟩,⟨(R u43 Z2222 43),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R (R Z4997 u27 27) u91 91),Z905,Z905⟩,⟨(R u128 Z1658 128),Z6824,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2529 49),(R Z7527 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z4092,Z191,Z191⟩,⟨(R Z1091 u87 87),(R Z5160 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R Z6997 u28 28),Z1890,Z1890⟩,⟨Z2777,(R (R Z7735 u28 28) u30 30),Z2777,Z2777⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4486 u27 27) u91 91),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5373,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2057 56),Z7234,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z542 107),Z4830,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1451,Z5709,Z1451,Z1451⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z985 u87 87),Z5034,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u106 Z1768 106),(R Z6892 u30 30),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2603 113),(R Z7592 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,(R Z4172 u78 78),Z244,Z244⟩,⟨Z1122,Z5213,Z1122,Z1122⟩,⟨Z1965,(R (R Z7055 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7760 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4570,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5455,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2080,(R (R Z7300 u16 16) u80 80),Z2080,Z2080⟩,(R u128 Z3185 128)⟩,⟨⟨Z606,Z4859,Z606,Z606⟩,⟨Z1493,Z5766,Z1493,Z1493⟩,⟨(R u109 Z2326 109),(R (R Z7393 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,(R Z5083 u78 78),Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R (R Z6927 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,(R Z7644 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z276,Z4294,Z276,Z276⟩,⟨Z1141,(R (R Z5256 u27 27) u91 91),Z1141,Z1141⟩,⟨Z1987,(R Z7097 u28 28),Z1987,Z1987⟩,⟨(R u49 Z2902 49),Z7806,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4741,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1315,Z5600,Z1315,Z1315⟩,⟨(R u106 Z2197 106),(R (R Z7324 u16 16) u80 80),(R u106 Z2197 106),(R u106 Z2197 106)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u109 Z660 109),(R Z4912 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1549,(R (R Z6732 u16 16) u80 80),Z1549,Z1549⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7430,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z4961,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u127 Z1608 127),Z6788,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2514 113),Z7499,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z4044,Z179,Z179⟩,⟨Z1041,(R Z5138 u78 78),Z1041,Z1041⟩,⟨Z1875,(R Z6972 u28 28),Z1875,Z1875⟩,⟨Z2731,Z7682,Z2731,Z2731⟩⟩,⟨⟨(R u23 Z320 23),Z4440,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1164 23),Z5342,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2044 u111 111),Z7164,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u106 Z495 106),Z4782,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1349,(R (R Z5665 u27 27) u91 91),Z1349,Z1349⟩,⟨(R u107 Z2229 107),(R (R Z7349 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,Z5007,Z920,Z920⟩,⟨(R u128 Z1666 128),(R Z6844 u28 28),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2549 113),(R Z7537 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R Z5170 u78 78),Z1096,Z1096⟩,⟨(R u109 Z1918 109),(R Z7004 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2781 u120 120),(R (R Z7739 u28 28) u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z356,(R (R Z4495 u27 27) u91 91),Z356,Z356⟩,⟨(R u56 Z1214 56),Z5388,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2061 56),(R Z7251 u28 28),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z4838 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5718,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2277 107),(R (R Z7371 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R (R (R Z5061 u27 27) u78 78) u91 91),Z992,Z992⟩,⟨(R u106 Z1772 106),(R Z6907 u28 28),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2613 113),(R Z7600 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,(R (R Z4206 u27 27) u91 91),Z256,Z256⟩,⟨Z1126,Z5236,Z1126,Z1126⟩,⟨Z1969,(R (R Z7060 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u56 Z2846 56),(R Z7772 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z385,Z4604,Z385,Z385⟩,⟨Z1273,Z5476,Z1273,Z1273⟩,⟨Z2088,(R (R Z7304 u16 16) u80 80),Z2088,Z2088⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z613 u80 80),Z4866,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,Z5830,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z7402 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1024,(R Z5093 u78 78),Z1024,Z1024⟩,⟨Z1837,Z6933,Z1837,Z1837⟩,⟨(R Z2677 u120 120),(R Z7649 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z286,(R (R Z4324 u27 27) u91 91),Z286,Z286⟩,⟨Z1145,Z5266,Z1145,Z1145⟩,⟨Z1991,Z7104,Z1991,Z1991⟩,⟨(R u113 Z2934 113),Z7837,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5608,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z7328 u16 16) u80 80),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4919 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1556,Z6745,Z1556,Z1556⟩,⟨(R Z2456 u64 64),(R (R Z7444 u28 28) u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4982,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6796 u28 28),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7508,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z4064,Z183,Z183⟩,⟨(R u23 Z1046 23),(R Z5146 u78 78),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1879,Z6979,Z1879,Z1879⟩,⟨(R u56 Z2748 56),(R Z7689 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z333,Z4464,Z333,Z333⟩,⟨(R u23 Z1168 23),(R (R Z5352 u27 27) u91 91),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2049,(R (R Z7184 u16 16) u80 80),Z2049,Z2049⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u106 Z505 106),Z4802,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1353,(R (R Z5675 u27 27) u91 91),Z1353,Z1353⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z5014,Z931,Z931⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6851 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),Z7574,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4148 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1102,(R (R Z5196 u27 27) u91 91),Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z7023,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2785,(R Z7746 u28 28),Z2785,Z2785⟩⟩,⟨⟨Z363,Z4534,Z363,Z363⟩,⟨(R u56 Z1220 56),Z5434,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2065 56),(R Z7260 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z587 u16 16),(R (R Z4842 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z5733,Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R (R Z7375 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R Z5065 u78 78),Z999,Z999⟩,⟨Z1780,(R (R Z6918 u16 16) u80 80),Z1780,Z1780⟩,⟨Z2626,Z7620,Z2626,Z2626⟩⟩,⟨⟨Z262,Z4214,Z262,Z262⟩,⟨Z1132,Z5242,Z1132,Z1132⟩,⟨Z1976,(R (R Z7064 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u56 Z2853 56),(R Z7779 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z392,Z4656,Z392,Z392⟩,⟨Z1286,(R (R Z5588 u27 27) u91 91),Z1286,Z1286⟩,⟨(R Z2098 u120 120),(R (R (R Z7311 u16 16) u30 30) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z617 u80 80),Z4881,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1513,(R (R Z6273 u16 16) u80 80),Z1513,Z1513⟩,⟨(R u45 Z2338 45),(R Z7414 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3524⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,⟨Z1029,(R Z5116 u78 78),Z1029,Z1029⟩,⟨Z1856,Z6939,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z7655 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4328,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1150 23),Z5272,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1995,Z7114,Z1995,Z1995⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,Z5617,Z1337,Z1337⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,Z3322⟩,⟨⟨(R Z696 u30 30),(R (R Z4925 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1566 u78 78),(R (R Z6766 u16 16) u80 80),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7455 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4992 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6809 u30 30),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7522 u28 28) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z4082,Z187,Z187⟩,⟨Z1076,(R Z5152 u78 78),Z1076,Z1076⟩,⟨Z1886,(R (R Z6992 u28 28) u30 30),Z1886,Z1886⟩,⟨Z2759,(R Z7701 u30 30),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4476 u27 27) u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1203 23),(R (R Z5358 u27 27) u91 91),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2053,(R Z7217 u28 28),Z2053,Z2053⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z4826 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1357,(R (R Z5688 u27 27) u91 91),Z1357,Z1357⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z960 u27 27),Z5024,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1731,Z6886,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R Z7588 u28 28) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4160 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,Z5203,Z1111,Z1111⟩,⟨Z1956,Z7032,Z1956,Z1956⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7755 u28 28),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z372,Z4558,Z372,Z372⟩,⟨Z1241,(R (R Z5445 u27 27) u91 91),Z1241,Z1241⟩,⟨(R u56 Z2069 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z593,Z4850,Z593,Z593⟩,⟨(R Z1488 u30 30),Z5756,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z7388 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1008,Z1008⟩,⟨(R u43 Z1801 43),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7633 u28 28),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z269,Z4262,Z269,Z269⟩,⟨Z1136,(R (R Z5249 u27 27) u91 91),Z1136,Z1136⟩,⟨Z1983,Z7074,Z1983,Z1983⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7787 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4736,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1304 u91 91),(R (R Z5593 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7320 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u45 Z628 45),(R Z4908 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1517,Z6719,Z1517,Z1517⟩,⟨(R u109 Z2358 109),(R Z7424 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3560⟩⟩,⟨⟨⟨Z164,(R Z3980 u78 78),Z164,Z164⟩,⟨Z1033,(R Z5122 u78 78),Z1033,Z1033⟩,⟨Z1862,(R Z6950 u30 30),Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z7661,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,(R (R Z4421 u27 27) u91 91),Z300,Z300⟩,⟨(R u23 Z1155 23),Z5285,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2021,(R Z7132 u28 28),Z2021,Z2021⟩,(R u60 Z2961 60)⟩,⟨⟨Z460,(R Z4760 u78 78),Z460,Z460⟩,⟨Z1341,(R (R Z5653 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u43 Z2214 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3327⟩,⟨⟨(R Z747 u16 16),Z4932,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1571 u78 78),(R (R Z6773 u16 16) u80 80),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2506 113),Z7461,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4955,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u23 Z1586 23),(R Z6783 u28 28),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2511 113),(R Z7491 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z4012,Z176,Z176⟩,⟨Z1038,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1038,Z1038⟩,⟨Z1869,(R Z6962 u30 30),Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z7675,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,Z4429,Z315,Z315⟩,⟨(R u23 Z1161 23),Z5305,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2038,(R Z7140 u30 30),Z2038,Z2038⟩,(R u106 Z2989 106)⟩,⟨⟨(R Z483 u42 42),Z4773,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1346,(R (R Z5661 u27 27) u91 91),Z1346,Z1346⟩,⟨(R u43 Z2223 43),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z906,(R (R Z5000 u27 27) u91 91),Z906,Z906⟩,⟨(R u128 Z1660 128),Z6826,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2530 49),(R Z7531 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z192,Z4116,Z192,Z192⟩,⟨Z1093,(R Z5163 u78 78),Z1093,Z1093⟩,⟨(R u45 Z1892 45),(R Z6999 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2778,(R (R Z7736 u28 28) u30 30),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4488 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1209 23),Z5374,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2058,Z7236,Z2058,Z2058⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u107 Z545 107),Z4831,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1453,Z5710,Z1453,Z1453⟩,⟨(R u107 (R u106 Z2272 106) 107),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z5049,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1769,Z6895,Z1769,Z1769⟩,⟨(R u113 Z2604 113),(R Z7593 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R Z4184 u78 78),Z247,Z247⟩,⟨Z1123,Z5214,Z1123,Z1123⟩,⟨Z1966,(R (R Z7056 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u56 Z2841 56),(R Z7763 u28 28),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z380,Z4582,Z380,Z380⟩,⟨(R (R Z1252 u87 87) u120 120),Z5456,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2082,(R (R Z7301 u16 16) u80 80),Z2082,Z2082⟩,(R u128 Z3186 128)⟩,⟨⟨Z607,Z4860,Z607,Z607⟩,⟨Z1494,Z5769,Z1494,Z1494⟩,⟨(R u109 Z2327 109),Z7398,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1020,(R Z5086 u78 78),Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R (R Z6928 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,(R Z7646 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z277,Z4308,Z277,Z277⟩,⟨Z1142,Z5258,Z1142,Z1142⟩,⟨Z1988,(R Z7098 u30 30),Z1988,Z1988⟩,⟨(R u113 Z2921 113),Z7833,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4743,Z406,Z406⟩,⟨Z1316,Z5601,Z1316,Z1316⟩,⟨(R u106 Z2198 106),(R (R Z7325 u16 16) u80 80),(R u106 Z2198 106),(R u106 Z2198 106)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u109 Z663 109),(R Z4913 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1550,Z6733,Z1550,Z1550⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7431,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z776 u111 111),(R (R Z4979 u27 27) u91 91),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1614 127),Z6790,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2515 113),(R Z7502 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,(R Z4052 u78 78),Z180,Z180⟩,⟨Z1042,(R Z5139 u78 78),Z1042,Z1042⟩,⟨Z1876,(R Z6973 u30 30),Z1876,Z1876⟩,⟨Z2734,Z7683,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4442,Z328,Z328⟩,⟨(R u23 Z1165 23),Z5343,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z2046 u111 111),(R (R Z7175 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2994 u124 124)⟩,⟨⟨Z499,(R (R Z4787 u27 27) u91 91),Z499,Z499⟩,⟨Z1350,(R (R Z5667 u27 27) u91 91),Z1350,Z1350⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z5010,Z921,Z921⟩,⟨(R u128 Z1669 128),(R Z6846 u28 28),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2550 113),Z7564,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4138 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R Z5173 u78 78),Z1098,Z1098⟩,⟨(R u109 Z1924 109),(R Z7005 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2782 u120 120),(R Z7742 u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z357,(R (R Z4496 u27 27) u91 91),Z357,Z357⟩,⟨(R u56 Z1216 56),Z5410,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2062,(R Z7253 u28 28),Z2062,Z2062⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R Z559 u91 91),(R (R Z4839 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5720,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z7372 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R Z5062 u78 78),Z993,Z993⟩,⟨(R u106 Z1774 106),(R Z6908 u30 30),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2614 113),(R Z7601 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z257,(R (R Z4207 u27 27) u91 91),Z257,Z257⟩,⟨Z1127,Z5237,Z1127,Z1127⟩,⟨Z1970,(R (R Z7061 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u56 Z2847 56),(R Z7773 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z386,Z4616,Z386,Z386⟩,⟨(R Z1275 u27 27),Z5483,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2090,(R (R Z7307 u16 16) u80 80),Z2090,Z2090⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z614 u80 80),Z4871,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,Z6085,Z1506,Z1506⟩,⟨(R u45 Z2332 45),Z7406,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3500⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨Z1026,(R Z5094 u78 78),Z1026,Z1026⟩,⟨Z1849,Z6934,Z1849,Z1849⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7650 u28 28),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z289,Z4325,Z289,Z289⟩,⟨Z1146,Z5268,Z1146,Z1146⟩,⟨Z1992,(R Z7108 u28 28),Z1992,Z1992⟩,⟨(R u113 Z2937 113),Z7843,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4751 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1334,Z5609,Z1334,Z1334⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z7329 u16 16) u80 80),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R Z693 u16 16),Z4921,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1558,(R Z6754 u28 28),Z1558,Z1558⟩,⟨(R Z2457 u16 16),(R Z7445 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4983,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6797 u30 30),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z7509,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z184,(R (R Z4074 u27 27) u91 91),Z184,Z184⟩,⟨(R u23 Z1056 23),(R Z5148 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1880,(R Z6982 u28 28),Z1880,Z1880⟩,⟨(R u56 Z2749 56),(R Z7690 u28 28),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z335,(R (R Z4470 u27 27) u91 91),Z335,Z335⟩,⟨(R u23 Z1172 23),(R (R Z5353 u27 27) u91 91),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2050,Z7190,Z2050,Z2050⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z506 u78 78),Z4804,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1354,(R (R Z5678 u27 27) u91 91),Z1354,Z1354⟩,⟨(R u43 Z2247 43),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5016,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6853 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z7576,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4152 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,Z5198,Z1105,Z1105⟩,⟨Z1939,Z7024,Z1939,Z1939⟩,⟨(R Z2786 u120 120),(R Z7750 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z365,Z4536,Z365,Z365⟩,⟨(R u56 Z1221 56),Z5435,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2066 56),(R Z7263 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4844 u27 27) u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,Z5745,Z1477,Z1477⟩,⟨(R u45 Z2310 45),(R (R Z7377 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R Z5066 u78 78),Z1001,Z1001⟩,⟨Z1784,(R (R Z6919 u16 16) u80 80),Z1784,Z1784⟩,⟨Z2628,Z7624,Z2628,Z2628⟩⟩,⟨⟨Z263,Z4236,Z263,Z263⟩,⟨Z1133,Z5245,Z1133,Z1133⟩,⟨Z1979,(R (R Z7065 u16 16) u80 80),Z1979,Z1979⟩,⟨(R u56 Z2856 56),(R Z7782 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z395,Z4704,Z395,Z395⟩,⟨Z1287,(R (R Z5589 u27 27) u91 91),Z1287,Z1287⟩,⟨(R Z2099 u120 120),(R (R Z7312 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3202⟩,⟨⟨Z618,Z4896,Z618,Z618⟩,⟨Z1514,(R (R Z6277 u16 16) u80 80),Z1514,Z1514⟩,⟨(R u45 Z2339 45),Z7418,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3528⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,⟨Z1030,(R Z5117 u78 78),Z1030,Z1030⟩,⟨Z1858,Z6942,Z1858,Z1858⟩,⟨(R u49 Z2687 49),(R Z7656 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4340,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1152 23),Z5275,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2017,(R Z7119 u30 30),Z2017,Z2017⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z449 65),(R Z4757 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,Z5625,Z1338,Z1338⟩,⟨(R u43 Z2210 43),(R (R Z7335 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3323⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4926,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1568 u78 78),(R (R Z6767 u16 16) u80 80),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u128 Z2475 128),(R Z7456 u30 30),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4993 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,Z6813,Z1652,Z1652⟩,⟨(R u49 Z2526 49),(R Z7523 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z4083,Z188,Z188⟩,⟨Z1077,(R Z5155 u78 78),Z1077,Z1077⟩,⟨Z1887,(R Z6994 u28 28),Z1887,Z1887⟩,⟨Z2768,(R Z7703 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z348,(R (R Z4478 u27 27) u91 91),Z348,Z348⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5361 u27 27) u91 91),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2054,Z7223,Z2054,Z2054⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u43 Z521 43),Z4827,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1358,(R (R Z5691 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u43 Z2251 43),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z5027,Z972,Z972⟩,⟨Z1754,Z6887,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z7589 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4163 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨Z1959,(R Z7044 u30 30),Z1959,Z1959⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7756 u28 28),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4560,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1244,(R (R Z5446 u27 27) u91 91),Z1244,Z1244⟩,⟨Z2076,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2076,Z2076⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z594,Z4851,Z594,Z594⟩,⟨(R Z1489 u30 30),Z5759,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z7389 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R Z5077 u78 78),Z1016,Z1016⟩,⟨(R u107 Z1815 107),(R (R Z6924 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7639,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z270,(R (R Z4266 u27 27) u91 91),Z270,Z270⟩,⟨Z1137,(R (R Z5250 u27 27) u91 91),Z1137,Z1137⟩,⟨Z1984,Z7075,Z1984,Z1984⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7788 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z402,Z4738,Z402,Z402⟩,⟨Z1305,(R (R Z5596 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7321 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,(R Z6721 u28 28),Z1518,Z1518⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7425 u30 30),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3564⟩⟩,⟨⟨⟨Z172,Z3998,Z172,Z172⟩,⟨Z1034,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1034,Z1034⟩,⟨Z1863,Z6954,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z7669,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4422 u27 27) u91 91),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1156 23),Z5287,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2025,(R Z7133 u28 28),Z2025,Z2025⟩,(R Z2971 u42 42)⟩,⟨⟨Z465,(R Z4761 u78 78),Z465,Z465⟩,⟨Z1342,(R (R Z5654 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u43 Z2216 43),(R (R Z7339 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3328⟩,⟨⟨(R Z748 u16 16),Z4935,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,(R (R Z6774 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z7462,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4957,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1601,Z6785,Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z7492 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z177,Z4016,Z177,Z177⟩,⟨Z1039,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1039,Z1039⟩,⟨Z1870,Z6966,Z1870,Z1870⟩,⟨(R u113 Z2725 113),Z7678,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z317 23),Z4431,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1162 23),(R (R Z5315 u27 27) u91 91),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2041,(R Z7143 u30 30),Z2041,Z2041⟩,Z2990⟩,⟨⟨(R Z484 u42 42),Z4774,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1347,(R (R Z5663 u27 27) u91 91),Z1347,Z1347⟩,⟨(R u43 Z2224 43),(R (R Z7345 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z5002,Z907,Z907⟩,⟨Z1662,(R (R Z6839 u28 28) u30 30),Z1662,Z1662⟩,⟨(R u49 Z2531 49),(R Z7532 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z193,(R Z4122 u78 78),Z193,Z193⟩,⟨(R Z1094 u87 87),(R Z5165 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1904 45),(R Z7001 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2779,(R (R Z7737 u28 28) u30 30),Z2779,Z2779⟩⟩,⟨⟨Z353,(R (R Z4493 u27 27) u91 91),Z353,Z353⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5377,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2059 56),(R Z7239 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z547 107),Z4833,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1456,Z5712,Z1456,Z1456⟩,⟨(R u107 Z2273 107),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5057 u78 78),Z989,Z989⟩,⟨Z1770,Z6896,Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z7595 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,Z4190,Z249,Z249⟩,⟨Z1124,Z5217,Z1124,Z1124⟩,⟨Z1967,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1967,Z1967⟩,⟨(R u56 Z2843 56),(R Z7764 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z382,Z4584,Z382,Z382⟩,⟨(R Z1253 u120 120),Z5457,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2084,(R (R Z7302 u16 16) u80 80),Z2084,Z2084⟩,(R u128 Z3188 128)⟩,⟨⟨Z611,Z4861,Z611,Z611⟩,⟨Z1497,Z5772,Z1497,Z1497⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7399,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R (R (R Z5090 u27 27) u78 78) u91 91),Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R (R Z6929 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7647 u28 28),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z283,(R (R Z4321 u27 27) u91 91),Z283,Z283⟩,⟨Z1143,Z5259,Z1143,Z1143⟩,⟨Z1989,Z7101,Z1989,Z1989⟩,⟨(R u113 Z2924 113),Z7834,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4744,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,Z5603,Z1317,Z1317⟩,⟨(R u106 Z2199 106),(R (R Z7326 u16 16) u80 80),(R u106 Z2199 106),(R u106 Z2199 106)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u109 Z664 109),(R Z4914 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1552,Z6736,Z1552,Z1552⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7432,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1619 u87 87) u91 91),Z6793,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u113 Z2516 113),(R Z7503 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z4061,Z181,Z181⟩,⟨(R u23 Z1044 23),(R Z5140 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1877,Z6976,Z1877,Z1877⟩,⟨(R u56 Z2736 56),Z7685,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z330,Z4450,Z330,Z330⟩,⟨(R u23 Z1166 23),Z5344,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2047 u111 111),(R (R (R Z7178 u16 16) u28 28) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2999⟩,⟨⟨(R u106 Z500 106),Z4789,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1351,(R (R Z5670 u27 27) u91 91),Z1351,Z1351⟩,⟨(R u107 Z2239 107),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z5012,Z926,Z926⟩,⟨(R Z1672 u80 80),(R Z6849 u30 30),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2551 113),(R Z7568 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1099,(R Z5176 u78 78),Z1099,Z1099⟩,⟨(R u109 Z1925 109),(R Z7006 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2783 u120 120),(R Z7743 u28 28),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z359,(R (R Z4506 u27 27) u91 91),Z359,Z359⟩,⟨(R u56 Z1217 56),(R (R Z5431 u27 27) u91 91),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2063 56),(R Z7255 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z565,(R (R Z4840 u27 27) u91 91),Z565,Z565⟩,⟨(R (R Z1464 u91 91) u124 124),Z5727,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z7373 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨Z995,(R Z5063 u78 78),Z995,Z995⟩,⟨(R u106 Z1775 106),Z6913,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2616 113),(R Z7602 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,(R (R Z4208 u27 27) u91 91),Z258,Z258⟩,⟨Z1128,Z5238,Z1128,Z1128⟩,⟨Z1973,(R (R Z7062 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u56 Z2850 56),(R Z7776 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z389,Z4632,Z389,Z389⟩,⟨(R Z1278 u27 27),Z5489,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2093,(R (R Z7308 u16 16) u80 80),Z2093,Z2093⟩,(R u128 Z3198 128)⟩,⟨⟨Z615,Z4874,Z615,Z615⟩,⟨Z1507,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1507,Z1507⟩,⟨(R u45 Z2333 45),Z7411,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3517⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,⟨Z1027,(R Z5097 u78 78),Z1027,Z1027⟩,⟨Z1850,(R Z6936 u28 28),Z1850,Z1850⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7653 u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z292,Z4326,Z292,Z292⟩,⟨Z1147,Z5269,Z1147,Z1147⟩,⟨Z1993,(R Z7109 u30 30),Z1993,Z1993⟩,(R Z2942 u105 105)⟩,⟨⟨(R u65 Z440 65),(R Z4753 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5610,Z1335,Z1335⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R Z7330 u16 16) u80 80),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,Z3317⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4922,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1560,(R (R Z6764 u16 16) u80 80),Z1560,Z1560⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7448 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4989,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6801,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z7510,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,(R (R Z4076 u27 27) u91 91),Z185,Z185⟩,⟨(R u23 Z1057 23),(R Z5149 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1884,(R Z6983 u30 30),Z1884,Z1884⟩,⟨(R u56 Z2750 56),(R Z7693 u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z341,(R (R Z4472 u27 27) u91 91),Z341,Z341⟩,⟨Z1201,(R (R Z5354 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2051,(R Z7193 u30 30),Z2051,Z2051⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z512,Z4805,Z512,Z512⟩,⟨Z1355,(R (R Z5682 u27 27) u91 91),Z1355,Z1355⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z5019,Z933,Z933⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6869,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7578 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4156 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,Z5199,Z1107,Z1107⟩,⟨Z1943,Z7028,Z1943,Z1943⟩,⟨Z2787,(R Z7752 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z366,Z4554,Z366,Z366⟩,⟨Z1238,(R (R Z5443 u27 27) u91 91),Z1238,Z1238⟩,⟨Z2067,(R (R Z7293 u16 16) u80 80),Z2067,Z2067⟩,Z3158⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4847 u27 27) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1479,Z5753,Z1479,Z1479⟩,⟨(R u45 Z2311 45),(R (R Z7383 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,(R Z5068 u78 78),Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R (R Z6920 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7628,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z267,Z4246,Z267,Z267⟩,⟨Z1134,(R (R Z5247 u27 27) u91 91),Z1134,Z1134⟩,⟨Z1981,(R (R Z7066 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u56 Z2859 56),(R Z7783 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z398,(R Z4733 u78 78),Z398,Z398⟩,⟨(R Z1301 u91 91),(R (R Z5590 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2100 u120 120),(R (R Z7315 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3209⟩,⟨⟨(R u45 Z622 45),(R Z4904 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1515,Z6713,Z1515,Z1515⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7419,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3536⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨Z1031,(R Z5118 u78 78),Z1031,Z1031⟩,⟨Z1859,Z6943,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R Z7657 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4350,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1153 23),Z5278,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2018,(R Z7129 u28 28),Z2018,Z2018⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z455 u105 105),(R Z4758 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1339,Z5630,Z1339,Z1339⟩,⟨(R u43 Z2212 43),(R (R Z7336 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3325⟩,⟨⟨Z724,Z4927,Z724,Z724⟩,⟨(R Z1569 u78 78),(R (R (R Z6769 u16 16) u28 28) u80 80),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7457 u30 30),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R (R Z4994 u27 27) u91 91),Z883,Z883⟩,⟨Z1653,(R Z6819 u28 28),Z1653,Z1653⟩,⟨(R u49 Z2527 49),(R Z7525 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z4084,Z189,Z189⟩,⟨(R Z1089 u87 87),(R Z5157 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1888,(R Z6995 u28 28),Z1888,Z1888⟩,⟨Z2769,Z7706,Z2769,Z2769⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4480 u27 27) u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1206 23),Z5368,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2055 56),Z7227,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3105⟩,⟨⟨(R u43 Z525 43),Z4828,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1359,(R (R Z5700 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z5029,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z1755 u42 42),Z6889,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u49 Z2579 49),(R Z7590 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1119 u30 30),(R (R Z5210 u27 27) u91 91),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1962,(R (R Z7053 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u127 Z2827 127),(R Z7757 u28 28),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z377 u16 16),Z4562,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1248 u87 87),(R (R Z5449 u27 27) u91 91),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2077,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2077,Z2077⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z599,Z4854,Z599,Z599⟩,⟨(R Z1490 u30 30),Z5761,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z7390 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,(R Z5078 u78 78),Z1017,Z1017⟩,⟨(R u107 Z1818 107),(R (R Z6925 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2647 56),Z7641,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z271,Z4280,Z271,Z271⟩,⟨Z1138,(R (R Z5251 u27 27) u91 91),Z1138,Z1138⟩,⟨Z1985,Z7079,Z1985,Z1985⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7789 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4739 u27 27) u91 91),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1306 u91 91),Z5598,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u106 Z2195 106),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u106 Z2195 106),(R u106 Z2195 106)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u109 Z657 109),(R Z4910 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1546,Z6724,Z1546,Z1546⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7427,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3589⟩⟩,⟨⟨⟨Z173,(R (R Z4002 u27 27) u91 91),Z173,Z173⟩,⟨Z1035,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1035,Z1035⟩,⟨Z1864,Z6955,Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z7670,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,(R (R Z4423 u27 27) u91 91),Z309,Z309⟩,⟨(R u23 Z1158 23),Z5290,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2026,(R Z7137 u30 30),Z2026,Z2026⟩,(R u106 Z2978 106)⟩,⟨⟨Z470,(R Z4763 u78 78),Z470,Z470⟩,⟨Z1343,(R (R Z5655 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u43 Z2217 43),(R (R Z7340 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3337⟩,⟨⟨(R Z749 u16 16),(R (R Z4940 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1574 23),Z6779,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2508 113),Z7471,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28916 ok28916)
