import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s23686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 13422755912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1990867) (lf 140749837729828) (lf 1990867) (lf 1990867)) (lf 141303419363565)) (node (node (lf 109960357789828) (lf 918821190502694936) (lf 109960357789828) (lf 109960357789828)) (node (lf 106115288719529) (lf 1008922872817385556) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 1153055656971763762) (lf 1728667) (lf 1728667)) (lf 139654823035114)) (node (node (lf 14295408787) (lf 7600878300367170224158) (lf 14295408787) (lf 14295408787)) (node (lf 6912811079) (lf 828760197098258440) (lf 6912811079) (lf 6912811079)) (lf 7852564517) (lf 3195173)) (node (node (lf 125905424130181) (lf 7600977385056530694184) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724033677) (lf 1153029266142167052) (lf 114912724033677) (lf 114912724033677)) (lf 15906726091) (lf 3342691))) (node (node (node (lf 1597579) (lf 14228676692) (lf 1597579) (lf 1597579)) (node (lf 130853293572238) (lf 139652204838996) (lf 130853293572238) (lf 130853293572238)) (node (lf 974937) (lf 8707709970787567370278) (lf 974937) (lf 974937)) (lf 16577896691)) (node (node (lf 13624270987) (lf 139649520484376) (lf 13624270987) (lf 13624270987)) (node (lf 1432213955031851062) (lf 114355585286192) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1810637) (lf 1062963873617641552) (lf 1810637) (lf 1810637)) (lf 141304358985919)) (node (node (lf 1261056275853262868) (lf 7600923336363444011038) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 57729796874249) (lf 7231979435594699227144) (lf 57729796874249) (lf 57729796874249)) (lf 7449927719) (lf 3227955)) (node (node (lf 12282290311) (lf 16107536496) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644899552838074382) (lf 8707800029585975410702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130307900154029) (lf 3441009))) (node (node (node (lf 13221568645) (lf 918841539252813888) (lf 13221568645) (lf 13221568645)) (node (lf 4094058533) (lf 9371864829330008408128) (lf 4094058533) (lf 4094058533)) (node (lf 1777753) (lf 140749434142768) (lf 1777753) (lf 1777753)) (lf 958549)) (node (node (lf 5301723143) (lf 105561169854488) (lf 5301723143) (lf 5301723143)) (node (lf 106115691421881) (lf 630578717843881992) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101272273) (lf 1153029269363392572) (lf 15101272273) (lf 15101272273)) (lf 3162371)) (node (node (lf 1220749) (lf 7822347315643144585246) (lf 1220749) (lf 1220749)) (node (lf 128107132035209) (lf 828740406157099020) (lf 128107132035209) (lf 128107132035209)) (lf 66528037642341) (lf 3293511)) (node (node (lf 128104447402149) (lf 113261912113206) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 9002812830075578630164) (lf 53331750412361) (lf 53331750412361)) (lf 13503584177088541573198) (lf 3416479))) (node (node (node (lf 13355786375) (lf 112158239719491) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578646) (lf 8855355999663247949896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 1098992666072973360) (lf 1007709) (lf 1007709)) (lf 16577880247)) (node (node (lf 5436219405) (lf 116556286296088) (lf 5436219405) (lf 5436219405)) (node (lf 97926681115941660810297348) (lf 8560027915313891016712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 9002947961154144174142) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 1581215) (lf 918828893258481704) (lf 1581215) (lf 1581215)) (node (lf 13893197963) (lf 1153019370537369612) (lf 13893197963) (lf 13893197963)) (lf 128108474212521) (lf 3539285)) (node (node (lf 1342130965958639626) (lf 954863184614424630) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573325) (lf 828753601907441700) (lf 123709085573325) (lf 123709085573325)) (lf 16040911055) (lf 10940039198)))) (node (node (node (node (lf 155659) (lf 1008906378532012067) (lf 155659) (lf 155659)) (node (lf 12819194023) (lf 123158993305676) (lf 12819194023) (lf 12819194023)) (node (lf 102762974726248130400632900) (lf 1153025969217847332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363537)) (node (node (lf 109962438189188) (lf 86869471903768) (lf 109962438189188) (lf 109962438189188)) (node (lf 12416630952) (lf 1144030862041350228) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956932425629850) (lf 1071960077756121148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711434936395464764)) (node (node (lf 3691192343) (lf 9371765731446508404766) (lf 3691192343) (lf 3691192343)) (node (lf 13893181639) (lf 855785093397463048) (lf 13893181639) (lf 13893181639)) (lf 15638241477) (lf 3326245)) (node (node (lf 1026913085091496068) (lf 8265096200508301541416) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132676) (lf 1153051256375050252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846250155) (lf 3309929))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 16107110512) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 1153051258119880742) (lf 974871) (lf 974871)) (lf 16577880243)) (node (node (lf 5167489029) (lf 12885426200) (lf 5167489029) (lf 5167489029)) (node (lf 17114341567) (lf 140751649783858) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 140753059119208) (lf 778271) (lf 778271)) (lf 9445881521099197104318)) (node (node (lf 1269787) (lf 864777997927317534) (lf 1269787) (lf 1269787)) (node (lf 114912455614661) (lf 7674728314962298044424) (lf 114912455614661) (lf 114912455614661)) (lf 16577798375) (lf 3350935)) (node (node (lf 26940786663461) (lf 109962706485320) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717199) (lf 828752501322055700) (lf 131405532717199) (lf 131405532717199)) (lf 130307497500845) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1080971125838446656) (lf 11074183301) (lf 11074183301)) (node (lf 7852154917) (lf 927847084408291392) (lf 7852154917) (lf 7852154917)) (node (lf 5973385241) (lf 114361557975088) (lf 5973385241) (lf 5973385241)) (lf 134706416615636)) (node (node (lf 10671480967) (lf 1080973869248479256) (lf 10671480967) (lf 10671480967)) (node (lf 12953559225) (lf 9002641686692668473352) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 1153035866433257532) (lf 843877) (lf 843877)) (lf 3252619)) (node (node (lf 1810621) (lf 9371873817837565493278) (lf 1810621) (lf 1810621)) (node (lf 8560226109437932765320) (lf 7674512144379207122956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129453998121) (lf 3490121)) (node (node (lf 101716168319113) (lf 12214796342) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510223439) (lf 936849887495585812) (lf 6510223439) (lf 6510223439)) (lf 132507192090831) (lf 3359103))) (node (node (node (lf 13356032135) (lf 116556286296099) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 8855446071655795523656) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007691) (lf 140753461166128) (lf 1007691) (lf 1007691)) (lf 1144050111280365750)) (node (node (lf 1225023082331226120) (lf 139646433427480) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 112713432342661) (lf 7674593206973476683784) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1153055658179723332) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 303139) (lf 112161460944936) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 1044936278015803404) (lf 42336231399437) (lf 42336231399437)) (lf 8855486620552901755048) (lf 3359067)) (node (node (lf 1053936882281627786) (lf 112163071557696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353743) (lf 1098968476816900132) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946281) (lf 878307491057238046)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (node (lf 16040583339) (lf 116562057658446) (lf 16040583339) (lf 16040583339)) (node (lf 134704738771093) (lf 6567806593440074252326) (lf 134704738771093) (lf 134704738771093)) (lf 141303419314385)) (node (node (lf 5033271307) (lf 1080956277062172696) (lf 5033271307) (lf 5033271307)) (node (lf 532541) (lf 1004417075240370184) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 1044939579503476798) (lf 6241820749) (lf 6241820749)) (lf 69827243663423)) (node (node (lf 10671546515) (lf 113260301500446) (lf 10671546515) (lf 10671546515)) (node (lf 13893165191) (lf 1062950676256882696) (lf 13893165191) (lf 13893165191)) (lf 15906676901) (lf 3326247)) (node (node (lf 10847144912192706764834) (lf 1080956277599633448) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8707854107422429315212) (lf 936826793187737614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194667) (lf 3244397))) (node (node (node (lf 2483134469) (lf 1335416) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 8265042170506912530496) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 828760199379959850) (lf 2023641) (lf 2023641)) (lf 8121131123)) (node (node (lf 112711552835723) (lf 14227767320) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325151) (lf 1062972120223285308) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 1099009163311087726) (lf 1826975) (lf 1826975)) (lf 141304358904001)) (node (node (lf 1302683) (lf 8265042151815214858270) (lf 1302683) (lf 1302683)) (node (lf 114912455614601) (lf 8781587002582412951560) (lf 114912455614601) (lf 114912455614601)) (lf 16040911047) (lf 3506497)) (node (node (lf 57727649128487) (lf 1144027566593523790) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 1153012774004375572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1067481769849749676) (lf 3449251))) (node (node (node (lf 1105927) (lf 918844288233209928) (lf 1105927) (lf 1105927)) (node (lf 7852236821) (lf 9371900858127027437632) (lf 7852236821) (lf 7852236821)) (node (lf 8120901705) (lf 17181376560) (lf 8120901705) (lf 8120901705)) (lf 8121147507)) (node (node (lf 1006739465) (lf 112158239719448) (lf 1006739465) (lf 1006739465)) (node (lf 565315) (lf 1152999579059339272) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8781713131959281877052) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1302559) (lf 9371900839435329765406) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1153012773467504652) (lf 1663051) (lf 1663051)) (lf 108807456308923179341512744) (lf 3359055)) (node (node (lf 828755251310133384) (lf 864791192066850870) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192781) (lf 8707709960891962720276) (lf 62128917192781) (lf 62128917192781)) (lf 16175194343) (lf 3473791))) (node (node (node (lf 2751668233) (lf 123158389522528) (lf 2751668233) (lf 2751668233)) (node (lf 101717107859607) (lf 8855446073854818779212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 936849889508851762) (lf 1810643) (lf 1810643)) (lf 1693419988264484952)) (node (node (lf 12013707411) (lf 819749700785061918) (lf 12013707411) (lf 12013707411)) (node (lf 117111747289221) (lf 7674611221371986198536) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1153055658985029712) (lf 7315726437) (lf 7315726437)) (lf 3522841)) (node (node (lf 1351843) (lf 131952670539816) (lf 1351843) (lf 1351843)) (node (lf 59929625468997) (lf 140749837533196) (lf 59929625468997) (lf 59929625468997)) (lf 1925227) (lf 3440993)) (node (node (lf 103915460059277) (lf 131954281152576) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353737) (lf 9002812838871671652388) (lf 132506252353737) (lf 132506252353737)) (lf 62129856716849) (lf 1080971123556745246)))) (node (node (node (node (lf 1335431) (lf 13691805772) (lf 1335431) (lf 1335431)) (node (lf 16040386703) (lf 139651802185806) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406036) (lf 140748628820006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011731804368)) (node (node (lf 10403029131) (lf 1409048) (lf 10403029131) (lf 10403029131)) (node (lf 35738356211743) (lf 950373881590972452) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 1062957276547874884) (lf 15101305037) (lf 15101305037)) (lf 14093884494345342271550)) (node (node (lf 12282159239) (lf 10604183582) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 7674692286165279014920) (lf 40136939708425) (lf 40136939708425)) (lf 7449944167) (lf 3326251)) (node (node (lf 11342766215) (lf 13691617356) (lf 11342766215) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 936849887092932622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7315693645) (lf 3244399))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (node (lf 100067571941522) (lf 7600977398250670227520) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023623) (lf 1153024870108856362) (lf 2023623) (lf 2023623)) (lf 8121131093)) (node (node (lf 918828891447050372) (lf 17046683672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 175926223028284) (lf 140752455172156) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 7674728343549600366652) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304291655872)) (node (node (lf 1269909) (lf 7600977379558972555294) (lf 1269909) (lf 1269909)) (node (lf 128107668906181) (lf 1153051256106614792) (lf 128107668906181) (lf 128107668906181)) (lf 9076870068535266164902) (lf 3195205)) (node (node (lf 57727112224777) (lf 139649520484472) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523156041) (lf 1098959680723877908) (lf 44535523156041) (lf 44535523156041)) (lf 62129856897103) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1144024264971190339) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680295) (lf 1080969471739166784) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 140750105313328) (lf 14564368585) (lf 14564368585)) (lf 8523800691)) (node (node (lf 5435940873) (lf 113257751363608) (lf 5435940873) (lf 5435940873)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1153055657642852412) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 10551960982613777367054) (lf 1080950780041494558) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893214411) (lf 846753699786522636) (lf 13893214411) (lf 13893214411)) (lf 132506789404841) (lf 3539279)) (node (node (lf 1044936279962452104) (lf 8265060179407863906358) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510223433) (lf 1153035863748902932) (lf 6510223433) (lf 6510223433)) (lf 140203773485263) (lf 548888))) (node (node (node (lf 79791760605869319544422404) (lf 819741997224149016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653869361651925142) (lf 954876378753957966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 9002857882564526833714) (lf 1827019) (lf 1827019)) (lf 1007731)) (node (node (lf 46730922074131) (lf 1144008873956327454) (lf 46730922074131) (lf 46730922074131)) (node (lf 8412670170696942895236) (lf 936823494652854280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1153052362329145452) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 1351717) (lf 7527172394363048755240) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 1153024868095590412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449960491) (lf 3539297)) (node (node (lf 130304812884133) (lf 113263120072776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069898653896) (lf 936849888569327652) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129454063665) (lf 1409187))))) (node (node (node (node (node (lf 90117) (lf 864791194952532022) (lf 90117) (lf 90117)) (node (lf 1062944631225090188) (lf 139651399532616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 8707709969688055742500) (lf 1728659) (lf 1728659)) (lf 132507192107217)) (node (node (lf 900812293645844612) (lf 927828389891653656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105565532897448) (lf 9371954912317672259668) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056395) (lf 855787295641944124) (lf 2056395) (lf 2056395)) (lf 7852630077)) (node (node (lf 14295408773) (lf 7822239229252087496734) (lf 14295408773) (lf 14295408773)) (node (lf 6912860231) (lf 7674647250169005228040) (lf 6912860231) (lf 6912860231)) (lf 6778560549) (lf 3227941)) (node (node (lf 774711505958748292) (lf 8265060171711282511912) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306960662733) (lf 9002947933666353479692) (lf 130306960662733) (lf 130306960662733)) (lf 15906726059) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 15033172003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130854635782286) (lf 131956428636256) (lf 130854635782286) (lf 130854635782286)) (node (lf 729111) (lf 9002857875967457067046) (lf 729111) (lf 729111)) (lf 16846332147)) (node (node (lf 13624500363) (lf 12214255640) (lf 13624500363) (lf 13624500363)) (node (lf 1432213954964668446) (lf 17181696048) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 794719) (lf 1098992670636671056) (lf 794719) (lf 794719)) (lf 140204578824383)) (node (node (lf 10330573011789929414664) (lf 7822284265248361283614) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7986798631) (lf 3391797)) (node (node (lf 15503646887) (lf 1409144) (lf 15503646887) (lf 15503646887)) (node (lf 131405666967755) (lf 1153035863346249742) (lf 131405666967755) (lf 131405666967755)) (lf 132507057823949) (lf 3457393))) (node (node (node (lf 10000375941) (lf 954868685058244672) (lf 10000375941) (lf 10000375941)) (node (lf 4094058517) (lf 7822347334334842257472) (lf 4094058517) (lf 4094058517)) (node (lf 6510288981) (lf 103366441533488) (lf 6510288981) (lf 6510288981)) (lf 134706416615636)) (node (node (lf 5301854223) (lf 1144019866924613656) (lf 5301854223) (lf 5301854223)) (node (lf 12953575613) (lf 828739306377019400) (lf 12953575613) (lf 12953575613)) (node (lf 17248821465) (lf 8560226102284798001212) (lf 17248821465) (lf 17248821465)) (lf 3187075)) (node (node (lf 1548437) (lf 8265069173412979130398) (lf 1548437) (lf 1548437)) (node (lf 128107668906121) (lf 7674485122781442850828) (lf 128107668906121) (lf 128107668906121)) (lf 66527500738633) (lf 3375433)) (node (node (lf 101716168335497) (lf 116560447045686) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434569) (lf 1153019371074240532) (lf 62127843434569) (lf 62127843434569)) (lf 13503584177088541540430) (lf 3441021))) (node (node (node (lf 10134610055) (lf 112163273244748) (lf 10134610055) (lf 10134610055)) (node (lf 11437512780695877238806) (lf 918844283200045128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761883) (lf 140751447654448) (lf 761883) (lf 761883)) (lf 17114783975)) (node (node (lf 5436219401) (lf 123153356161048) (lf 5436219401) (lf 5436219401)) (node (lf 97926681115943859833552900) (lf 1153011673687425032) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1153035866567475262) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 1843359) (lf 100066832859176) (lf 1843359) (lf 1843359)) (node (lf 8634004080183119200394) (lf 846777894411141132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506789159081) (lf 3359063)) (node (node (lf 1342130965958639626) (lf 9371900852629469298742) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178595533) (lf 8560036937906308562980) (lf 132505178595533) (lf 132505178595533)) (lf 17114718415) (lf 10603749406)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983951) (lf 131955086458956) (lf 11476983951) (lf 11476983951)) (node (lf 102762089264516544363790356) (lf 1153035864822644772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177)) (node (node (lf 1006739467) (lf 1144001175226662936) (lf 1006739467) (lf 1006739467)) (node (lf 105565532897448) (lf 1080987063925211232) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321749) (lf 1098981675520393276) (lf 6510321749) (lf 6510321749)) (lf 1711434935858593852)) (node (node (lf 2080563219) (lf 105563719991326) (lf 2080563219) (lf 2080563219)) (node (lf 15503794375) (lf 882806691161735176) (lf 15503794375) (lf 15503794375)) (lf 15638241445) (lf 3162407)) (node (node (lf 1026915284114751620) (lf 9371900844932887904296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117504253868195217548) (lf 1153052355886694412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15772246187) (lf 3342697))) (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (node (lf 7583703081) (lf 139654083887216) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038938879508502) (lf 1153055656166457382) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315699)) (node (node (lf 1207006482449645572) (lf 13422362648) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12819292319) (lf 140752455090226) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 1071986466035187820) (lf 1843423) (lf 1843423)) (lf 9445881518900173848766)) (node (node (lf 2080595987) (lf 9371810767442782191646) (lf 2080595987) (lf 2080595987)) (node (lf 128106595147973) (lf 1153029265873731592) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863) (lf 3375425)) (node (node (lf 22542605918217) (lf 1144024268058640456) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 6936714443421567451156) (lf 131405532684431) (lf 131405532684431)) (lf 1080994218402152652) (lf 3375481))) (node (node (node (lf 13221666949) (lf 107215269593152) (lf 13221666949) (lf 13221666949)) (node (lf 7852154901) (lf 9371873836529263165504) (lf 7852154901) (lf 7852154901)) (node (lf 6510288969) (lf 127555697705008) (lf 6510288969) (lf 6510288969)) (lf 134706416615636)) (node (node (lf 13892706439) (lf 109959216431128) (lf 13892706439) (lf 13892706439)) (node (lf 17248559293) (lf 1152998479547695112) (lf 17248559293) (lf 17248559293)) (node (lf 876647) (lf 8707908141265799938108) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 12684796045) (lf 8265096195010743402526) (lf 12684796045) (lf 12684796045)) (node (lf 8560262138234951729288) (lf 1153002877862707212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 66527500509225) (lf 3391821)) (node (node (lf 128105521160357) (lf 139650191573046) (lf 128105521160357) (lf 128105521160357)) (node (lf 7583965263) (lf 1062950677062189076) (lf 7583965263) (lf 7583965263)) (lf 16175194347) (lf 3383707))) (node (node (node (lf 1122313) (lf 116556286296131) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 9372026963314640552008) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 140753863868464) (lf 614427) (lf 614427)) (lf 13872496543863466164312)) (node (node (lf 1204243) (lf 92369580261406) (lf 1204243) (lf 1204243)) (node (lf 125908377215173) (lf 8560036922513145774088) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 1153049061915164752) (lf 1597603) (lf 1597603)) (lf 3424537)) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 1062950676525318156) (lf 59928820162629) (lf 59928820162629)) (lf 1049465172316979368) (lf 3318163)) (node (node (lf 103915460059301) (lf 113262583201856) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556937) (lf 140748494602276) (lf 123709085556937) (lf 123709085556937)) (lf 62129856946257) (lf 918823944785068062)))) (node (node (node (node (lf 1597573) (lf 13690830883) (lf 1597573) (lf 1597573)) (node (lf 16040419471) (lf 123159127523406) (lf 16040419471) (lf 16040419471)) (node (lf 134704470204565) (lf 1153014974235623462) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837160)) (node (node (lf 2885804043) (lf 92367030124568) (lf 2885804043) (lf 2885804043)) (node (lf 12953559213) (lf 140751649472524) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 1071961177267748926) (lf 761941) (lf 761941)) (lf 14093884496544902529118)) (node (node (lf 12282159251) (lf 116558836432926) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 1098979473275912200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443547845) (lf 3162411)) (node (node (lf 10847144904496058220550) (lf 12215222326) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898083468) (lf 140747018207246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315742797) (lf 3309933))) (node (node (node (lf 4630618117) (lf 983107) (lf 4630618117) (lf 4630618117)) (node (lf 7717969971) (lf 8855337980866691924032) (lf 7717969971) (lf 7717969971)) (node (lf 1777815) (lf 1098979475557613610) (lf 1777815) (lf 1777815)) (lf 66528306159701)) (node (node (lf 11610988677) (lf 15033171992) (lf 11610988677) (lf 11610988677)) (node (lf 1144019871287656606) (lf 140750105501756) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843297) (lf 140753864425588) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 1269907) (lf 8855337962174994251806) (lf 1269907) (lf 1269907)) (node (lf 128106595147913) (lf 9002947931467330224136) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015) (lf 3522881)) (node (node (lf 57727112241161) (lf 116559776251988) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 828755799856988180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1080994217999302828) (lf 3473785))) (node (node (node (lf 1006706695) (lf 1008916280780783688) (lf 1006706695) (lf 1006706695)) (node (lf 7852040213) (lf 8855446067257749012544) (lf 7852040213) (lf 7852040213)) (node (lf 5973286937) (lf 936852081955274800) (lf 5973286937) (lf 5973286937)) (lf 8523817079)) (node (node (lf 3288457229) (lf 1144026463994478616) (lf 3288457229) (lf 3288457229)) (node (lf 581699) (lf 828743704423596040) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9003074060844199149628) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 8855446048566051340318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302231115) (lf 828755799320117260) (lf 5302231115) (lf 5302231115)) (lf 108807751488355205487591464) (lf 3408207)) (node (node (lf 1044936279962468516) (lf 7527172402059630149686) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223437) (lf 9002857866071852417044) (lf 6510223437) (lf 6510223437)) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 4899151881) (lf 131954482544752) (lf 4899151881) (lf 4899151881)) (node (lf 135802102669479) (lf 9371954907919625748556) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 1062950679075455026) (lf 1810635) (lf 1810635)) (lf 1693419988130267224)) (node (node (lf 12013723795) (lf 11544018974) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172896167502018) (lf 1153014972222357512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1153051262549065832) (lf 7852597349) (lf 7852597349)) (lf 3244315)) (node (node (lf 1368227) (lf 11275272232) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 7010609501709550452748) (lf 59928551661581) (lf 59928551661581)) (lf 7449976939) (lf 3473761)) (node (node (lf 130304812884139) (lf 12885884992) (lf 130304812884139) (lf 130304812884139)) (node (lf 1008921229322191048) (lf 1153019372147982372) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 62129722695761) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 13825761358) (lf 1597575) (lf 1597575)) (node (lf 16040583311) (lf 123159530176596) (lf 16040583311) (lf 16040583311)) (node (lf 9002984002601856041108) (lf 846777896155971622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153054011597586640)) (node (node (lf 11476770955) (lf 113261241024536) (lf 11476770955) (lf 11476770955)) (node (lf 69823350956087) (lf 1004417077119418404) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 1071964475802632260) (lf 1843421) (lf 1843421)) (lf 115457101795695841518534718)) (node (node (lf 819742003734659206) (lf 139648580960286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729796874309) (lf 8560136001704948105224) (lf 57729796874309) (lf 57729796874309)) (lf 7986815079) (lf 3178801)) (node (node (lf 15503532199) (lf 13825835086) (lf 15503532199) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 1098979473678565390) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13429734148749317144652) (lf 3285391))) (node (node (node (lf 9463472261) (lf 17046683715) (lf 9463472261) (lf 9463472261)) (node (lf 133053122240674) (lf 8265060184905422045248) (lf 133053122240674) (lf 133053122240674)) (node (lf 1630359) (lf 1153029268155433002) (lf 1630359) (lf 1630359)) (lf 991349)) (node (node (lf 1171471) (lf 918839882200645656) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702576) (lf 1098994321514725456) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 8560172059089269456956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157564758318907584)) (node (node (lf 1269901) (lf 8265060166213724373022) (lf 1269901) (lf 1269901)) (node (lf 128106595131529) (lf 1153052355618258952) (lf 128106595131529) (lf 128106595131529)) (lf 1908841) (lf 3227973)) (node (node (lf 57727649128457) (lf 105565330604086) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412365) (lf 140747420860436) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1008918479804039244) (lf 9597689991) (lf 9597689991)) (node (lf 34638307581975) (lf 9372026958916594040896) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1098982770468175920) (lf 15101272265) (lf 15101272265)) (lf 8523800679)) (node (node (lf 5436219407) (lf 1144027563506122776) (lf 5436219407) (lf 5436219407)) (node (lf 1613893) (lf 738665108900970504) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 7674728344649111994430) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 10671579279) (lf 9372026940224896368670) (lf 10671579279) (lf 10671579279)) (node (lf 15772262603) (lf 936825693676109836) (lf 15772262603) (lf 15772262603)) (lf 128108608430249) (lf 3375445)) (node (node (lf 163830118498314) (lf 9371864823832450269238) (lf 163830118498314) (lf 163830118498314)) (node (lf 7583965257) (lf 1153051256911921172) (lf 7583965257) (lf 7583965257)) (lf 17114718443) (lf 1597464))) (node (node (node (lf 110512261111943) (lf 10603446296) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076626847213796245654) (lf 8855446074954330406990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1153024870645727282) (lf 2056415) (lf 2056415)) (lf 1007723)) (node (node (lf 1677893637) (lf 100066161770526) (lf 1677893637) (lf 1677893637)) (node (lf 8412670172895966150788) (lf 1044909887320358920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1153055660864077932) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 10773348921001831055364) (lf 8265042157312772997160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 7674701295563557027852) (lf 114912724082885) (lf 114912724082885)) (lf 7181262891) (lf 3195235)) (node (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 1044936279626416164) (lf 696403) (lf 696403)) (lf 13577312605488510795824) (lf 112161729380387))))) (node (node (node (node (node (lf 90119) (lf 900819985864507427) (lf 90119) (lf 90119)) (node (lf 1062952877763674252) (lf 113263388508236) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 9002857874867945439268) (lf 1744981) (lf 1744981)) (lf 141303419363561)) (node (node (lf 900812293645844612) (lf 954849988058529816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105565532897448) (lf 1080980466855444564) (lf 105565532897448) (lf 105565532897448)) (node (lf 1663131) (lf 1044938479991849020) (lf 1663131) (lf 1663131)) (lf 1711434936395595868)) (node (node (lf 116558232961156) (lf 8264961087021922041886) (lf 116558232961156) (lf 116558232961156)) (node (lf 5302181895) (lf 1153019370268934152) (lf 5302181895) (lf 5302181895)) (lf 15906709733) (lf 3260709)) (node (node (lf 1026915284316102818) (lf 8855355982071061905448) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 130306155323533) (lf 1153035863212032012) (lf 130306155323533) (lf 130306155323533)) (lf 16846282987) (lf 3211625))) (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (node (lf 130854635749518) (lf 15033368672) (lf 130854635749518) (lf 130854635749518)) (node (lf 974919) (lf 1153024869840420902) (lf 974919) (lf 974919)) (lf 16443662515)) (node (node (lf 1155085) (lf 900819985864507416) (lf 1155085) (lf 1155085)) (node (lf 12953575607) (lf 116010826219570) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 1062977067757174888) (lf 778319) (lf 778319)) (lf 9445881521099734106334)) (node (node (lf 1261056275853262856) (lf 8265006123018195828766) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135164195684672269221896) (lf 8560145008904202862600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 6912794663) (lf 3359031)) (node (node (lf 8486322021408760414342) (lf 17047060606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 1153055654555844622) (lf 131405666967695) (lf 131405666967695)) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 11074117765) (lf 954870336271843392) (lf 11074117765) (lf 11074117765)) (node (lf 7852236851) (lf 8265069192104676802624) (lf 7852236851) (lf 7852236851)) (node (lf 5973385289) (lf 104465953177648) (lf 5973385289) (lf 5973385289)) (lf 16443654372)) (node (node (lf 10671480971) (lf 918844280247222296) (lf 10671480971) (lf 10671480971)) (node (lf 12953575609) (lf 6936606350433440595976) (lf 12953575609) (lf 12953575609)) (node (lf 17248821457) (lf 8707800054874742849596) (lf 17248821457) (lf 17248821457)) (lf 3219847)) (node (node (lf 1548429) (lf 8855364983772758523934) (lf 1548429) (lf 1548429)) (node (lf 8560262142083443769540) (lf 1152999579327774732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 66528037642313) (lf 3424585)) (node (node (lf 128105521160359) (lf 123157516910646) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465225) (lf 846777894948012052) (lf 5436465225) (lf 5436465225)) (lf 13503584176538450182222) (lf 3506557))) (node (node (node (lf 11208351879) (lf 1008922877850550356) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091763) (lf 9371864833728054919240) (lf 105015777091763) (lf 105015777091763)) (node (lf 680011) (lf 140753058463792) (lf 680011) (lf 680011)) (lf 17114783927)) (node (node (lf 1225023080049508360) (lf 131949449314328) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 117111747322053) (lf 747672308155727880) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1153055657777070142) (lf 1925315) (lf 1925315)) (lf 3277077)) (node (node (lf 1843393) (lf 105564391079976) (lf 1843393) (lf 1843393)) (node (lf 1679437) (lf 855785093665898508) (lf 1679437) (lf 1679437)) (lf 1080992019110461640) (lf 3408215)) (node (node (lf 11611234443) (lf 9371954895824997842998) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573321) (lf 101166076002340) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762366017742) (lf 13087522846)))) (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (node (lf 16040419495) (lf 13691191372) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726248130400632852) (lf 1153051257985663012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 1812045835) (lf 11274616856) (lf 1812045835) (lf 1812045835)) (node (lf 12886417576) (lf 1144046255204139120) (lf 12886417576) (lf 12886417576)) (node (lf 6510321741) (lf 140750106329148) (lf 6510321741) (lf 6510321741)) (lf 1711431637323710524)) (node (node (lf 2080563207) (lf 109961766567966) (lf 2080563207) (lf 2080563207)) (node (lf 13490512007) (lf 936849886690279432) (lf 13490512007) (lf 13490512007)) (lf 16443613413) (lf 3211559)) (node (node (lf 1368103) (lf 8855446054063609479208) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1153055654421626892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9224444023324234301610) (lf 3178861))) (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (node (lf 7583834161) (lf 17046683768) (lf 7583834161) (lf 7583834161)) (node (lf 1827033) (lf 101166478655530) (lf 1827033) (lf 1827033)) (lf 9224480056519836713138)) (node (node (lf 11610988683) (lf 13690830872) (lf 11610988683) (lf 11610988683)) (node (lf 17114325175) (lf 134154580066420) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 1099008063799459948) (lf 1827023) (lf 1827023)) (lf 9408965512754617893054)) (node (node (lf 2080595979) (lf 7527172388865490616350) (lf 2080595979) (lf 2080595979)) (node (lf 110514274869385) (lf 8560226073697495678984) (lf 110514274869385) (lf 110514274869385)) (lf 15638257831) (lf 3408193)) (node (node (lf 57727112241189) (lf 1080976072298594380) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 9002749779680795328532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080994218402152620) (lf 3408249))) (node (node (node (lf 13221798021) (lf 1144019869408149568) (lf 13221798021) (lf 13221798021)) (node (lf 4093943829) (lf 8855392024062220468288) (lf 4093943829) (lf 4093943829)) (node (lf 8120967257) (lf 129754720993328) (lf 8120967257) (lf 8120967257)) (lf 16443539668)) (node (node (lf 13892837519) (lf 1144024264971190296) (lf 13892837519) (lf 13892837519)) (node (lf 17248559289) (lf 639585917098639368) (lf 17248559289) (lf 17248559289)) (node (lf 876611) (lf 9003056046445689634876) (lf 876611) (lf 876611)) (lf 3318163)) (node (node (lf 14832607381) (lf 8855392005370522796062) (lf 14832607381) (lf 14832607381)) (node (lf 8560262142083443769480) (lf 7674584201973245181964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 108807751488355205487820872) (lf 3440973)) (node (node (lf 128104447385737) (lf 7527136373262611120182) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 1098979474081218580) (lf 53331750395977) (lf 53331750395977)) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 1677795335) (lf 116561319755860) (lf 1677795335) (lf 1677795335)) (node (lf 105015777091735) (lf 8265069198701746569292) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007643) (lf 846777896961278002) (lf 1007643) (lf 1007643)) (lf 1693419988264583272)) (node (node (lf 3422724115) (lf 8264898036627138740254) (lf 3422724115) (lf 3422724115)) (node (lf 117111478853765) (lf 1153012773199069192) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1153051260938453072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473689)) (node (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1071957875780075532) (lf 44535388872717) (lf 44535388872717)) (lf 1080992019110232232) (lf 3375457)) (node (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579145) (lf 828760198977306660) (lf 132505178579145) (lf 132505178579145)) (lf 62129856946225) (lf 918841536971112478)))) (node (node (node (node (lf 1138823) (lf 13691543628) (lf 1138823) (lf 1138823)) (node (lf 12819161231) (lf 131955220676686) (lf 12819161231) (lf 12819161231)) (node (lf 9003002018649834406084) (lf 101166210220070) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085498367919587536)) (node (node (lf 2885902347) (lf 1144006672784883736) (lf 2885902347) (lf 2885902347)) (node (lf 12886450348) (lf 140752454844436) (lf 12886450348) (lf 12886450348)) (node (lf 761933) (lf 140750240546878) (lf 761933) (lf 761933)) (lf 14093884496544902398014)) (node (node (lf 10671546503) (lf 123155906297886) (lf 10671546503) (lf 10671546503)) (node (lf 1646665) (lf 140749837500424) (lf 1646665) (lf 1646665)) (lf 16443547813) (lf 3195179)) (node (node (lf 88859811120682653817520134) (lf 12886310976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 846777894545358862) (lf 1695823) (lf 1695823)) (lf 7584194661) (lf 3342701))) (node (node (node (lf 2483200005) (lf 1597560) (lf 2483200005) (lf 2483200005)) (node (lf 11289920813158002606098) (lf 900825486644019264) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728711) (lf 140749837778986) (lf 1728711) (lf 1728711)) (lf 958579)) (node (node (lf 13758472325) (lf 16107044888) (lf 13758472325) (lf 13758472325)) (node (lf 1581121) (lf 140751649865788) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 7674701321951836094524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304291786976)) (node (node (lf 1269899) (lf 900806794946347038) (lf 1269899) (lf 1269899)) (node (lf 128107132035269) (lf 1153035862943596552) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927) (lf 3547567)) (node (node (lf 26940786647049) (lf 1144030865128407124) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 1153014973027663892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1957999) (lf 3506553))) (node (node (node (lf 2617319431) (lf 1080973874818842696) (lf 2617319431) (lf 2617319431)) (node (lf 1387172460931350548) (lf 1008911877701107776) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 8120901657) (lf 1062952873400696880) (lf 8120901657) (lf 8120901657)) (lf 8121147495)) (node (node (lf 5435940877) (lf 954876376337989656) (lf 5435940877) (lf 5435940877)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1153051259596275772) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 1008893186003435550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5167996939) (lf 1153014972490792972) (lf 5167996939) (lf 5167996939)) (lf 108807751488355205353373736) (lf 3440975)) (node (node (lf 1044928033423917192) (lf 8265042165009354391606) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965261) (lf 1153024868632461332) (lf 7583965261) (lf 7583965261)) (lf 17114734831) (lf 3539327))) (node (node (node (lf 4899282953) (lf 1144046259834699888) (lf 4899282953) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 1080976068808933452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1098979476094484530) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 954857689606422558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7822338331541218279556) (lf 101164196954120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1153052362060709992) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 1400995) (lf 139649252048936) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 7674692288364302270476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742763) (lf 3490145)) (node (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670284) (lf 846777896021753892) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129722695729) (lf 864783498371137576)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (node (lf 104465014505614) (lf 131955623329876) (lf 104465014505614) (lf 104465014505614)) (node (lf 9003002017000365523092) (lf 1044936279760633894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1990771)) (node (node (lf 13624254603) (lf 131952938975256) (lf 13624254603) (lf 13624254603)) (node (lf 69823350956063) (lf 140751649669156) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 1098986073566904388) (lf 14832804045) (lf 14832804045)) (lf 141304358985975)) (node (node (lf 1261021641035644936) (lf 7379562407478526738462) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535120437257) (lf 8707709954294892953608) (lf 44535120437257) (lf 44535120437257)) (lf 7047274567) (lf 3326257)) (node (node (lf 100616656707719) (lf 14228488276) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 8707709957593427836942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057873101) (lf 3342703))) (node (node (node (lf 10000343173) (lf 900827140743299136) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177395601554) (lf 8855355995265201438784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023575) (lf 1153055656434892842) (lf 2023575) (lf 2023575)) (lf 8121131093)) (node (node (lf 5301723147) (lf 927847081589604376) (lf 5301723147) (lf 5301723147)) (node (lf 175926223028272) (lf 140753864646772) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 8707746011679214305340) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1157564758318907584)) (node (node (lf 1548443) (lf 8855355976573503766558) (lf 1548443) (lf 1548443)) (node (lf 128107668971721) (lf 1153055654153191432) (lf 128107668971721) (lf 128107668971721)) (lf 66528037642343) (lf 3293509)) (node (node (lf 101716168335525) (lf 109963377180726) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434573) (lf 828760197903564820) (lf 62127843434573) (lf 62127843434573)) (lf 13503584177088541573222) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1080976073842098252) (lf 10134560903) (lf 10134560903)) (node (lf 11437260579116744491030) (lf 1144019866925072448) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159866671304) (lf 140750642249776) (lf 123159866671304) (lf 123159866671304)) (lf 8523800631)) (node (node (lf 3288440841) (lf 1008922871206674456) (lf 3288440841) (lf 3288440841)) (node (lf 46734412161093) (lf 828752500516749320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 8560172060188781084734) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 12819095695) (lf 1144001175227400222) (lf 12819095695) (lf 12819095695)) (node (lf 13758980235) (lf 140746883989516) (lf 13758980235) (lf 13758980235)) (lf 132506789388489) (lf 3391829)) (node (node (lf 163834346430498) (lf 8265069186607118663734) (lf 163834346430498) (lf 163834346430498)) (node (lf 7584096337) (lf 1153055654958497812) (lf 7584096337) (lf 7584096337)) (lf 140203773452495) (lf 10939727896))) (node (node (node (lf 110512261111941) (lf 864777994168942616) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651826838) (lf 1080977168320561230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1153035865762168882) (lf 1728715) (lf 1728715)) (lf 17114816755)) (node (node (lf 5704458261) (lf 7084369466302363254814) (lf 5704458261) (lf 5704458261)) (node (lf 1630279) (lf 1098953083654111240) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1153055660998295662) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 95119098552453) (lf 8855337967672552390696) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323595) (lf 9002866868873060663308) (lf 130306155323595) (lf 130306155323595)) (lf 16040960235) (lf 3228003)) (node (node (lf 130304812884109) (lf 123158724870216) (lf 130304812884109) (lf 130304812884109)) (node (lf 1745107) (lf 1062950678135930916) (lf 1745107) (lf 1745107)) (lf 13577312604388730732592) (lf 112161730093132))))) (node (node (node (node (node (lf 548871) (lf 900819985864613942) (lf 548871) (lf 548871)) (node (lf 1062952877763625100) (lf 116561923440716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 1153024869706203172) (lf 64327135043605) (lf 64327135043605)) (lf 132507192074449)) (node (node (lf 109962438189190) (lf 1080950779503951896) (lf 109962438189190) (lf 109962438189190)) (node (lf 12886417590) (lf 9372026969911710318676) (lf 12886417590) (lf 12886417590)) (node (lf 2056347) (lf 1062952878501363772) (lf 2056347) (lf 2056347)) (lf 1711434936395595836)) (node (node (lf 2080579607) (lf 819742001653530654) (lf 2080579607) (lf 2080579607)) (node (lf 98531217785703672605851654) (lf 846777894142705672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443580645) (lf 3309861)) (node (node (lf 8412490009117514285188) (lf 927833890268758056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 1153049057351761932) (lf 130305886822541) (lf 130305886822541)) (lf 16040943819) (lf 3228009))) (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (node (lf 4362477609) (lf 139653010145376) (lf 4362477609) (lf 4362477609)) (node (lf 581655) (lf 1153029267886997542) (lf 581655) (lf 581655)) (lf 16846348531)) (node (node (lf 5167489035) (lf 100063611633688) (lf 5167489035) (lf 5167489035)) (node (lf 140200686117047) (lf 950373882530496562) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 1099005864776204392) (lf 1040479) (lf 1040479)) (lf 9445881521099733975230)) (node (node (lf 1261056275853246472) (lf 8855301933377975222302) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 99135754527527676485877768) (lf 1153025967338799112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040927463) (lf 3244351)) (node (node (lf 1384489) (lf 918844286689706056) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 6567779561946705330196) (lf 113813078204559) (lf 113813078204559)) (lf 132507057627309) (lf 3506545))) (node (node (node (lf 13221601413) (lf 1008913531800387648) (lf 13221601413) (lf 13221601413)) (node (lf 3422855189) (lf 8855365002464456196160) (lf 3422855189) (lf 3422855189)) (node (lf 8120901717) (lf 107764488110128) (lf 8120901717) (lf 8120901717)) (lf 16443654356)) (node (node (lf 13892706443) (lf 954873077803057176) (lf 13892706443) (lf 13892706443)) (node (lf 17248559295) (lf 7674476113383164837896) (lf 17248559295) (lf 17248559295)) (node (lf 9445746397716005191888) (lf 9002947960054632546364) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227907)) (node (node (lf 1810573) (lf 927828392710619166) (lf 1810573) (lf 1810573)) (node (lf 7969930299079227113608) (lf 828743704692031500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 66528037642281) (lf 3457353)) (node (node (lf 128104447402121) (lf 131953610063926) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 882806691967041556) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 13355835527) (lf 1080980471888609364) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 954873080219074632) (lf 101717107957927) (lf 101717107957927)) (node (lf 679963) (lf 140753326932016) (lf 679963) (lf 679963)) (lf 16577781943)) (node (node (lf 1225023082331226124) (lf 1144046255204073496) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 125907840344261) (lf 828753600028393480) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1153035866970128452) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 15033958558) (lf 109962437656616) (lf 15033958558) (lf 15033958558)) (node (lf 59928551710789) (lf 936849886958714892) (lf 59928551710789) (lf 59928551710789)) (lf 1080992019110461608) (lf 3424599)) (node (node (lf 15772000427) (lf 109964048269376) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595529) (lf 1044925280483147812) (lf 132505178595529) (lf 132505178595529)) (lf 1974385) (lf 864780749256523806)))) (node (node (node (node (lf 1138821) (lf 12885450816) (lf 1138821) (lf 1138821)) (node (lf 12819193999) (lf 139651667968076) (lf 12819193999) (lf 12819193999)) (node (lf 134704738771141) (lf 1153055656032239652) (lf 134704738771141) (lf 134704738771141)) (lf 141303419347153)) (node (node (lf 2885787659) (lf 1008898681950502936) (lf 2885787659) (lf 2885787659)) (node (lf 1548349) (lf 950373879711924232) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 936853188446388286) (lf 794717) (lf 794717)) (lf 2089087)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 15503843527) (lf 1044936277747367944) (lf 15503843527) (lf 15503843527)) (lf 15906676933) (lf 3227943)) (node (node (lf 10846928731713944436742) (lf 1008898683561574440) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707854109071898132620) (lf 101164599607310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941613) (lf 3195245))) (node (node (node (lf 1409392645) (lf 983075) (lf 1409392645) (lf 1409392645)) (node (lf 1369155863667154984) (lf 7527172407557188288576) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1777863) (lf 140748897255466) (lf 1777863) (lf 1777863)) (lf 2007157)) (node (node (lf 13758472331) (lf 13825064984) (lf 13758472331) (lf 13758472331)) (node (lf 140200551833759) (lf 1062965523153518652) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 140753327554668) (lf 2089183) (lf 2089183)) (lf 141304358904033)) (node (node (lf 1270031589404983306) (lf 7600959365160463040542) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 128107132035271) (lf 8707800026287440527368) (lf 128107132035271) (lf 128107132035271)) (lf 16577847527) (lf 3440961)) (node (node (lf 26940786663433) (lf 113261241368654) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 1153011674492731412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1080994218401956012) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 1144021520621748288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7852236837) (lf 954868682172563520) (lf 7852236837) (lf 7852236837)) (node (lf 6510288921) (lf 134152767569968) (lf 6510288921) (lf 6510288921)) (lf 2023543)) (node (node (lf 927828394254614662) (lf 1080976068271767576) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1153027620231151800) (lf 7674485120582419595272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1153049060572987452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 990895282450497676) (lf 954849990474891294) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8560262142083443753096) (lf 1153011673955860492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 108807751488355205487820840) (lf 3490125)) (node (node (lf 128105521160329) (lf 7822284278442500816950) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436448841) (lf 140749837598740) (lf 5436448841) (lf 5436448841)) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 1677795333) (lf 1080987068958376032) (lf 1677795333) (lf 1677795333)) (node (lf 135802505339063) (lf 8855365009061525962828) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 882806693980307506) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988264583256)) (node (node (lf 1812127763) (lf 9371702681051725103134) (lf 1812127763) (lf 1812127763)) (node (lf 125908377247941) (lf 828755799051681800) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1153052360450097232) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 417827) (lf 123156577386536) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 1098979473544347660) (lf 59928820162573) (lf 59928820162573)) (lf 1080992018976014504) (lf 3408225)) (node (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 6936777502612443775012) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913457) (lf 1008913529518686238)))) (node (node (node (node (lf 1204359) (lf 13690830915) (lf 1204359) (lf 1204359)) (node (lf 16040583335) (lf 13825409102) (lf 16040583335) (lf 16040583335)) (node (lf 8117540287063797563540) (lf 1044926379994775590) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011731837136)) (node (node (lf 9597722763) (lf 100067101294616) (lf 9597722763) (lf 9597722763)) (node (lf 1564735) (lf 116010826104868) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1044942878038360132) (lf 15101305045) (lf 15101305045)) (lf 14093884496544365527102)) (node (node (lf 12282224791) (lf 131951999451166) (lf 12282224791) (lf 12282224791)) (node (lf 57729259987013) (lf 7231970428395444469768) (lf 57729259987013) (lf 57729259987013)) (lf 15369543845) (lf 3244331)) (node (node (lf 12282306727) (lf 13423181896) (lf 12282306727) (lf 12282306727)) (node (lf 61028197556295) (lf 855785093800116238) (lf 61028197556295) (lf 61028197556295)) (lf 7584194637) (lf 3162479))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (node (lf 133602945163411) (lf 9371846814931498893376) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728663) (lf 8707709972986590625834) (lf 1728663) (lf 1728663)) (lf 8121131109)) (node (node (lf 13758734477) (lf 983064) (lf 13758734477) (lf 13758734477)) (node (lf 35738356260913) (lf 140750105600060) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 1153025970828460092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304291786944)) (node (node (lf 10671579283) (lf 9371846796239801221150) (lf 10671579283) (lf 10671579283)) (node (lf 114912455598217) (lf 1153049057083326472) (lf 114912455598217) (lf 114912455598217)) (lf 15503777959) (lf 3178821)) (node (node (lf 57727649128485) (lf 131952939040880) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 101165002260500) (lf 1712209) (lf 1712209)) (lf 62129856929871) (lf 3539321))) (node (node (node (lf 2617368583) (lf 1144024264971190307) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 9371954901322555981888) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1098981670956531760) (lf 15101272277) (lf 15101272277)) (lf 8121147447)) (node (node (lf 3288457225) (lf 1080977167783411736) (lf 3288457225) (lf 3288457225)) (node (lf 1630403) (lf 1153002877594271752) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1153052359107919932) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 10551960982613777399822) (lf 9371954882630858309662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7181295691) (lf 101164465389580) (lf 7181295691) (lf 7181295691)) (lf 132506789404873) (lf 3457359)) (node (node (lf 1044936279962468488) (lf 9371846809433940754486) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 1153025968144105492) (lf 62128917192777) (lf 62128917192777)) (lf 16175194319) (lf 286744))) (node (node (node (lf 40134926082057) (lf 94568603435032) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925158) (lf 9372026965513663807564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 140749837844530) (lf 1810587) (lf 1810587)) (lf 1040507)) (node (node (lf 1220629) (lf 94568604172318) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 846751500763267080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1153055660595642472) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 1466531) (lf 7379562412976084877352) (lf 1466531) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 8707709956493916209164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8255299691) (lf 3514795)) (node (node (lf 103915460010125) (lf 112163608428616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670280) (lf 855785095276511268) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 62129722499121) (lf 1144006675268616232)))) (node (node (node (node (lf 1335435) (lf 14228414548) (lf 1335435) (lf 1335435)) (node (lf 130854635782310) (lf 14228062292) (lf 130854635782310) (lf 130854635782310)) (node (lf 729159) (lf 140749837746214) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 11476787339) (lf 11543707672) (lf 11476787339) (lf 11476787339)) (node (lf 69823216672799) (lf 140752454975524) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 140750643200068) (lf 1810645) (lf 1810645)) (lf 141304358985967)) (node (node (lf 10330573011789929414664) (lf 7527136360068471586846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 1153024867827154952) (lf 57729259970569) (lf 57729259970569)) (lf 7047274535) (lf 3195187)) (node (node (lf 127005875314855) (lf 15033794656) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 1153024868229808142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 11074084997) (lf 918839888039215168) (lf 11074084997) (lf 11074084997)) (node (lf 133052920774802) (lf 918839885153534016) (lf 133052920774802) (lf 133052920774802)) (node (lf 9076798002143725928598) (lf 101167015542832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 958565)) (node (node (lf 2080497671) (lf 1080969471201902616) (lf 2080497671) (lf 2080497671)) (node (lf 175926223011888) (lf 5239505895649074839560) (lf 175926223011888) (lf 175926223011888)) (node (lf 17248821469) (lf 9002893916859104002108) (lf 17248821469) (lf 17248821469)) (lf 141303352131776)) (node (node (lf 12684845205) (lf 918821193455861790) (lf 12684845205) (lf 12684845205)) (node (lf 119311039013001) (lf 639588116121894924) (lf 119311039013001) (lf 119311039013001)) (lf 66527500755017) (lf 3342661)) (node (node (lf 92919941079177) (lf 112162400469046) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465229) (lf 6936777493816350752788) (lf 5436465229) (lf 5436465229)) (lf 13503521126143666995278) (lf 3391869))) (node (node (node (lf 11208302727) (lf 112158239719459) (lf 11208302727) (lf 11208302727)) (node (lf 11437512784544503578662) (lf 8265060189303468556360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761931) (lf 1062963868517138480) (lf 761931) (lf 761931)) (lf 17114783987)) (node (node (lf 5435924489) (lf 1080980466318344216) (lf 5435924489) (lf 5435924489)) (node (lf 97926681079912863791333380) (lf 7674584199774221926408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8560226103384309628990) (lf 1892547) (lf 1892547)) (lf 3375377)) (node (node (lf 8191210140077751713934) (lf 11544100904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772278987) (lf 828760197366693900) (lf 15772278987) (lf 15772278987)) (lf 132506789388457) (lf 3490133)) (node (node (lf 1342130965958639626) (lf 8265096208204882935862) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858317001) (lf 747687701318516772) (lf 114912858317001) (lf 114912858317001)) (lf 17114718439) (lf 10603487262))) (node (node (node (lf 92368171745412) (lf 900806791724777496) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653868811560468630) (lf 9372026966613175435342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1153051258925187122) (lf 2056403) (lf 2056403)) (lf 17114816747)) (node (node (lf 10182981044251920580612) (lf 7527091324072197799966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5302198343) (lf 140746615554056) (lf 5302198343) (lf 5302198343)) (lf 7852564549) (lf 3178789)) (node (node (lf 125905692598437) (lf 9371846801737359360040) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323589) (lf 1153025967607234572) (lf 130306155323589) (lf 130306155323589)) (lf 16846266603) (lf 3309923)) (node (node (lf 846771849111306380) (lf 131954818023496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728707) (lf 1098979475154960420) (lf 1728707) (lf 1728707)) (lf 132507192107241) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p23686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b4578817100ce14440f7818480cf019c0c180eb1665001e0038171030214440c2818903f2012458c8ad504a2090c5998d7f16050606003818b165205c45978067166606040c180eb15e207740c48025008a2b1c0478d5683bb001c0338b33030603ac5788181165e13e40c58b2915f2142c59685f503b62b1c0fb8d8a83b7023c1b98d4703c1062e0b8804d0a2e06220c1cb2f15f205c46a8818503062ca42858045165a2b1c1c685f506e626b42d987fb043218520c0c06716662cbc57c81710ae615d45988af101d6060c02282130b6503ae0b881eb163209141288b0315aa01240788d8d0311019e59781710a2a06140c48011004a01140268049158e2ca456a80eb00ce15d457881eb1632090c6aa8b0281d72cbc57c85e70bea342459685270acd019e59784fb06e60b4428a859b0f221e4c36486cd0e761b6c17184050156023c57881eb1632090c6a08b02800f2c340ee8b03034e2be40de81cb15d22cb428f818102fa062c0f581ef03da2c645978243048a13c42fa8ad5166603ac033800705a213340c98b290e1634cc36183650f1a166a075c23303221c2c361871b052208ba033caf903962cb459785f509e22b1c58c81bd15d2147c0d38a8f152215c40c8870b0e1a1b0c362871b03b61c7c3bd822f046a133c15b80d301d615cc5918acf020a2cc4136826f00cd15c657c81cb165a2cbc2fa81bd15d2147c0d3825704b22c8c0ed86c30e16083c0c98057159d076e38d8d88831706040e58b2d037a2ba428f81dd1606069c5788d7d1b0608cc38a86c50e1a064c003818b165e13c43c0418b837a2ba40e58b2d0a3e069c0c08af11b061c54362870d0326001c00280010e2e1b243be87130d861b5c0ee8b031afa08cc0be817f03f207ec58c8ac70486091456a8b3303162ca469983650155062e36b84f5099e15c42bc8b31031602ac1b285aa8317180459a418183962cb40de8ae90a3e077458181710316003c0128045009a06040248ac716522b5416884f50c3e2bc46bd81db1a9a08cc38b836506e61b24597877d099e15c42d8461f8c3e160c0f4461f96522b1c597838d06e61ff20c5c1cb165a06f4574851f03ba2c0c0b8818b09de144428b8515165e2ca459982d10c3e09141258b1915aa1e04578814b12c11c3e364870e92c305c40c58517165214445978af9158e0e341b989610b651e066bc85750e320eae26786d10f01019e2088413087e0d2416b8067075614c418941dd82e2077456a804901e235640c58d8d89aa08fa6c5c6831631362611782b5050d361e2d58d858afe16042444d599ab2077456a80f102e208e412b8d7d161905360a684889afb2bc40d38d849ab3077456a80f102e207ac0f78b19165e35546ac4d49823209f20eec1dd15e235240f5817f1b0d35260b88d4909a6135411f801d03d135260b8818b001e004411f84e303d107766be825703ba2c340e58b2d15f205c46c484d50a22145c0c08d49047a2cbc5948365003a0dcc05c8ac69b1305c40c58011004a0114026823d158e2ca42718d4d06ca0dcc2d88b2e83bb069c57c817f161a06f40e58ae9165a147c6c48b2f0aea13c42fa81dd0e261b0c3c1854f0c7636026c4c1f91b0f2c641288d809afb069c6be8b0d1b0b06f40e58ae9165a147c0c8870d0d8a1c546c1c1db03ba2b1c2ba81fb165d36065998d7f8c4a19126becb0d1af7069c0b881bd03962ba4596851f03221c34362871503b62b1c022818b0a222cbc6bcc57503b9076e04781da9aef1c346bac7bb0e2935c60b88d709ae705c40c54d71808a062a6b7cd670dad35b616a804d0a2e0bda6b5c2d5009a145c17c4d6982d606426b3c7b90e250e4e219827c871b0e4c239838c9acb34bc0a74d638ed61b6a6b0c4591abf127c20c4d5d8db2356e3d4873a9ab31a0c5994d5786e602ac36b86c30e2607826aac625047d354e04780aa9aa305c40268517030d353e3c887038f521c0a3fec7fd048e2c3456f818b030a2be40e581bd0ff62cb24b0c53b0ffa062c2888b2f042617d430a89ac8ff72ba429d81b112c21fec012804503022b1c2d98d4d15e2084c59885ef135a18542c185b09a9b023c6a686c30e26076a6a6c6d70155352e364877d099d35262778511165e15d42fa81dd1a8f166c38987b90f1916ce56380d3159d16be2d784d30b6535160b680570325350e3e586f49a8318943244d3f95be2c641268ad49a7b05dc099823e9a77075c0e8850b0ac934e631285070c8534de25584c309821a9424183ac9a6b1ecc2b7c7a50e8d15b62b784d10ad92b8625583fd08ae10fa334c1b103522b82313c4ab07c20d641d74339895a347a195c339065610fa1a7c43f0912189c276867f0cd10d261a7842f069134ce16a84130a260bea698c1710a2e062a2c2c5870b0a1222697c133026a008a696c76f0aab1f043ae45538aaa13242a94d2b8f821dba694c35306ed349e1b083b49a4b0ac45104d23895a0c241ac83df075d348625583e51a3f0c241d94d1d861212ac1f283ae9a3712ac1f58499098d3466315823e9a2f049437a87cb0dcd345628c85790b7d344e0bf856103a5344628385649a1f11543374d0d8946110c24584b89a17043c0aa4d0996622cbc2f68af89a0f128c1ee844f0979341624684a307a6027622784b48133026404e84889a0705b40ee4d0181e208f267fc16902f5) (q (ReplayFast.packedGroup 6 0x1aae25786aa9a9b197c6a6458382ea160a68dc45b1a3538fe3298dce9c7b045c155815f8962057a71dc48b15e138e60838e3781fa048271ac3d10b2e33b2719c15308d60e6a718c109013b113c25181251b2e0272717c359071d15c62b887789c5b36ec3374e2b807601fa70ec48f0cee194c70e4dfd81fa37f2714c4ad061210fa713c25317e937e6199843e8e8b37e43a2474f8eee1d3a6cec4ab1b3915a628585688e8f1e942128747064d1d763ae84290f821ba409144b9894612e270ec44d1c39389632b866e9c4709dc3444e21824a1c843384e1f89320f841c44e1d8f7e1a2270dc7ad0cd53866254810702a9385e07b811c9c2b365409247878f0e0af2709c0f71b1138463d887449c1f365c08e428385063232706cdf102491bae37587b10e5e0ae2705c4211a1138262eb8d1e8f931f2c25387c90d29380625785d51c0135f62578d7c9c0f1ff43384e05880610fa701c6570ce11cee25882af0e75380615886a89a3f12c40668d1e88170fec2054dff9be60afa6fec63d15e1372e2548dca9bf70bfc1934df98f621e82365c00b0ed61b2a6fbc1070241342e03881248ebf12a414f8d0a8ea315bc37647358eee1d7a371c7350dc5049e3e58750823b049c211811c9beb0fb41c64df3824237c66ca872e882b0ff420a473d87fa1cf26f7c54b08a201d417f83c5064d37b63bc8deb8e660afa3d1c7a50f4537a61f383388ff712a43fd47bf8cde09de13b87be9bcf178c6904de5965e1cb26f1c2911885378631d8dc188aa37026efcdc70cdd34262538d08951f1134251848f0c762a3a6eec545064d376e1ac84889bb319dc6ebc63b15bd3756146827c9ba7175435f47758eea1ddc3da8da89b6736cc3374dd1889a343431e89609a83128c24786771a81373e390866e84ef1f043d6427584ea10f413b4da19b4219aa6e6c3fb0c7210326e5c1550f2a0af26e4c5e90d09371e2aa87ac9b8b18f43374dc38ca62c0a56fc4a3089a123c56f4d6187fa35826e0c1210e42343a6dfc03b01711b0e36182608e4b1f2c3924dbd8f5a19ba2edc5db1b711b0e36187249b7734fc3d547638f961d8c2154db98cbe198c2764db78cee0a446804db58c76343a6d9c2510241357e1fe8d5e9b6311b46994daf89560fc422d84c68e671cd43994dad8fa21d5e3d287569b5701cc0924da98c7619ba6a0c6951a8212e26d3c4511b4b151433844b588960f5c25a4da380e600d26d0c425064d367e33b8d329b3b12641f784c69b37112c1ec84b68dfb1cd437e4d99849e2fca6cbc7711b2b1ec43754d938b2e33ea6c8c49b1b111fee3fd81549b1f1f043df868a8deb1cac39887cb0eee1bd43ba815508c612e2680c29b1a0234da3c3c7870f91363614882b89ab3356437a4d8b8cfe19f42764d4d880219f431646fb8df6353415d441987fa127420c4d8987fa106220ac2e50829360e1fe84149b031ddc3ba408981e208e2043c4af05621754355400d810e003404446f18a4e141437845df8bb6177c2764d7d8baa1a926bdc5c70b9a13b2586c291161935663e5876c95e311241fd8af09aaf34346a8c2b90eea35363bb873095f32be43ae4d418eda34fe3e587c89a6f129c32e829b0d2934ce253865d053e1a52695c4630d11342634a8d018f921f2c39582b896630c241a64ad595aa1a22597c7c10f7d2cb622483fb092603f45784b298ebe1ddc3e28688961b1a2456a8d0c9607129c33b87810d2a1efc57cc7c10f992bc6206812115d31d743e086e895bf1a2425c8ad59a561efa567c0c301d12b1e317868895231ddc37d4a8f8972258633787fd8eea1ddc3da47fb85721e5637a87878f961caa3c0c6770d1105ee01c817a8efb116424f84168e7b127417284168a6f115409245358a6e14d421f473b8cca1a9a390c7b50ddf1ddc37746d38a261b4a38fc5050acd00d601a832b86562c6201ac0351606001c1208ade865700d4581800715be091c19545838b06026c0fa81e8806b00d4586418382ee060a389c57903bd1c2e21784311a6d077e04981de8db71dac39e464981d61bfa209c50d0c890cae0a18ad485f70c34011419185a2101c170403595f2001c56f803503522ba40d38267051100d601a82670e4100d60038adf02d206443dc86ff05f62c6436d817b006a00c456a814b158d0bee0038adf02d20a3c1278b330c4a0bec59784fd02f634fc01c8b290a26104c32442fb82ee189438f800715be05a45478a910a1a0bec0bd8d3f0a0613dc6808b29165a09ac16a804b08260cac17c42fb8a1a001c56f8025007200d40188b2915aa2b1c16a841305f506465748af90e421c4c385800715be05a412b8191031e132c290800500ae2cc456781df04262bc2390c1770472001c56f80f115aa05dc11d862504a62cca0c8c00715be05a412b826715d206a40c8471f84d203cc11e471b8a0e35fa38ac459087d1bc62ff85688db7001c56f84ef0a023602369c4130c991b4613382848d9b012c69946c98f521e1a362c31506ca35b2361c7cb0f551b0638b870f1a89187e360800a8b670b5417dc38705f513fe16884ff080e0b8a2b8c125099b1b4c378423389060e3a0f0c7210f521c5a0c4c1710a1606220eec51103b705c40c4418585aa0bea033c57502da076a003c067000d060e0788d5483031b443ca40eb8f721c2a033c16b15d2019c0de8b0c80cf) (ReplayFast.packedGroup 6 0x348a79fc1090c822bc279ec281059d3cee007808080171cfc0054f39813e008a79bc0cd07693cd61f485d70c313cce3328f1e9e6317543544f2f88e6131a796cdb10ed93cae13087250dcd3ca61f183b09e4f01040c24f2585b21222686c9611a193c8e24786530eeb1dd425c4f218d623c7e2ea86aa9e27123c1ec8f129e3b1d940054f1b8f961ff46864f1985b60e2a78bc48b096d3c5621e815e9e2701cc04e4e8580e615147424f118c763c122b0c6530cdd156e2ad856109d93c3e3fe8e40936718ec4d94f0d80e20272785c56105ce0d12057c00f015d3c260388eeb0f6a3c1e3778124815f12840578d649e0b19dc32986850cd617a43494f038cea178c3564ed381863b4c1ce4f018186054a77fc2a71b161a9a77ec2a5059d3bee083809c9c6301c471845dd8e7e1c222ecc5dd0bb213b277cc50f05ed3bde0618e6e8e9f1d3c3e94ef585b60e4276dcedb02a53bce1ae83909de3360425c4eef8c461912776c30907593bae2a386729d6b165c75a83749dd312141c742f985f2143c1c74ee782be3b9606280c90045398e1f183591cc53b8e17f84a49b4301d42a58da09dc3002c32a8651075535666ac84b69cd738443b38e6a9dbf145c0c24edd8eae1dca76dc42707353b662f183ac9daf16ec76ac39f073a109c769c46b02a53b4669f81271d9f19dc2dd8693084a0e7a766c05f03a53b2e2a887830e8216f2764c43907691b2e6ef840c899f1b2c29e84ce9d8f011c17b4ec586b2175c1d64ec38f2e0762760c5d50d593afe08380c3023e3af66ca8e7a9d77178c6984eb99c220c9a6bcc0fd1af23aa275bc3791d6b11a43424ea9892603f47544eb39c2a39ea758c4530c5e107416d8e779cee0c92757c48307213ab60cf86670a713aae02080809d5319042064ea78cca0abc3564ea580b6020274cc6770ca63a62751c107094b030c2524ea18eae1be274fc0fd15e139262278e489d3b048474dc4290cdd3a662dd86929d2f010401d838c95d32ba408e4e9586b613b2749c4690d253a4623686949b63350c69f875f9b621d7a747c63d01fa37023c7c4570f1d1726276835f86be17241d647698ae613c42a8859b0ed21e12746c75707393a2e33b8e898ca61a4a743c7670cdd34ce6998dbb1c811b3e1fd834d06920bf416d86cf0aaa1022742ce710e42380a741c03d01013a0623686849cff00ec1c54e7d8bc60ec2739c0af1ce539ee37b8755094939e673887211c81399614f8e651a6539de21381249c2718bc70943a98b0a0ea41b14e4981fa392273ac3531a5203441cd4e7386ba0e2a738c109024939be17f839a8de71bcc3c24e6d80820bd2735c6391cd315146d04e678c72191c678477f82321dfa732c7d315220562731c5d7076134b669684089cc3350c0a9440b881615543b784b89cbf0e8c2444d118a0e344472ec4dd0c89377617f8ddc822304440114e5b8ca6396633b86949caf165c2fd4e55889e12f2729c51305ed39466e384088c9b0d641d646478c9a13543234e4f889218e42498dbd881a2bc42aa84291b790c6632b844907f618e42498e410f561eb43b1855506321022726c3530735392e235839a9c93122c31c84b71a5a1032723c11101e938ce36584ce9c4f19943534d9b8a120bda6bccae9023d35262da8d31832e08923dcc19d1a910c8e3b383230f720b6c317841c961b065c0eb47cb8c7239023d8c7b102491f060268d308f6336543d847bb8ffa12f23dcc5450ce51ec63b884bc8f5f350c3b684bc864738443b385450646109433847a986a60e623d2c04b05ed1e762c7838e8f37065c13a46c78d8e1b623cbc03d0082105a3c7c497098d1e2e2c786848eff044c01144a5894a38ca37ac48f1619128e25186f48ef7094471347778946366a0bdc50302f5077e0b581de8cd306bc334476b82da35e20abc4a902ad063e0b5818e897b128c25e423582de08d20c9c16b0325078e0b681e285bf0b4416f42e185a20b82171c2d105c50e6e252839a881b0fec206440987f6102225dc4a309751a56253869482a712a40a941598952056234bc4a70d2d1a4e25386928d37129c34d43a1894a0e821cfc4a5073d0e662528398873b12941ce47498eee1d22363c7a90d8d1bce3dd86f28e731eec39c47018f761c023b4c7bb0f1d1b863d286e088571ec421547678f621eba3a5c7c10e951c8e3e0872288df1f2c23747298e521e723b2c7290f151cfe394873e860f1dac18346d58ed61b52372c79b0dc9187e3dc861e8e831ee43cb44cf8efe133a379c77b099d11be3b4846e88571d9c21546cf8eca10aa183c741060d04be379812e80171b3c00546c78d8e002a0cac16b032912d625184b49c8b141c322415589520552721c44f096f128c25b441588b2127420a4699894e1a62720c6571a1d38261f38e08811305dc044477d87fa1df227fc03709fd1c4e0b687129aab05dc6aa4d27895a349a68cc1771a310bce16a82f285f30b5417c462d880218b207ac40301e9061e0b88186834b05cc0d244c78956131a20ec3fd0839105e1fe841688370ff420d436385b20d8a17ac2d505e90bde16a82f6875f12b41d7431385ae0c4a0f4c17503d10ec625683b0875b12b41d643b3895a0eca1dac4ad07691ab625786ac8d4b12bc35246a9895e1aa211fc177047d08f60bb823c847305dc11c423b82ee08ea353c4af0d4d))) (q (ReplayFast.packedGroup 6 0x33542628cc4a03731242628c508ce311543384e2188aa388280cc2770d09405e2ac855f1b1540562ea82ad04493dbe0cb877f03ca087200ec01d08063dba809c4d909c215947cc4feb980231447f58ca8a023327c657837316e1403e26984db0ad5403602d900b8076020a11ec13302ee08f42738d2e9b8b111c6e2466d8cda10843394e518bae3bb2581c653092a18ec1488b029a4f1244223854505ba394433940c7818e349a804c653053a2c0a19cc5d70671401e148863b0f7d401624a82dd1bbd3d5622a80fd1ea93e363298f8c965b19045964f69813e3da26bcc4491af1400e22a8d0a9cf3115473c4eeb88aa3baa1d4c473075139960878e648deb190437a4fdb85363f6a7d8c03d00fd238646e88e09c0711547014fab8a4e3ec2754c4991f5539ce2508e7282f71124754416982d205ea346c4570d1940062dd8f930d2d3ffe37d81569ffb1ac41674ffb8cc6197c6c58d7b0d511c561fe87149ff30ff424f8ff789120ea605083a88f7f194c3df878095d70b5427384d7093e2baa594c64116513fd659786848e9f0ef43a74e1f965e1e025f3c2d505b2387a5f1c457092e360a575c6451b052b66340848890a7214c437466995b22f9c3348be3036a2baa7f9c42902a9305e098848897cf2b6457d8be70356305a7f8c49f082d3fbe08b827c9bf7210416e88448e8b0f0c6fd87450bf9395e1ea8e568d1b125c20b46878d0e11843464fed8a0e15aa2d9c0470a1e16ca2e8c3cf1461172e2e885cb09d909ee0cb827a9f5f01147d74feb836e257a7f2c1c71fc91c7e305871e9fd30d040414fe780be016c1104fdd895e12c47ee8fe71fb627d27f3cfdd1375019e27d80669fcb14b402f81a49fc715d40f14e21820e38827f0c5730b353f762588fdd1fbf0a7414d88fa9fbb12bc4e584af09620a6448d4fdb853e242a7ecc0551f9531c62ba8c709faf024c0f1419580aa06527eac57903c53f4e2f785190aa13f4602b8fca9f9f0a744ba4fcd80ae064a7e5c52103253f262d084ec9f8f015c28f81929e2f110c78b4fc58eca1c4212fc05b019d097612f842904b93f0e0158cfe80d301a403283ae9a9f13f47e08d4f0b352bc628c84f715e23f060188cfe9f7f0cdc6b644c98992132c2cd4c71811e078a5decc71177a09345f64c71848609045d447af81860f243d7815697f30bfc1e0839a97932f245fc824718e13ef62be85aa9f77173c18783ac9f73112c25e4fb7894202dc0a7433b8082142419d82f697bf151c2a2897a95cb194c6dd4adb8f461dca56ccadb036e06c40dd8ad895b72b6c0dc81ad15c92b6e5ef8ada9f6b0c5416f4fb3807a02127d8c5ff0e3d214e438854510a53ebe28881869f5b1b8c3bc4fab87c2131a7d4c94b05113e9e06980e11ab2054a7d2c24917b92f7e0d98bde9c0f11342a38e0709713e8e63a8bbd04a62fb27d0c63b116d3e7e1ce845f096d39c624683d1096d147622783d900e612f4183cd971ce10b4e169851d060e1e242a84f9d9f360fca005c00b05c13e6e30d83a50c251bce37985509f3305cc0b881d49f2f012420e4f4d8092013420b4f2d893e360a709cf2d097136963b38d951c251eee22683d70f76369239ec459082a1cf431780f71e99119637c87570dee12a406182ff085611941cd4f9588aa0482742c4551d09384e22a8e131c813e4e23483989c27384c090474f86a616ec1bc874f0d253d3632b8f4c9f23035c5cf4f8f8c8a144c20b4f8d8cee36ee3378dbb0d253e2e2ea86ab0d5210c43318475082e36242898d8a9f130fdc7c283f49f0f0ecc1d8843b090a057a7c2c4590e793e0e2c083629f0303d40114f7f8086011c20b4f599b721aaa71dc0451eb137466c585db8d4e176c35447c18f8207526dec44f09712e1663180dd17092bc62a887650e11252e578894b02ca237471d8dd10c7a122c07e8dbc9ba3252c71d8af105023744723c657114538ee0b28af111ba252c1408e3a9b6712e43b887671b2a36ca71dc63b091e12e43b887670cde195c4e14af1943e252c1408641116e03f471d89c892970594140894b11c6058454080fd15e117762ee82de826f04dc7234f7d8cde09dc346494b82ca22cc0b282811efa252c31e8f7f1659252e0b0894a9eff04240b089049efb05940838a1b0c7a2cb27bdc96109713de61d283f49eef0eec7bac35307393dce3178dc0920f120c35441158212241a088c1150221377e31c8dde9ee317543094ddf9bbe10227a8c0fd1ea13dbe099836309113db609982389ed736547384ebf85fe3afa594cb2908193da60f482131ecf19fc3564f6599e231f41248c0a9ec714546b94f61801e007408248dd889a23727afc04b03093afe0398ebe9ebb043c084888891bb111c22a88dc8a570cf4197843e8a5314ac294843e91c323842278a809eb70f7c1c54f4f82da05ea6cccf4f1eb6366463d4f5b848a09246034f4f981e3d3c66c4f598a2207ec6b94e3b821238ea7abc10902413d5631e84910d9538b633b863b1a651a5631d86771c5a1a527a9c66f0ffa12da79fc4550ece3654338842902413c3e22a8f0e95e3124c3208f3f15e2241e08389069ea3124c79f4f4f848232027a6c1091b813d2e0398a029e930c241f3834c9e8f0f7425d44a38532043c25182b89e1f123c31d8f0f09713d1617681030ef93c9e79383449e8706042cd4f41819a) (q (ReplayFast.packedGroup 6 0x19126cfc0c307352f767c5841292c3188c34084d31ddd1c7e02d807e885b05942168961056a05441b287750b2e367c38f82cd12960b24162863b19f616bc66c8bdd051209341218c0f190207bc28882671f7a087a38fcd9f1d9a367c15a81510eea10b44b0836505960b1c38f85970c7632b238fcf8b0e3e1ad27c7cf8b13131994447c197022709d413e8113047d1c7e31d8bcd1916090c63a823b047e1994089827d0346065c38f8ca70a8e223c07e89889b3f191c216c165085934f60838f0097b719dc515442d856a05443ba85971f1e367c1b28961085a3354633859717b60d941218c7f1a7a18ec67d4d3d9afe144c283877d19e60fe42fc8cec8b031994355442d893e0ff47c590190b5619142c0857f1abe358420e842d1ada122469e8d989f1f0b344b086b51b3e0ad40a88775058e0d947c78597190e2f2c31d8243049a32b46398bfd208318948244f8f893e40642d5867f1f1d4066286850f08393e3e7c586451f7a357c21886ac9f17135427185aa9b3f0ad40a887750b2e25841b282930b5e0b2c1648cae92c30ad40a885e7013b059404e877512c224521a6c30d0699258643d80f7091a414a3bac77512c2367a6f0c5111ae5341608786571bc11dd604e8d9f0eea34144514775a08602743ba8d9e9ef740643374f55813602e23bacd0520ce194c226848d0ee9341622680f71a0a1dc46ca8df69b3f22cc04e8d9f20853d2e28a81da9b3f041c07b8d9f0d620aa478f864f1bc1367e08380f7144e194c6f046958dde37da04ec09d122a1a5404e8d9f20853d2624f8f219ac2410277fc50d0c853b3631d8cb29b3f22cc32b8f550c76286c72087ab1a7e367c51386b1055220944148f8a8d2b027434a89149ceb127c2444695813a22cc04e90430d2a2712724c4ad06121c5234ac69520aa041c22a8a270ca627f40398e3f8c76373c0924da1893e35067c78d5e8d2b041c22a88290c7637f450d8d610efa0bac73a8645144e350431286530d2a25bc14b82810f35350622a8a271c7e400a04ec09d12c31134246863b09721dc43b3865720bd23be30985d707e50f3624684b8813b027443d809d208623bc47d844d091a18ec82a896112360f343298f5292c3113449b8d050c762582686c2010171027682188ef013a18ec451844d091a0d9445583cd096e1db43b787711a7e2cbc3b38e111b422264446829305023ff445c86531a8219dc33582970d0a1a4c29d858f0b6a065c5868615044a074c01f808101960fca480cecd03b10276821809d11de113468287711b2a041c09287670c7619bc32786531e960a9c790409d91de041c24683d3013a01cc4de48ef9a1a21ec68689011c9235843be82d505d639d4317844d091a3dec226848d07a634143b887670cde19b4214853b1e1a027482b88ee92c3194c4b04e759dfe1912724d0550c76113424684b91bfa1dc44a889038ece1582480c44d091a0f4c6828e490eda1dbc3b88903024e1d2c3b38d9508b235843be862f05b619bc3368429084a14ec092806b1e9239d44804d0d891a416c68684591ac21df416a82eb20ba18bc3228eff089a12e43b887670ac222e282ecd050ee236543b3876d024e350c083862f089a191477f905d024a19bc336806b084a14ec1e98ea31e92286282ed05d1a093bfe33084e909ba1ac477f4d0da0b64184686433987ce0ce2686c8b11a1a419e82a88b8a0cb158c5865061a0c2416a831c53b1619418631d8d0520aa41741e98e491441417e226866ea0bb1dc43b3905ca0b7416c4518d6108b2417a7fdcffb1e3d417e3178107091a113425c87711b2a1d9c3b681271a860f4c092866f0cda01ac212853b1e923a8c4e0505ba0b6228a82ec44d0ac1416e246844d097218ec3b887670ede155422685610c8e3ea40bd8cb30d62278a7fec2a71ff941662cf84ec872710c41c94ecd9d9a020282bc06b1619415615386b11e65343631c8d0c9ca30f9c7285043a08605844f850538c76414622684b90ee21d9c6ca8e9c9a1b194c2268d0ca09f1dc43b38e24a087410c4f84f5f8a1e3d7a825c05f010534b61e682dd1a5a12da821d043122d3dee3298f7aa09314543225043a086288a7b3cfbd1ece16aa821d043089a125425c87711b2a412482588b4a08f12242c29046a09703dc6fb5049916a125422684b920961dc43b390490c7619bc3298a2aa09b18ec2b0504b85262682824c107092a113425c87711b2a41148248281200625c2824c49f07fa199415384af020e125422684b90ee236543b3876d024e350c416882b0c760f4c801866f0cda04944b884250a7601ac03989a10f723a8c0ec81d713fe28540bf817d033e11646b28d8b1c5202643bf50478bc60d8a4bec07312f941166fe8a1ca087125422684b90ee21d9c4e38da98cae36a2820cd6d08392c361408b0ca07f37dc6cb8dbca07b0a644e54fdf9fbe246a81dc29105721fec396846d20732cbc81bc2910c761a226fecf55085237f2598c45b07ca2cc281ac4c5191d379e05d80c31bce2852819c22712bd40c61a980c302a63a841cd5029a052319a817cde5057d40b6083829d0f92396c3e787d31b2a2a4429b80d702b140ae14e87fb08da3422814c4c518bd409e11f827e9bfb12446fe50258202040c01147c98ca60a7415e8dcb0e5611b43e450238c7640862cb8686a03f31642628c52a03b) (ReplayFast.packedGroup 6 0x40be148863b05721cbc3b38e9b2076118c3fd4e9b88463a6a815c425094940a62eb8612a013065c1464e4d877639327fac44d09453e3e17f8dcc9ef70a7c4dd449185ba124277bc3531ded3cce14890228923111c24884089d432d7457f80d11725373606183531d410bae0f68f54813b02741758dcc9e4f065c0ea4eb788b60f942634ea182b23a8477b47538cca0ab43a947598a8e19b2175c63b018e3c9c17587589d0f162c1b147a1845a0afa175c0c71e4e125424d82eb101a1e823cac79502b11d663ac88b48f430a4480488b88ce70a7472d42eb9e4e031c33988ab0c76031c4578451092a030c75b875505d610a474346739e4e031c24d86730eb223243858f33119919ce7938f7b0c7608b41e785970a8a17f43d0876708a219ca7bdc0c7116a126c3858f3311713dd614886869e670a745814f27818e22a2781c639088e3dea77bc3bf07353ade1e783531ded364622b8d909d67116c18483e5068d0bee16b82fa9cc31d2c5978eb69c53115c7bf86cc8f7f12543df4de78ca640aa6ccc3e50612116c7938b309a431cbc15e47ad8cca0ab435646e78cca0ab478f4375815a1dfa130c9bd0e42271a063c3750936031c3738261101a41143acc22d05221d62130c1070dce125431d8d9904c237f414b89c313f6199439090450ea71abc78f46e7892a11548038dfd1441031e1ba849b07fa115c57586e71e8a031c40687530522348424a8d99052e098431d810708aa271c50a8de70cca0d4c1df82eb1eea0e6c2da84250d5a19bc33a90390f591d4e14882610ea634861168759a05e408a3a9c49b101a20ac6dd89c6818f1b9c1ba902d0c76031c35b8a2b0f1e165c1ea83e51cc22862063c3750dce40b424a8d99207a18ec41c8107018e286406183bf1cc2163c1758f750b6a416c1468975044e406a175c7530eb22cbc37e903708da054a063cf4508ae2bac18485d7018e34843bf80cb15c24094330868d1ac20bac32246e788ae0dd424d83651c523acc7c786e70b2e0f5411690288dcf125408389ff1b32098403983cf052e271c29b86650dce1ba46a18127165e3b8c81b8f0314293ace1ba8e29092a1abc7598d9904c20a5c79989bc9d67041c03985370dd22cbc6cc90370baa0a5c33a86a89c531254083902d140618ec1488073079e14dc37386e9099a350c0938b2f0f6e3b8c81b86870cda28642c7853b1c521c845ed4e2987d238862eb86148e8f38843a386ec8e171abc2e983e90e16131a6ddc665093612ac714830907ca04643bf84c71a5e0d84244869f075920363578dae86eb0dd46fe89ec86eb36ec24d8eb306ea165c4f8437589363acc22b8aeb092a041c22a863b13e20f5439089e71cc227ac4068f7b1b8219bc23480f70f5a1a343a582db06e9203624d845707ca131c1848f45101a0ff4255864f0cae2b844dd81190efe34bc1b08eed0d3e1222730c495020e11540618ff5084a3dec337846d1cc21eaa7fac0c306a61254818839b08da3fd43a9472188aa01cc2a281250e4219b2759c4550d5e1e3c6d783b707d2041c4f389eb00e6030c17f8eb29b77041c22a8eeb0c76414c2c7859713ea194c6dd866f0b6a1ed43778125200601cc4b289e713e2416e1f885630c29414e775849508aa3dec32989f49f1f2f746c18d5f00963be2594c0fd16513cae33282ad0d553bae33b89f49dbf14142b244cf8a82133a6aac4751aa93b3631c86889b1f1cb42368d8e9cbf12140a746c38d4e374c35642618532041c09082b90cae041c1308251048a3cac7ca42618cae041c72086c320a5048632b84550e561cbc39287671b2a0984720824b024104d609a84889cbb27bc14e8a2689b3136427486449b9f19942ea81970d5a19f40894d55890e053a0cec017033a04646aa827e9b9b02740a881669b8f01147a54d9b89a239726ccc107207510b63bf842c9a0b322c1268bfe977b2ef45fa8c6d048e2f12650c4d709ce191229ac5350349326626b84df0acd31fe268905a95b3139c27282d915b12aae26b84df0ac91b2e22386ca8d87090c3614a9f84fa09d4330823e952b2a7c54a8247155530360268ede85eb0bd41798d6d008214240ec4bfd989e093c5f244d389a613543404b6b81e208fa091c4551b9e048a366c4571b22394c346412388aa041c091442d861a1c521b6c17102ea07fa19ac24117fd0b1e513829f1389068619a8d9a813b18ec04e4183834209fa04ec165030610b404e80f7092a0db40c1809d0b2e252c3238cad085a02740c186471296179c5b586b5058e0d942f380f71f1e1b325b5c94b1d990db646e8a1b116625bc6e68dc71dd5060e0b2842d0202040c04e859706ca0db45b58bfd0286179c0c185e719f63e2c11f81dd1b31060e5ee8f4b0306335463f824118192ff607b82810d992dae166836c8d9b271468288b286db02742cb85e706ca0db4208ccaf17ba32ca1b6c42d013a179c35a814102720b1c257849f07fa165c2f3836506da32b420884591b060bac6c344118bce0d941fc905c86db127c1fe84050b2e179c1b286cd17ba104464c8b6b189a2bac1b68ca107f20fd418a8e5f17fa08ac8304e5fa08612bc0b885151b723bbc72f86aca0cf19f424450618072140c170905f8db61c1c0b4505d87aa328a82dc4db0b5504160248104a0af188c340409d856a054404e5053820e3702821c4d309c6)))) (q (q (ReplayFast.packedGroup 6 0x197c33a83df059e0a3c6eb43df9f5240fc07b8da0860b4154054c0a9060a0f7c47384118ca62a3a1efc4b3056a054418287750152113482e87710ece4134226848f020e29dc852863b20a20e6c54380f71f0a29aa1ebc35907be42b21cdc3d900e61ec2182c0a9060a123c22683dd097a1dc43b3876f165e1db469f8f1111710c8e0618ed6860b02a4226848f20ba1db43b787711a7e2cbc3b383051e1e18ec78289ca860b123c05484b30d6a0f740838f0d089a41743b887670ede2cbc2aa876d1a7e18ec0bd8f050646127c247844d20ba1dc43b3876d1a7e1dbc5978f0507ba041c78684b30d6a25d41828281141e165c20843238c8e262c1408cb2816b02d437d43059a0e1dc46ca844d054237dc07b8f8514050c0e7c2841501ee3dca150c44d0a8a42841eb87711e7e0c8a130d0a512da2c34336410d85b63ad2085c0c31da903ee226905d0ee21d9c6d440a985420e54130868f09660c0c07d844d07ba12f43b987a30ee21d9c3b78b2f115a12343ec87d7056a12cc2cb863b211a1a1405380a908da19ec33c810b1f4e17f472b853d0a82352c3cc85c4821710a4086810b099e19aa07dc4b304c20c0c07d82a086070ad40a8830281f7041c226905d0ee236548018767056a12cc07d80bb0c763904182908d01a20492182c9bf12d20a9c75d40fb87ba041c226905d0ee236543b3876f165e1db46a1848f02a611b4096812b0c761a142cb85910b2a205c4098e9d024a3d4c07d806d1dc10a8613082b50966054415083038eea282a150c44d07ba12f43b78b2f0e961db40938d430d1e0ad4247839b0fae1f6445688af0b2e3b6c1a982a1094a3b4c236812d02560de418283030b6e1a1405486310c6e38ca1cdc48f089a0f7425e87711c221d9c3b78b2f09660fd41cd863b06ae27dc4fc85971d023b6a1cdc44d07ba12f43b88d95020e400c24782a90ece1dbc597876d024e350c15a84b30736030c502896b0b2e18ec7208685211a2704236899b1f4e19940cb828118be344c7b3439b820e054c236863b0d0a165c5028ea31da610946e4435780e639a2130c55b06ae178c3e58261115615141cd88a30cae1eea1cdc8ab0552199435582cd07362234006856d045601d457d42618ab60d5c2f187cb089a0f7425e87711b2a041c80187670c76390409282610e4219b4035906312cd0e6e15487ad0cfa26221abc68f056a0d5c083844d07ba12f43b88d951c221d9c3b78b2f0eda049c6a184a1091e0e6c23489f900e61514735811f064e284407b84251d6219aa234c44d07ba12f43b88d95020e400c3b68d43024e1dbc5978767091e0e6c4b5881d10360aa42348e411382065c140907d0b7202ec4cd8f6f00fa05f40e845b9820e11340a9812908da2b7c147899b1f6e03dc74e44698c5e18e420a8a108737041c0618ea31da6054c212846d0c7637221abc44d07ba12f43b887670ede2cbc3b681271a861f5c3ec88af091e030c15081531dc61294769846d115610946e4862f0c72105445842a18186123c22683dd097a1dc43b3876f165e1db409384270852043c1cd839f08d611a41ab85b90f5e372415086310c6e352c3934517894202dc2d482070a2e0e42586c53b161a01ac0924dc99b9219aa2adc55b07920f6450a89ff1ed3178c3e5455b889a12f43b88d950ab622d408388b5200625c422682a90bc61f2c4ff851d00e6271c08f8665032e1eb407b86ab044a087c24382cb1f6e3da23e5c35907be3bb22adc44d097a1dc46ca876d024e350c3e58665054e20b441588b5142a041c8018ea31dc63b4c4b882fd13fe16d414086ad0cfe19f42ad8ead1b1619940cb82251a2642c67b4821e8f971dc43b388b5138e1f2c28e8a1d0e7a27fa79ec2a51e793b6e1e4848d096e1db46a181271db542be33282a70d553b6e1a980c31db542b625082e51f0a05041c54e4382a63b4c23181270eda390a7cfc6f91a861d5c3b68f9e881b1284204840d05b603dc72fce5f071542ae24187aca15306342da8220a14f0c3c21f50a5891603f431e9050a147065c0e850a187ae12f2778c7290e21394e20b8e531b11260e04e89828e633bc4398509f82ee05cc13f503d853a40f284ec29d1405426e3178d90a13306bc7ec41838232060a84bd0251ac142560248f4aa1270bfc1dc8324a12301940d2508f8a1e14346c14f198cee11ba39acd810e6a12dc20483b71e314236247844d02a21dd42cb83d1096e39843b74d17820e345c0a94b2989262ca2723c63b1c8e19ba81fc48f207d349e31c8d269d6b125475a500588a24012845c6391c4942263e1868685f30be41c550878c5e14ec3364dcb8532043c6e55015832e4052361c665055a1b0a842c2ef0839420e33a903a9e7f03dc79f42bb845a0aea840cdf1057d1bee17887970df53dfe17687971efe1bee7a6804e82ab1bec0aa470b8e16174c1f4847308ea0eb421c86a4a0ff177c3d6507d832e1994156827ca0f7113482e50798a9619b283bc435091141d61728348a0e70b947c28e7308591e763ce8686a0e30bbc5f1442d9e8a10b4812506f8c8e41a624184751dde0bbc834506d852a41ae2d380b7071d41a6286838888bf11a422f9036a0bb123c25c50538e521c22822c48f1ea711347a9503b8baa1eb23acc72f0ece19b2114c759045237ae6f587b6a07303f472741838cca060a818c1071659) (q (ReplayFast.packedGroup 6 0xed421d815e9b87124c31c8dc29bf7065c80a85d5216137e670784b88d9718f436543978c760e5a6f7c299139137b62ba808f015635bc0f14de1880208fa69acd351bdd376e04e8a589b6718ec6d9469f8c7619044a74099895e1a7c04c85850911375e6fd883c9abb35740554dc98c7619045274db38c8221b2682c63b0c822a125f6c4af0d3e411a2c2c58507460d8a3bdc6531b891dde3bb877b1a09093e1278bec848b091419a4bf597ea0924636410b8796042a63cc02b032a192467f4bf189fa3f023d4c5bb079619dc72b879f0d27049c69f87a9084a1a4a5f7c299205d2f960e3808297a710847484bc185562f925dfc6531a112eb678a86ac8b47168c27646c1892e1e5c36641df8d82077a5d5d019083a36241c384591d8d2e9e2ba8fd684870d0c6fc4241848631e45df824f04822f02121cba7048630141258bee8487090c1288bf0974f2e9c5d5824517592efe63c8bbf04922f4a63cc253049a091c63c4dad8bda3f822f5c5eb1fc136ae1398fe49b3f0d0c0064d738e221c646acc193000a078a689c117073e31ee243815e98eb0ac42f180cd1f0d317e22d84c697f7114c6d54be5822e03345e2c13102bd2ba607e8ae902f50b06160828697532f3c1238c7697232e445d48baf04862fca5d4c24d04822f0a5c8cc0717aa091c63d4b0d963e0c7c6604afb8a263b1a563c5ef0bea33e2547c18b03b6142c1a54a878c764112073cfad01cd294e5638d909463189411d442789420d641f1906a8847108c21383268b1311647bf41e98b1207a219acc75066a322a2e2c4b1026217121cec1271a7e0e724f1c03f031126260db8fc092cf017c0df808492032f945fd81b117c11a6e5d4824b17fd192e1fe84010c950e7e33286ac873b0e7c1ce84251d250e86282856a82b305640ab8427085211ac23683a11b5a1a6a40dc31f05bd1eee0f78de08b23164451883db14a51dde5e28bcd049e2ea2345c22d1bda3d1a2cac2910b29042e0938d430215107e37c8f9f0eae107c1cf46858186350c0938813052e1aac2da8ed48c633ea4143458da07a3f7a1d4c48507511196154898887af1154784439788aa3a7218cc10906310e3e1e28464869f0f1477142c3889e047c054848f071e0b0c7b48a17069e0f246ac434f906a20c42278107095e12842598a1701860f240a98159096e04a414b876d024e3a8c76982fd0b6a1aa4355847f090610c421e86650cc60d3c4e48e3112e63c2c1f6863113450b0e054848f071e047c0a884b302ce1ac41618a29072e3da450b43978ede15543b681271a860f740838ea31da60e5c1eb84db82f6287a1ebcf8501ee2a1a1c7c44f0152280458689670eed0c8e76486aa85e30d6c2c642c9891e113c3b88d950ede2cbc342868b04a237da161c8b71a0e28a208fc0a9023e123c45b8279943e36f43b7855502f5047e054811f071e285c1eb8a8f07fa12cc35a815102ce128419182c90526050c09e82c3060a134c7778419083a10c421982f104f2278c315868109b615944808fea864702a408f838f142e0f5c500844b096605440b38323020e0e6a1c7c0c307921eec3b68a2d1da228a208fc0a910360d6408f8e51116e2c3450f81071af1047e40d83d7015228041ec80a910360f5c3dd87711b2a0e3c57d80f7116e2c34083844f023d2bee1f19069083210bc762438f87fa0d641f184a1060a04ec1c785a71345206e0a884b302ce02a457d8a170792206c3dd4b438c82287a40dc8b7089e259c40d806b161a41944b94b0d940201cc45b4afb81522a3e45b87b193921ec45164a8787921eec3b681271b3e107c81f88b692d30bbc777475f8b4e0e4234cc3d91f7115266a18d3f0d2e1a642368ff2864702a447283dd11d212cc35a89690eda350c0938d3f06461d7c46c88a707ae3cf446588930ada003403a8549166d03c6078810494d7066c0eb49e39ec642146b949db85b20b541c849d78cee1a2a4e5cb4301ba2e424cdc699084a40024c5c44f094526263588f3092d7113c81f49698f760f744724967820e15c240dc0c307921db46a181071036118c0a9481b820e3c3240bc0c31cc9204e0938d43018605640ab84271c951f6608381588faf113c82e47bb891e12ea3d8c48f089e384a3d7c4ad06b20f8c83b864c8abb1994156909f20fd155e2ae85568f3301141754775886609fa37dc675206d155e2ab84ec821b18bc086466b85320af2318c4a1016e16a41c7839105ce0fda2e2c3ff1e4916e62d3838e8b6f193c8394595853a0ae22c8c3d907ba28ca2adc359076115060838f948a7b08b41ee8ded0979133e1488cd88153054425980a902cd12961ac83e3071d0f7e08383de882336543b8905c87bf194c226848f0c7636cc70e43458ac60d12054c4110151040608081030efe2a7a1a4c3591e510986226905d0ee21d9c84540a98152098445c4305895a376a130c305089a41743b887671c8d02a61ef84b3056a054405485e70eea09841a48f0f13b50d26083844d20ba1dc478790a50c761d9c6ca839b0692278c17289d684c30f7c25982b502a202a42f3877504c2283a234cc5101ba2dc2130c3df089a041c130846901ee3e141cd8a0288d3113481f4261820e113482e87711b2a400c3b3863b04c10d26226839b024a19b44eb806b0a760fb41a443df860a02a4358844d0baa0aa478f86a90862) (ReplayFast.packedGroup 6 0x3b0a712cf4d1c4a3d2c7904f3189320c1256cd05f05c507764808ad9007e077263bc045031130fe0bb817104812ede5db8c4f049630fa600cc0118ed3b1626a8ec4980330041248cb29e5b172c10f4c3385ae0b641d6839a858f0b1c48a45cb8bae0e6c2e544e989d2198461980229e5308dc13f4c33846e18b2618c4dd0cce409a5d9cbb31866092c6184ba997523002294c5290ad53c966598bcf979e094c600498581c6035c4e540e787ba039c683497d8cfa1884356489187ba0f4c4c246a392fa22421dac4830d460ed2779c49d1de5388e24986770ca618e47118dc49e2b37bc48c4c85990a312c15b8c909e233fdc0af4ee7822e0aac77347a597c61e946c84e7788a638446ca8e769ba317a47f048e389f600cc16f47698bd21da20dcc4f7037233fa470c39b1ba2179246ec8e111ba110c22488e28bbf19f433f85df1eb13c3e3bb8b6b04893c260b98175043d3c163238cd89e031ac47b8488f8502223a6c1c28120f9142684786130a12141c6c141a389da068c0894ef988ae35024f0c63b0c822782776c21918493b8e02481889bc3100c6f04e599fe63962770c5ed0ae60dcc2cd4edb83623f1a394c5211ad11c662bc8fd50bde146438c87290b793b3e6ae84fe9d7f00fc0e4807e9d331b6c3c9878909921542746c049029d3a260e581889d0f13dc0d6851f0aa139d63038f78936719044d94e43828a080a714c5211fa23bc42df4e259ada42546c14af186422bc25fac50d0c9529861ec83dd14c1297e1fe8e7485f3128417c433587aa0f7452f424f895a10d41d38488848b09145fa8334848b09141274c798a4231e26bbcd770ed5383e2bc8fd91aee078a6fcc31b0bb9377e74d8536892318e424840af892602ba2eec0390bb912fe22984be8d83115c360469b891a1a6a00fc021003d0b8e28182e29b9f099411d4d9f839e367a4b3c03f12cd36ee3108e4483070ab40c143a988fa0ea20fdc1fb1f5d028e0518e8697cf2f9c1cd435788a20d5a39ac4430e69307622d8dba982b0ab46e740af888e377a00fc01f015d2f8624b8e28975f0a747bd42e380720b8a5d6c1a304f90616250849f0309177628185dd02d12e8627e8cfe95eb091c1258c0e816b127405a4ad995b22b9c60a81bb18392b6656c81af03622c3a56ccaf50366312a480cba115b224025d0cecf17c12b660d481ad189520767d28bae900313f47e14437886e12223f2c9230c7224a23edc5e31c1d1d5615885e3019a0c8c707869d175912fe1e28ebe88370a74817439b88360e6c0a88835103a008400d80cf097e02a441444bf82a21f6c75e8811068a20b41e584c5097e390c5d0441b88360e6c41a881d105202743ed88191a363af4408441b906a02a41cdc39b083620a21ffc3ff15b1106e0b187e487871d543e783c28783195c084876287371f9441a844d103a0b5416b87db073637e4035848f09721dc41e0862f1002208422c834b083614ec79f48018fb6429441a43c1906a113424784b90ee21d9c25882d71c4a343c400864f022e1c541e04df9891e113416a8df901ee1df41e0d0a510410e6e3ed881107823ee43b88d951c221d9c17f844d00e60e6c192811d1d36101c410849f1c2d390e16a82d909ca135c1c4838b1c3702dc2d64ba189ae13942d588190fca20b40618597174103a603880e8883f041c06183c9083e390a432c63910c937ee31c88669a5b11647964b298c722ca21a2c2d500260b5c00d845b068a0fc469647ef8fde027442d4df1822e2f126d3c2ad0cca37ea696c07f068d348622c8aea9a2718e44224bff855e344a5e6c45715d52ca63448b2f1c351d7e25082d505b202dc3af434585aa0b5c22d83f106891a6e2218d2c8b87170c7d182490d350b3e15482ce849f0cd41278bf4829b04fc0a649e388920a4459446f58cee1bd22e1cfa3179a091c5ff45c1839a278a23dc47f08f610fa265c5c10996170a279c5a520b10646279831f0321266e0698b9e875705ac29083aa810b00fc04247b382121d3a3d4cdf117f51d3e03984531a4204921e1c2ff078616ec7c98e888adf01cc2a283db1b4e1ecc3da856f0dde108a385c6af0e1505661e581588df334fc09385bb0796266a349c1651329056614e8158877b0ef42cb867713ae16ec34987bc82b316ec37c80c302b1119e74c83530b761d3c3d487d101a63a321c7c38f0856119c7804ed788ce10aa6e6c2ff1b993b5615785809d7b030c1e282ff020e3af45fd4ed386820fe2768c65f0475206e016881a9d9f30740db8c149d93113c685c1091a150f9e1f38eec9d8b13742b54ebb9b2e3d5a0d0c381034114d62848ec684e710fc13985349a8b147c2a88fc51a893ac63a085be9d4700ec38f4191806e06426b8c50b1ae13a7602e807e9d270cdc0404e1d8a3e3872748c0411df1369618a80808e8f041c22a854507b601cc3a38bfa8847108c5fd4121821204823eac44916511bf60848da48a930a742a446f98dfa1f5437c875701863b3a740c45b07ca3cbc7764e6b809a3e5a734c111087d241e6f8811c8647241c1914e4b89320f841c540e9844e03a2723c3c51cdd385e70b8eb08f93041c3e44795853a1e542ca45878b0e0d8a690cd951a4138c60bb817304e9206e27a881a9ab314842bc8d589c3b064c7e2854e9b9b0a740838dcc9c2702a404e4e0f856203343568483090e))) (q (ReplayFast.packedGroup 6 0x15a6293856890132de43c0c0e118b115a60e685688dd731645bc80dd163d1b9e1058b9e8a7f357416f452581be2c7a21eccc919aa186c1b5843c8983143c763443d8a6a33021b7c36f06e6332420bc33719810a0e1098b9e83333bb466b415599ae30942b98e2880b3149402c819281f300a43c08de50b29030601d814e817b038c664408782aa058c0aa808705562f0408b813102be031406488b307362ae464688251412284c51283bf1bfa332450d83f3093e3d1422c9025082e3b9c19480f504d61c52043c08702aa1304141879f196e05745cf828318b2179c11380db01ae034c6648b1f16f200ec4b780bd01020fcc0cc83950bae309466b82211c52160c2b98cd4817b31640698b7902822f5406b8b1f05061e7c06d8cc9044e179c18a8e09066e0d04660877d199e0b4401b88b3087a19dc6808bbf1012277c4ee855301f2030405e8f1c887b27945418109089214fa141c16113dd07a6038897a810f130437381550262130404385d5056238043aa8431087210f41cd8161018a0a0c7848c8d1c2a405c30986190b4a143c1f981e90696070c10f453f8dd60492260c15502c6130429f81548f3f38cc513453f82c22f043cf44d382621d52260c3f51992130453883bf14f513061fa8cc907aa134a0aac15515161a143cf8bdd0a7e130424d8daf151a150c66c8a01141a28b46e68a1699b30fa46648cd9079e283266ccdaf1401150e083809d1bce283a29fc49b04ae36bc43d890d00e62c7c0068197184a24640d38c8d039e07246678c070a7e150c6b4870d0e023f040b48cff16f2330401281410d9a39b25eec79f0ea61a12546c8b7013a22b24c7ca351d7a29224c1c983131d25ee039897a95170594342c685122929de04e89e892b3376c51e48bb91760274460479f850e32320aac79f02aa254e0b289148f3f05540b286859412027451244d387ea29b41e58cc88437027452a41558436134c0aa8953122d05564ac809d145225640aa82971bde19942c0822d07aa16d42f18e57142e1a143cf4155892a165c45b8107045a0aec6c7815492b3282c4a9c22d18b1134e48584c18f7a27a210dca8b12a631642698f3d045a086c66a84d31e7a126c2608f370f7b02744f944d392b2086c66a8c5909a608b424d84c1923e0f5466484c114ed134e62c822d19aa134c5bc89f513d22a343de849513ad2a366a188a901a61f6253bcf8b15722f7466c8dc91dba04e46a0421b98b2086c79e8f3f045a26262cb891e8437316465b821b12b32624493895b17b62efc4ac498993e2262453b809d1519262645a822ba05a28a210dc2b304ae17b466b821b042e08445cf8c251872015c5d387170e1e08ac0c7407780ee2624486407792ee3f3c84e829d00ee22e24bbc97711510ef61de89109e7f165c79bcf37141d3cf648b8a2b053a27c279bc29d13d12a2e0b2895392a631645118a8b09a62de2545c0e101a603746648b9f163e0fe47bc834119ae17bc66744d38b5e2ad455c80ad028e04ec6c384d30a0a122466785ef0bf2335c2c28cc892a733544a98a8b1411254e4a9859712752a2e2cb809d15153bd61078cb69adf35bc7ea4e1d8bea13c470e4b298ca619dc5944bad8cee1f52333c6671759240e33b8d9114a618bc48187c286a30d4477a497780e601c44bb4f2d8ade10a43904e95a0e23a52788c677145934d669a90789c9317941d2821c8e4f1dfc724467b89623c4233cc2771d35171e2b586148b77405c2af85c70d59148629081931de216f22a5c54b14d10a8e33d86790546195433686870e4e13c46a5439d8b760e72790c10b115d21e607d88789bd7066c79647598eb20afa6e8c657112b37ac337407580e601d444a498980e601d444643bd892a0ef2471c5210b7d161623e85848bbf13c46e845cd85ae177a0dcc02b037111e61b988e2834313dc4c4401f802a007a023c04703410ea623c83a88b8f17342e385d3073613b2080ce3102010d5e1ed83568e6b122c39a458588e616121e0c45507811b2e07e86ca8ed314643b445c98cce17226a8c5a71aa13c2e1e280348b9310e433085c895a3034c5684e6f8cda17d43434e158562176a6f9c4ad0cce429a1dcc3530771177e26b84e71c29168e3328117055e427c2d145db8bbe176a6d1c2e507191fee08387fa87730ee4737478785361e1a25dc3db1b450eee1dd84bb1eed108668482b9085210846f94edd87fa423c6c344bb9dba12ea1e8c59707a116e624c85b89dab175c3264eb9853a2462719c29b138938562e582d91e6e0e6a326c3e10c99381e066855a9bbb1abc6ce4d7b8b523f22641c49918f70f847174c6da1023d5a03ec07d03a91aae33282af1fdd1aa635f86aa887b1aac354843d18f52b5656a905c84b331b460d825919050f461e885fa8b730fbc2dc4d518c2a13143094d178d7e3b52398c72f085238522ecc7cb06123c2c2ec43c387b60f0c70887308ce3151c80184290ce11cc622a80731bb9196e2128eb888cf194c1ea85970cee1254233463f80e6345a31ac47509060e2a2d1c55f202e35ec1cf45498b3a168a230d0030852381a1cec3c70739014e14d844f0572340423087308053041c14e86770b2a18d431f872b0e5a1cbc68487fb1a8615245978d950842196c095812d0fb2275c0928df70ae6014c0148e329a6f113c6a8905c8f0f1e1c69b4ec39e9a) (q (ReplayFast.packedGroup 6 0xcee27b851f1d0e1e0c3c280eb0e02064c0008cfe860305cc2998d2f09e6425c3118ff685d706dc7488cc1063609c2139cccf09ee31640db8cc919ae186419783151fa61e0c3c28d670e023f540018cfe848707d461c833b1982090c66b85ff04e6069c7d54273865e0c5419d82711981090e01d8ab51572090c18a8333068609c40d381a9191a30946d58e9d087d09c61e985dc848700ec0f181a70352020c02f8c2483c73d3c37f80eb1ace35643898c25173e071c8064155980e316401d84b302aa3d5461c824319ae180c2d741558966055466781b7076e163c05281f51872090c66b86031ef20fe45cf8315066e024c6608f4f20c2177437f848b1e2e359c3b781e30e9615ec1bc424382aa333c27b81b704860c5419b8fd319821e143808f4e8487055466785ef036e0fcc7488395198234548298f4e82ab183476940ff95b639c2077ce3b163e316405e8b1f18b2301c25980ef199e03fc18a81b909ee06d4384876501ae10aa07fcc0709ee2c7c62c81b507f2180c66b84c119822c347e987850e0205a2077cc0718b2011c6608503096618341fc8315076e06d42c780a51f8641842ee86ff09163c5c0758d670ede035c3a58b9f06f20da41aa8cd71faa42640218c388013022c004808718b203fc0aa85c1199e06c407741999d3a020c198833f04e5055666a8c590966055466485f700760bac61c857503320c541218ccf0c3613c416e8891037e3092121ccc919aa0cec0e68cc111220dac30b83c90bae26020ccc4b302aa3324197861b087a07341ec897882ab316401d8cd51f7e330427d82eb1872055418a83410602333c5cf85f51a8a03be612805f01dd055666a83f907e60e541d28b9f2052179c0e6812f0c0e017c0aa40ff98b200240458ab51572301c07f81a7036e06a46468ccf184a017c7f28dab04e2090c805412f80763fa207fccd518b2301c004808b010e03fc18a8199199217dc19e8cc10676186c09783d3135904be66a8c0718b203fc18a8cc9040204bc1b3c0db173d04be664833d19820cec66783d30ed204ba19ec36b0bb9066618a84fd076e0cdc1a08cc1199e05a483085f50e123c5c3b287710aa2154c3b3851b1b8903fe66a8c0701fe33240cc861b065f0f4c5304199867633041b583d90bb903fe66a8c07007612cc1fc83f3072a40a42f3833b0c0e330466b81690ae61bfc3a088e3184a017c5f24009811600240228b1f010e316407f81a70376062466740ff98b22c7c25980ff017a316458f8199062a3e44180ccd5199e13c462c85f5008a025c05c81ed187215d416e8c250432335c3098fd30a320fd43c183951d610b7628f85510eca35ca0cccc59163e3e447ce83f881ff316458f8cd5017a316458f8f9109662c7c07f833d065e011404b8e750172335c0f68c39033230940e08a8e833335dc84c40ff9f22142c02283f907e639d42f3839519ae15cc0468c250382076a046d0991de2238a004cb1f19aa021c60384fd18b206d440087090eca002418a80d7173e023466785f51fa63a1c0cc408d817a06d440080d7173e1bfc6b384b31cea335c04680958ed630e2046c1b51002035c5cf86ff01d64264021c20b1849002658f80870966023400488ef07f10026043808b180e31640da8cd5100202341db86ff0e82359c07584b315662adc29a8cc100121774830848d06ce3c5c3b683f907e6179c303839519ae4264612830118723f5404a8f190995002604585351982021c603802b18b206d466a8801011a1c240c087050dca1bfc6b384fd096611bc61c82010aea2e9c5cf809701720fe402185e70c0e2f542cd8cd705ba3f54004807301fd11be62c81b510021bfc075808709660fe43038cd721323094180c0d70dcd023605e8c588117022c660808d16f21bac19b830086df14945bc408b811a1bac18a808b16f231641718cd506de0d0466784f5076e00cc16880870966112c61c816d011e0c5c24680d3173e0da466b85ef0af214647ea87190e2e1b246ad8d4b0a9a0b8432c86331ea5112e01f87ba86df31645bc80e119910b8e18a836f09f611e436d80e1062e034c3c98cc9011e2e7c1718c388507335c1418c3881171bac5bc808d062a021c2598c070a06022c66a8c5901c233241a08ccf034206dc384876501a610ae7e98b9f19ae0da63018f78862f00cc29f408b80660c541b784790db61cfc3c986dd0156023c0458c39173e0b8c180c78119910b8e1a08213199e177c66b412f8426335a046cb7918b21bac0468cc10082034c053cea5173d02363758c5916f2029c04640ef9d7e3232053c03f01a62e7c02d808301230724646408d92f6179c1808b7918b2021c2598c070a0615ac37f87070e121c0c6b387411ac61b6c3b280e11992183430183f3199e335c1ca81b70a323f4c2a783170896034c5cf8ab3156e1a643b68771015202342468369014e3f5461c820f196e132c3298691085611bc077812e811b00cc5598ab701560b8c0468091091611bc2bb85be8ad7301c0b481a1034e06a46678c250a0a14b42b5430196f21bac4048cc912f60c0462c808709660fcc4cd83a5807e016c7cd81cd01050c064bd880916f21bac0358087040e33541b98c59134e112c2f38cc909f612cc1f980d30d320e545cf8771074a3e6c7088cd70a7615cc77083270f1a0c04758497b9012332404384b307f1) (ReplayFast.packedGroup 6 0x3fc40cb86050f810c9e450841b10ed0c5e06f8b3e8603194c72d87cf0ece36d217bc92b013a2902175c8bb10f90b8e3b382838ca636d2139c4931d9909c6329828f08aa18ec44a4233917a24840638a38845f28d41e78a3e842f2cbc52941df80ea25fa05ec0bd03bd07ee0568d2f02823e020fac4310a1102e62f1839b02ea02e204dc1f50135078e079823883bf330c58c831f1971071e2508e5e8343005479d409b813636fa0ccc1c1068200fc825419388ea08ca0c3c4751d5d060623b8ee882ab0f6c19a40bd817a32ec1908b1681df023c18b40bd86360c7458d40b98422176a053c4571c4902562588e68812304440af408d9126107c4c3408784fe19842e5405982822f82021c64d085e3aa2018c15d02cd00ae02f803b0331002618a82f6800b15cc04640038aea077a000cc59000a33240218ccf0062000c015800901de31642fc8365070e07ec66081a7037e13d418d8c250a3e15443c1878501d61ce40c9800105bd010e0438031980e31640188ccf036e0014664800300120d940214031980e3164004802b000600c40028cc901de316402c8c25035217fc2938365070e33042ee83151dbd01662ff85270a0a15f40b981c70de2086404a4031800a332462c8cd70be2000c01580090062021c6678059187215e4077838703f633040d381bf063613d416e8c2480b300c4001844b005500c60028cc9000631640048365180e00c466781b7008703845bc83871bf23302018cc07000a332462c8367000a332462c8cd7000600ac0048365006230940d480e116f20e1c0218cc11872177418a81e2808707d405c4031800a30cc66b8003005600241b28ab51572082c61c805916f200c40214059838e3f9429681730a0a00ec04b900d0efe0ccc1a18567087e16743308556800b000c002802b007e00241c28b7906fe33040198c5906ca024466b8059199e13d405e8c39011e02ac18b86d9062a1c3c4b38c251db6029a05ec09119ae000c004838516f208bc62c409180060014288802b007e00241c28b7906fe33040198365008630e40f78091030d010e0478d6f015500160018009070a2de41bf8cc1006631641b28c070a06001436c87031ab63ed42b54005800a335c0018009070a2de41bf8cc1006631641b280d301562e7c0478154800b000c0048385180e2de41bf8cc1006631641b280bd199e06dc0d085190dfe1c1c0758d6301a602ac5cf8005011e30e40c98042817b000c0048385180e2de41bf8cc1006600ac62c8365068215ac37f870701d6358c06980ab173e00140478c39041630940d48fca800706046648cd5042e333c2788c590bea00241b28003017a30940d8851f01b609c20aac213187102f60aa8cd48007335466b85730302085c6648c59199e17d4015800300120d9405e85df0f1a1d041398c250362238c1e2876884e700fc0df871e8303335410b8ccf09e231642fa8003005600241b2827316f20a0c0c08cd712ce30940d8851f04b630e4117c2131335060666a80090056000c10b827316f20a0c62c8ccf0bea0d942b985190bbe1e340c080eb1ace1d0438e8967184a06c476d8d590e5216f41178b9f18720a6c77a428380563164171841684e7335466784f118b217d41b28243184a06c428f825b187207b464681c912bd090e01f805f037e01fa10bc003010f1704015408380b6020a02cc341010d000e6038c590006333c0db805919aa33242fb84fd00120d941218c250a3e085c06d8cd704e32e7c1098c3904b715d47a18d728487301c62c8003199e06dc02c8cd50056002474b825b041a0804121895e84b700ac02f8c59199e06dc004836519ae1da418a80830487070c64640ef81c22de2001ccd518b2016466485f70012301c27e836501de30940d4821719ae036c5cf8213187215d42cd878d0f22359c3818fe300062e8210bc1a909fa17ac3c6879101d61c0c7e58001174103be01581c701dd055610c820d173e30e42ba8d47174d03be0158c5900b2002474b871f017b0d9c664405999aa3164603800906ca01645bc80bd184a03bc66785f5036e353c2b9857519ae083461c40bd8062316427e800906ca06a45d086ff0e12359c0c08c71017903be015834100be3f940e38c8d04ce3ecc5c840bd81a636b4141405999aa316460384fd005600241b28381198200e402c8ccf0bea06dc5d08ad90e1210140c087650992153c31c8f0480b3301c01c8cd518b213f429d808b184a06a45d085dd15b21bfc384844501d606046d68cd700b2080405cc95f039e323202cc3b700d62acc55b8213173e015c7e68059031e148c19387430ec6096c1088cb68117017c0e3812e805700ac58f8c59011602f204acd23042e2382045c009070a0252015cb1f18b2025458f8c59017a33540158b1f18b200241b28381198213ec0458d71199e17d40dd8b0d1d32206a015cb1f18b20024015809518b20e1405e409581ba2de2015c00906ca316466a8c0709fa2c7c01581b517421c240c08dad19ae3e446038c59163e06d40158ba10dfe359c1098094811702dc00440878c0e15a2004c0870116002471d80ef02aa332462c803b048602e404b8366848703bc0aa8cc9180e316401d81f5015a30e41218ccf0bf206dc139857d05d60c541388cc105aa16cc2878185067a309418085aa867b06dc19d4301956a2ae402f830106cd))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc07e847909fa041c5fd84c888f318ec6ef40a18142058c2598479014222d405083a5033a01ac574849b0986050c2258a291cf2271c3328a1d0f2e3e14204c05d01010e9625280a188121abc0508a2d074a1abc05084b3013a283c1968a208813058c35780a112350e960b186af01420b2c25984050a76102426281450749102647483559e220d521d2c493080a0a5431d8447013a283c2d3838d05b610243b084cd074a22e22a4c0fd02f61d74365432d833a115c0a18d911fe236847c2832d1d5514ee4ae903911150ef6347829d1e7a0ef448744a585961ada050c1630142067414788b70cee3ae403584a4865b188402e40a18ca60a3c33b8d09033a0a3c0b1868f04e2050c6c884c31b42188424d879700ba0204196807f09b20b2c14a84ab027a0ffc14b829d0b1a3dbc050887a84e319dc3298d09053a09c202ec05d00c22b82289c29d1b8510a62148f06894b382c252432d9f0a0cb2252c2b90e62342220bc3cb159d0cb6255868d0d820cb438a4389871207f41c542738bc642ac1d6419f91160274469419d82c60b2c24d819f033a12cc147827314b222fc4938107013a28f431d9039149a12945198ebd17f6291c37483e106b22cbc0a2879c84e7051420b82cb033e1314261813d028609cc4f9890b096629da139c8a9093612ac139853b1f0a144c6e48647051a152481c89228a93041c59688451086152452183cb0a7d15262ec83590802419a29fcb831666037463042739252041c5968a4f07fa09ca29dc9e713e618ec7964537975a293217bc2f714b914d648f8a77147d14965d689228997132c4fa44178596105a291c8a90a3727b477587d489972ebc26544a588aa12947c287b501ee1a52289cdc90c8e2c4c65180df16dd129620a908709491426039893489973f6c47e44a587d641d2114cde50f41067e0b1819f09360a3c25284c5028a050c114839990f608b445b863b057e1cac396872f165e1d9c343866d0b1e17a47178f208453126c1478365045a0afc395872d0e5e049c2aa8b2f0ece05ec26584fd0c7608a422f8e9b0e4236d43368687084a1da42c785f31c5e0e644a08f85125d13f64a78f850d1a24d416d807307b639da265c22d057e1cb42aa817b0e5e36543b38b2f0e560d940838bfb099218ec114866d0d0e1da42c7810b071a38bc50882e513f113265008f85143d129e3b48398894b0ad40ce86b7033e12cc1768445951a21ea176c143051e09de11682bf0e561cb439781270aaa2cbc3b38e1102f6111413b8a0d140e1fac3f6863b08be36d4720866d06ae0ff43468687084a23fc2f4892d05da17cc60e83991271111611682bf0e5a15540bd8b2f0966111404e90212136287a222c22d057e1cbc6ca810717f61cb42aa817b0ece2cbc3958a0d140e206440a89f70c76390433683fd1e8a1a1c4df85e9183a042c5024277a04624620cfc163094a06742228a2b0936129c05b84c5027a050c45a844b051e28a422a84c918f6067c2c789c70d0e09dc6d444c9922e041c50a8b2d1d7a28747c289fe833f0a3c1ac8c7b0716163c0fc85a905aa1a1c3e287c30f8e1bbc3b387330cda3a6c15f853b0a6e06ec59886a3202607540cf8d7b1b16100479844a7856a0a52252c19d096611e65148a0b013a245a237c41f11c9112e3178d911a0903e614e80f8888b0ad40ce868f0d6d03e607c84630ff510f61e5881288573ae437c8a16883f221c04e88ce882f067435b43a5923638e451040b186ba02c42dc42178c0230ca0cec19d0d66085c4f942739b223e148378f31131d085e0ce86af0d66085c46184b304e6058c17b427384e6058c495427387de40c452883fd027a050c6c88f85146e41bc7988ebd1495085e0b1819d0d6612cc10b8a771215085e0ce86b3042e09cc21383ef033a1acc14784c302860e9445489e7070b3af44f54273833a1acc4ca421790fa1acc0ce87e90fce0fbc24d828f0986051409e8143042e24740398035078a24841ac85d7094a3eec3d785490c4636443f28384842f115433b8f8512461f9410b867904e50e967c288a908aa041c6e4821713d90e1601a8afd066b038456442178ca6129c24986cf0a762ca20cec19d042e1abc516433381761f646a1872b0b29085e33b819d0d5e0a3c262816302860cd419988b7042e24fc24a8a530f8e1ccc1b3c28f1d720ae21aac9e3143d0cd60a1813d02c6051424d84ab066a0ff46c88f85116e085c49a8073006a0f144a3830518f6361482b4217851e0a7433b87fb0b2a118c10b872c866b058c199c677116e0ccc4f1894e86670a3c33b829d13c61fec2ca886b10d2118c39680291c3d0c9e50f867713c509c67118912833b058c26184c50d5e12cc1478145027a050c193833506660d54050c28f08aa12ac33b82711c462efc14b829d0b1a244c1138ff11b22368448188eb0a263bbc310849514be067448780a106b2033a19ac6af134a0a3c33b8bbf053a23ca193c145098a1abc259828f064e0ccc19a8355867a246a1a1c0db01c22afa19ec1070a862cb42d3842714420e3450c82e51d7a280a19ac455051e194c33b82711a120a5c14e858d0c76089c5728d4911d50cce45c841b10f50c9e0a186af064e0ccc47c84b3051e041c2a18e6313623af459689ab1f0a26d2199c14309860a3c33b82711c462efc6808297053a40cc47a88f11a62) (q (ReplayFast.packedGroup 6 0x4072053c497014d0e1e00c86be86f70e1c260436789d61732014c29100510d5e152888e86ab12341dd433d89ce13a20eec1a703b906ae0d58c788653006480f4327819a0e6c772432381760e7450b41a1891e2b52021c1a100860e6a17cc19b03a90aa61578df083eb17541548f090d62175423282a91e3e176c23a81f485db1754784427787b601cc3b38e111b2a385c1ab40a18562178c06683228033059400c40438bc63caa00cc27709360064050804309560ff43c7845702c604f40a18da11fe2138c32f867d0d4a1a9c24483a30b0a007400a800f1ca60ca457082ad023509de17c89f302c60be417680a100860a3c0a184b308f209dc51442f982c60bb402184b305f20bac81c89ec85f3050c050804309660a3c17c83a5083d0be62599039140e027413b894c85db126c00c80a100861c2c6d7816305f21d4c1768a49146a24a475e88c085db0c9c1768889114e232c46c8f5d05323e3a176c11505da2cb45338ebd14f10bb628482ec864f298c50388d100e62ba217cc16305f20a1c323801909660c9c00c8043140e18f465943278c8e027434f8cb284e32d741388c6685f31d4c05042f795a22b2a15dcb2b15960dcc59c427186e63172050c16504e227cc13880430966028413882bb018e010c259828f02c6149417b42bb808612cc0b1853484e309c445b8271145a126c1388043003212ac14782f902c63ae47888a0d092a0d543c7813d02861b3477c8d91001e138c31789610d12297c3e383630e660fa415d8a2885f3126c6d78eb702c628a41de82bb08561caa138c271008612cc0b1844484e3010c147827102c611542598543092a401c48d429588aa125480342718966150c0b1890e84672f8c6c882db01ee08cc849425f820e030c3ca419d82c623e202ec2ff08a212a40878657071e39ea021c16500ba22a402e88b70032346c02e8043045a0a3c29d4043833a017445a801902c6010c68d825f11560fbc13888ae84bf006468d888910fe221c44183ef078a1e3c7338884833b0a3c00c805d052a097c1f0878f033a239c472851311bd097e12f845706f6050c7f889691b21097e02e8295051e097c46c88db0a26235212fc05d052a0a3c0b1825f04e20fbc47388e51e7a370c46f4271878a006468d8271028a2e1214ac28f0032058c444888b110e0fbc3c78e231109097e00c8d1b051e233446483ef11961e3c0b188c70a2621fa0d0c2ad0bb501760b1832700ba006468d836700e60f6c17c84290896191c6e48b3d0342097c5d28295016e0cf45c642f98932006468d83e106b21e3c59a81450716010417c4429864e0a3c28d837b028625846c843678032346c4f34327864e01cc0b1805d051e04fc1b3842905da112e24c837b028619f477c4367851e04fc03983670853041c03984531c1a1e821b3c95d05da0d9c202872f028613f209fc07308a604fa1bdc01909561e3c22b813d0286297c1bd8ff0864f0a3c02e80191a36058c3d0872f0ece1cac0938d43064e010c1b28429020e28044fc8db5079640aa214c7a10e5e36543b3872d165e1cac0938935125e117c3388db50c760f2c2128687094e19b2193c16300ba08b400c8d1b051e1e843978767064e280c3e48a00864f24dc141893480870064021405d89560c9c02e8457027a050c7f88d9106f60bbc7778a5e80bb058c02e832707c2006468d82950c8e341405b8b8d13fe01cc59e81a104be0e665d2833d81a631aa193c05d003205140a1878f0896191c5c68cf101c231aa02ec01900ba0fbc6ce8431093241b42418d7c84e3030c1e28b351746068412f405d82c609c4515816304e20064147867700ba3cf45df8a2880bb346c519805d124e3af43c783e1148d09c600c814507de1e3c68d84b3051e0a54138854d140601cc1cc833d085109c61478523051e09c4193442995d22a22196c58d099508ce3a8811c833b0064754842f1da9010e2f18042827f0f6c3d0856f0a8a196c39741239d5639fa050c16305d5006600c82cb014222a2030c0610c4d006605082cb033a12cc147832d003204fc09189590f7a041c0a8849b00d628fc420883f1af2115431d8e791e5a281c09289cd145e0ff422b87970dd21bb42668c1d165e1b843db82331cde105a09fc019065a0284165819d00d60a3c09f81631252247c4c490230c76115424a87c508523df209fc163124d048e19684a480bb14dc52d4019865a028424d82cb033a01ac25586b70a92154c22b879715d6153c0408ea50032018402e86270c9e1a74331865f1b42263c07b813f0246297c3178e948aa70b2c2a480a1033a27b4083806b1af115260ce8163065a0284165806b124e24a431d85491246153c796891c8a9f050c7c2454988aa124c2a4432d81420b2c0ce806b09660a3c3578163065a0bdc292854f13e51496494891f08aa18ec3df432d833a058c35780a1059601ac147832d0a9a154c2a785248aa72eb4527454f820e11543298e3e8a9b2944818892a87332ba44a842ed95d2253a050c16309660e6417680a108f32a3444440a18966058c1cc82ed01420e96116828f057e1cb45978f33151a2202176c3990142058c17683a4873311e4050822d051e0e6445b853b8c760afc39787670cda15144554399859602840b18479052a02dc24d828f07d60e6223cc0a102c60674035828f0f421cbc3b38d95023a) (ReplayFast.packedGroup 6 0x5844ca89a302b2113c2479006833b0a4415f4159933e1a4c0ce889f054a056413c81070f5216520acc159033a09e4152899f13520fc444f825f135e0c2414e85d706660eca12fc2a5033a227c12f827882b30a9413c819d056a09dc4cf849b0d6e26dc16189a91d6e05644d742c3854a067444f8107136e09e414e822d0e9d0a9e1488328854b267c0ce816311ed09e60ce8277137106764cf8279054e0a94818899f04ee0672152c2a5133d0a9e4cf82790926111c803827711410a9613c8493088e401a13bc2a5132a267c15386af0586227411689a304f218e413b80190c8e0a4462b42c3933e268c81c8278854f267c15282a704ee268a153c995003226cc32384ce854b05944cf42939e8a0bec38a4279933a09de13b816311e509de34984b3013a115c575841b09561fe444c8999134a041c6ee89a10e8e265c5f783eb060616dc4c941e983d2034c06d8b6683d32e640708b4082ab0cbc0aa408d82ca07a40b0808d123105560aa8a69079e29c20d1c49f01660504729411f81660dd2080cf450e4d03f671881a2811b02340f48a24811b09dc13c81e901fa0a4c046811f054a123c6de8a0d07a63c443b78555020e05ec1648f0d0b1e0b140cb879b143e20d41538207040a41040f281011e910a9e24f8e31016602b40a0877f074a2a7a08fc11f04f309dc083829301fa107c0f482c304f20a9c1678a7509822642167c48f07ba3c344b942a7893e023407e82a71c620a4c20f8665095e1ee41ab8d8308be139c33e8f450d5a34bc7fc8f6e84f309dc0f4848f04f109de45b81e982c209dc0f4868484ef09dc054844d20ba1dc43b38161089621ea13bc1e904ee0584342427781fa0a4c20f80a907ae0234153866502c20b3c24f844d20ba1dc4054848f02c2104413b863b20a21e6c1ab80f70c4a35820f4c2f702c2245421481e905ee02dc07e8293011a22cc77e86b50b4e109c1ef8a131d7a27f20f4c42d01fa10a404682a71c620a4c20f82f7016e1284209845f0ada00340f48415131a152c587445f854e19943dc879b032e0d5c6c184dd0c4a10cc69d8e831b1110562b6800d03d22f7c5874413882a3284209442d85ee22ca209c3fd0cca12bc250841505ca3e14216813906ba3bcc244867d082510a617b88b32072286a17bc161089a02a482e87710ece0bdc214844b8506246a214c0a907af058443d43979b2a1d9c1cb42f7889a41743b880a9094203f40b08293083e10a417b827787ae243413b89168853023407e82a71c62199425780b709420bdc1fe841508b20b947c28aeb027210b46cd835d1de6419c6bd441f811a3ff217bc0a902c20b3e20f891281fb059407e42c787a60f644e942a187922512144cea105ee035c06e8b4481fb058407e82c705420a244aa42a1858e22dc07e844f091e117c5164115816e0a847db40fd858e03f445b81150526023416786b108c10b1e0b0844b085211b423c8957058e0c0223cc44b08520a22236c8b30897113421480fb01523c8c48442e385c61dc2214c44b138a0a4c046842901fa112c45981090cae1a1451183030ade27f2225c0a908950a862d3818081fb0584150868502c2237407e846d09721dbc2aa84db116d0a860b0808d016e11e4512863b0c8e22cc6278b6f01ba39e4150447991ba11b424784b90ede155445b817b0586253a236c0a908f2429448944658c761904540434d848a02243bb407b80f60d321efc3ed1b450a06006871f1f6216220fac46d0f150496310843e81fb12342458a06811b058409281f5050223ac0b2812503ea0a0407e808d12de0b164b9888d07be25d2046c2810d6242bc0b282c50b6a174c26688eb015202320fac1f512a6112e47d80fb123107d60fa8165051202a43d883d6851322cc51389c51c5a28920fac289129603f40b2844b105207d2225c0a9106a07d2162c2c5059a0a4c05b875f0b4e0db41038ffb0a163c021ebc3d7116d049607e844b02ca069c14981250d0a289405b84270b4e18ec50982071a6a062c6fa89fc824b113c82e87711b2a1d9c247807108ca049448c863b1d35112e0b288b711660f5e054887a854313a4083890481fb05840b283d705420a044b983d701fa22dc48c810708c103f645b80fd08962a1207ec0fd0991112e540894f00e20f742478efa87af059415084a70502112c48a82810896041c1eb444b88aa02a4208c48f0822112a253c8b305420a04226888d116a41742a3863b094d0f5e31d8a2307ae25ba264c4eb14490a8615089c902ca0a8445b8f5d0c6211862028a25145213ac22783dd01ee4174789876f099228043a58b2f141a1df40868d608543059427e88fb09fa271c45186310c76127c4e282a112d60f7468389bd01ee1dbc3be8f850e962cbc16d8eb508c113f60b280fb122a03ec27e8631144618ec04e8f2d14121cf44fe44fd81f622ca275c8b712d62462215c3d30855136626c8c3e833f067c474405d81860172274cb2d13bd13364c188ec899701c407244c1891a0f4c78644a78ffa19b2252c6530cee3c0a23cc8791111119622781070ae236f2230c0fb137d117e25c876d123236c44e4444b922e246423088ea88570f7449e44298d620b3a20fc87b214a24621dec3c9148d0eee218865f1a810e9611b827d086235021cec20d04162ffa015c1c300550cee0d6833a80830104749438f8032))) (q (ReplayFast.packedGroup 6 0xa84223801914460cbc1e48a4714fe09dc53e444787ba111a150c32f0baa0e1c150444787960b6600c8a12854317542f180190542119416c42a18baa178c19782a113e200641e3c9ef078e27aa150c32f0bc6175410b844700320ad415083dd09b70f2c26d42a18542288a26dc01912860ad452244d9803224ec15a8a3a89af182c1d243518e561cb46a18d3f165e34ac72c42b582a20ad4192c01902cd0896159822485ff1dc4708876d024e01cc72382ff06a20c92267c0f50045040e08180b4836713c428f81b30aa113364c289cb01a22d6a264c50b0c29130629c83b488df2d845a5824b171905665dd8c41049631aa0abcb57189a019c62341018d1e0564511810111be22fc22b88e50d6e058c443846f053a19cc7548d1b0fa21f4c46b88c90eae2a440618e4708d6055a0acc32f117e09dc472411f823e05620d1c1a302b1045608a815887130e240ac41fb83f60562058c0b102b112e66a88158885b10b40ac44ad8b72056220fc41f02b1109e2138158894f145c0ac449d9f6e0562248c5a102b107e60fc815882fb05f40ac41fd83fa05620fbc1f702b107b60f6815883e307c40ac40b7816e0562059c0b302b107ce0f9815883df07bc0ac41eb83d605620f3c1e702b107960f28158815b02b40ac44798b3e0562236c5a702b1081e10381588407080c0ac44658b5205620bfc17f02b111862d2815883ff07fc0ac410182ca288a009c0130201047e009811e81fb004c07e41fb802607ea04ac01301290246009809088bf004c2dd444b80261722223c0131c29110600985a2885b004c6bd44298026176a20fc01309e504460098110882b004c2ab441380261572208c013202d101e009902487ff004c3bf43e3802636e21efc0131b150f5e0098d6487a3004c69743b5802613b2011c01300450e9600c86ba87372ff462143998d762ea21baca97155a0924552436d803211921b5c489060a12bc2f2436782863c921abcc3d176a101c61d4345827a1222199cbcb18e6092c656430394623c9217bca991536122216cc2f705b20efc1e48a7085ef0f2c1ea83dd14d90b6653d83d314dd0b5e10b814305ab04dc1934277891e11348034217842e0a3c13b82d5107237643ee848f051e05d40b8844f09721dbc59789d70b1e390c0ac42d584ee0b5434787e1058603ec41842d584ee02a441842c5891e1a2a161c8390ffe0a96332817302ee0abc08b827e85472bd440e4277904a006410bc20102821362100c36d02b103fe100815881431cbc6ca872b1a7e350c70c8bd31bed008600981751e71004e009836700422f3400dc32f02cd004e0108bcd01420cbc01086bf042e2bac01082d50026137c26b801b0882116404081550aca0fe46758ce7166a30cc429831f0b6a214442a822d01fd085e19786bf09ae028427285ab0042211c42088491c6a34841fc40a1865e00841cd8bcd02ce0334010849d07360cbc5e681670b8a04c45758433095a0b5c0af83b507fd023607b8396804336cc1cd80a10042004c00d849b1d6e020426b84df04ee159404684e70c860b5467b8b3d19d20c7c1ab8854804302841cd802105460fa410b42a38042135c27282a30b5500860508be704ee0a940108aaa854b02845f384d70736366440880a117ce09dc40c882d106a349c410408d865e0234689884a84ef0c0c050408d81420e6c13b808d05460cbc42042a38142139426b8be71c360a92046c365011a008419782a28043135c27285ab014200641cd82d500260b640108eb307ca34746cc8c330426326410281cd1a190a8e4258845107a349c424408d81420e6c38583e9186616d4151808d0d66212c422884f107a3a2c57c8490811b0a8c1cd80a107d20d9427384d70c860b542728ce919e20dac67d85b1011a375a151c34501430e6c16c832f05ee0a8c050884b108a210431c869b107a394419780a11096211431c82a31082139c26b864309ca16ac35f8d93109102866d982f7054602841b382c310c602a43f642c387360b6472882c281430a8c17b848f065e139c26b864307360b5427285ab0d7e0b1443988670666217422680a919d233ec1b584b70fe21dc405087670ef621d2162c32f0d7e135c27386431b660d5a161c2f710221a6c41040ff81fe0f42151c2a309ca135c16185ad0b1e0bdc19782d9094202dc1628db306ea21b442587350f8a3dd21bac4e709ae190c26f8565065e1afc67b882d0a8a20f41abc22d18d50b0e161815885ef0cbc42382f710de08b4438886509ce135c32186bf18d50bde15182f706ce216c4388865065e139c26b864309ca21bc2d586bf1b250cce6fd8872865f02340ac4303873609de1f4827685f70e645c642f78fde21c2167c31b16490b0e05b82c28593123c148868a858b0e6c16a82d9094202dc7ad42c38942276a102c20502b10a961cd82d505b2392a151c39b07c609de2eb8c3284bf113c82e87790e660ae43b887670ede2cbc2478db50c7640dc07d82a282c31134827907a82b322640ac899502c209dc4794159854a056412f89a5206608b46d389a082b305640cec7790e6606720acc7d702b10a964c9815901f6268a12ec16b02de097213cc1091c6d097e0ac825f04ee21dc227905d0ee21d9c14188f684ef056405489a284bf09dc0b0899504be36dc44b427784be05645e0889b0792227c3298a8684bf) (q (ReplayFast.packedGroup 6 0x77620f83b50abe185203bc5591d59010e0f3832f04ea0334105820f0196027c2eb83e902ea077402184610b06112c24d8077083e0c3c29c860b098e0a341c9407787d21184225832f00ee10ec6ea4077865e175c24d83e908da1c2c00c85e7075a12140a78fb1080e3d7c7598ec51e6a19a4146834312ca01dc642803515ba2c2c573827d86360cea021c3e90c2e00641038615065e05d426180b3023e00840fd8237051a010c20a8fed1e1d0776197870b019a0cb413a820b041e032c2eb83e90bce0a1413e861503ba11b42308583050200345fb8b65161232446478af119250a061f38b311b3211cc140427d865e0a141f4801904fa081c7158b09188a038c647427d865e160c3058e8107d20a14006834484eb0334105820f0bae0fa43858019066207bc30b86150d6607b413e83ad08e6121413a8e8d031109d62eb83e90e16032c107820b019a0cc40f786170c2a1acc0f681e702ea05f40e58559039a00841da834f046e09d21a7c32d068b2d9458480df191d09f60f684ab085e10ec21a83090a52072c0e68439087609f41968343a06a2d9406f8b0886631444264431787660ec42178f2e860b025c032802285ef156453542d9858e261400342d788621dd2163c98506850a8e15186870be617dc3ac42a38f861f1c3b387330cda17e415f41238746161a030c499062a0d641f084bb00c2048c040406180b60182124c4170dbe350c093834e848f00f41ff423d847a17c42fb8cf8847b33b42f68cee83c7045c0f142398c561a0210ec0db01aa2b020fec0d9099907e64e580e3062d07ce00c84af0d722a520aacbeb1776094c63540fd9bc22aa454e8249157901f67398406808737cc2018c30806700cc767401d82860074236832f070e010a027c21707c619f435080fd0475010e00e849108ca11b40f981f9042e05541c1837d009e07f46bf8f2500fa1374200862b00863db41b5404384ce010c1328e4880fb00740aa838306fe119419781f903e611b402781fd1afe10747928217003210b46e7852f0a66149c2f08531043a0c9425883f7050e09a4146823900fa10fc201832684730064146845d067e3c9a0fec37d070607f2027c01d02aa0df41c1846503f2013c0fec219152a2fd404ac6450c460d12027c01d02aa0df41c1837f03e607e40fe832f04721374200862b0c4a18a43528f250542091c10f8223012a019484881c3009e0a8c11e848885470cbc7ee4247856612c460b4239803a11940f981f9042e0cbc21686451e4a0a846e78239043d055600e846502aa07e46058bd904a6091c6788d7f18f90a861338265043d08e60cd82848437199413f421985462fcc16c8c8083b3149c296821e803b00740adc32f064902566728c0904a62f5a043c33101290076258815503f20064197801d010e3e2c0ad813d1c7a07640a183f904363bfc14385c283b3076471e828682b703340628f8303f2055400e808700320fd40ec815b02ba12c40f981fd065e05240a1821905422fd4244421985ae006406683f5018a3e2c258847f0afe361c340850f0a1a013c10c821f17da3d9210cc1c3051907660a18bc8810f021c00e815503f2050c5e4860f1751021e0d281f30556045c230801d042e0cbc5e280872012087a043c219010d00760f98217003a0764155811704ce087c11c84610b9610043158149060908e600c81d9055607cc00e8267043e08741b4815b018a03342be815503f23e2c63f8fbd0bca14346f08b6b02922fb417b41d9803a06961978286803b12c40f981f9065e0b1c5188239011208ec0988149002e004426e84e31f1618ac00e85d7019a1d5419c8221010206940ec84d71e490b1e15581170cce12c40aa81f903fa085c00c8de1026205240a18bc51b0a2f040628363091218ac11f8681076a107c008907d0a1a0fd438f8035058e3122182c21f043a056c33d42f7981633c41298bd885b3094c5e142c78a7e03745a6825316910a8624482f7154e092455d421b893e116476e415580320a841638a09058e086c15a8155076e0064197846d14460f6c1e582d909b61f2c49842d99c0e0b62163c2a1058e0f741e4830508da2852182c3c914090b1e150821b02aa0edc0f9828f060a347c63a80cd0446156c15583d9058e299402988c4860b086c15a8155060a0e943e5842a860b0a8410d82b508da243a150c3d300320f5451183bf14260a8410d82b50032382448a42a180320f4c1e789fc84370064197830504360f4c2e8421b860a0cbc00c815505420f4c1df8a451c12086c4924305865e00640aa82a108da27a2150c4df0b220a8418287cb075d0c161e383bc8543288c51d87cb078d05561508447065e0e24272830502a90e961ee83d912650c1619784470bae07f410b85e1085a128420082a1074a04f40a183050c56188c23780e102b105562eb8fbd02aa0ebe1ee8a3c82ab1434287801902aa34b450786f5140d0e26272832f0542111c00c828f071213645398a3b0cee2f0468089d887130cbc1db844700320a842eb828f0b6a07f42c7835909420e241d78a571dd613a44928e5d0d2e1f3459786870c762952274cf410b210ebe1ac85d7074a139c7a080cd075e0c44755828889cf0ad400c891489cb111c2eb801909bf0f4c1ea8a22888f111c26f83c907a6281226fc4470032137c1df8a1289bf0064504444788da) (ReplayFast.packedGroup 6 0x3be0898019059603bc35c8d4d0d7e0a34143844102cd03be0a182cb00321afc089821b1a9a07a410b814d07be03bc1da414d8226170c0fb819503d62ecc00e83330bce15640c5814c81df044c2e181eb17660b2c00c86bf0c0a007419981f7032a086c07785e7201e0bc47a482f5029b019c0d940ef82263534257801d042e0c5420a85630cfe05342e1833303d607dc0c580ee829b044c771814b003a0dd4101858b029903be5d9819501de06ca11cc32d05660d1210dc2cb047107a60a185070a160b2c08980190b861afc2af828c82270b2c00c86bf0c0a08e410b8113051a0a1c13284110435044e192823900321afc308801d028a07a4302815d0226086c101850b0cfe013a089c60505021a7433e86a10476082c0894281841e086a13ec4f9035505be157816e84eb0f8c3564033811e00ca10dc6ad073e3b420d9cc9d178e092c637419584ea2d1a0b7c117043501e6250816e80670dcc019402d89e217d428f8055005a0c7c0d987830f0a1e2407587390daa065416f82e100f204241b88e9e84f30994159427596de092c5af424d80321aec10c40b981721a92122c0190731077e1438ba880ff3f9c03f407592ee00a40ef807500e2233211cc0190d7108ce78a89f2843b27b45968ae9020e01cc48e416f816e0e420b6c29113ad03be27d837301dd04161fe8403020905ae0b5816d02de30420fec3ff1c0a008a0fdc0bb1c7907e62278ebb0fad030602d80c083df0d6c1da41b1920e0af202cc0b700b1068e0d88e1c832702dc0d1405d878a017203ec4e100f905de224827882cb124c252411d82e60c1208ac1770c4a0ed2087c453046503e60d882dc818702cc0fd40b18b9e0a02050ca01013a27da014c163014202c458180c3116e20bc4198028818702840588b03123102c6050829d1d720a5443d40a180f6058c050816300f6106c48740a190c2217c468893f013f0a4407c407b82c601ea03ec4dd09a237aa03dc42707de006403d8239043a158c03d809f03fa028434f887b08aa01f481c895080fb3e342da84b880f70fbc10e845700fa085c03d407d813e21ec04f807d00e6243203ec0a1013e0fbc31d845508ae040c0fe801900fa19bc2b0864f126e1024785894880fb1ed43778245023901ee2b1807b00f9027e1f7821d014202c420d81650bce0454061810f08b6158c03d809f100601f481c89ce813f027c087c0a102ca02c408a841b070a02840b280b10836279a061c6771cca030c0874115814202c420d8165115102c605080b10032045407b81930a821ba439181ef02f218ec1488254832707f445c411587de006408a40b183fa0fbc0b280a1043a292c42688c31d7a28dc22d856300f601f481c8a5080fb0b9403e8f8481430fbc0b281fd00320284494895d0cee222408a80f705223ae421040a183fa28b41f78165003219dc0508a4901620fbc0b288c10032045407b809f03f102c6524881713a1027e1f7821d08b6158c03d8217003211b405880b7022a08dc82d809f03261b4c173833d0b95028608a80f7053a22dc050859483f312fc51a410f853e396c3e98a910f9e36543b3865d0cee043c25484551a6639947018d0b03f22fec31b80bf05a5091607b811483fb0fbc357878f093220340fe4239816e11b411b8d6b040d07f60fe8d6b046f02dc236838c843b02dc1f7846d071a062c0fec01903df02dc236820683d307a45ab8b8f01aa31220bac1ef000e0b640ba4029892a19dc148802906a216520fcc10708aa3b5c70c4175843a2b3204fc0b302fa081a021c1ef006a08741638acc8043010c1f485d700420c5c35983b106c2162c242848308e60ecc1878311087210bc1a48339003205d404f82871a6209940ee862d0c8e101c0d1814e813f0064010833907d2175c1d98311076211cc24280c10086058c18b86b306c2162c187843908760d24385817503ba027c0f7879921460cb41598b9701b2323a0f7c1fd03f1030674180c10101027e04f90a304f605f411b8022813f0cb41598b088087175c1f48021062e1acc1d8836107660c3c188834906720a342428473003205d404f80230166010c0a781e9080e191c1cd409f803205d400881d10c8e010c04f41d1880e1b3204fcf0f069a08dc1224043866207bc2e34021819a008402182750416083c197870b065a0fa414381d103a6311464785631d4a03840598b648043010c0f385d707d205d414081dd0cc205d42eb804305020fa40f381dd09aa083c13a80cd0416032c3858021013e10ec18483a704fe08e431280b3095a1e9417983a7095a0cbc05d83e90e1612cc2f3849b049e0cd4094813903aa01ac13e82d7063609341758ae913d9093615b8be9049a2ee218dcb7d18b6038467042d78c762d0a13ec32f003212cc13e869f1b920b5c18d8ffe85af3cdc04e8b4284fb33346028cc7197e09f4611409f8196083c105817507d2175c0f38043050207740108275075a11cc16b80b30669008604f817500420ffc7944335865e0fa400c82070c161e3c26383931b3e0d0c19a8b5d18c6037c57f4335866a0adc1b78cc8866b191c6e4853f01c60cd21a1cce3164e037c5bf431b96e6038465a42d78bae0fa41d6848308e605d4021828103ce077410782750416027c79a81d503a60c6c16b827f0c5a0ffc3cb8646863710042558269098610fa140c30f00ed)))) (q (q (ReplayFast.packedGroup 6 0x6400b804d034e062c01981af185e2d740278c66809b06940a48143011207dc3178019002e02e474481cb002239ac026803301d60d5c4b640eb80aa069412b813d0292050c04481f7003a18bc00b818f0e1a1c446ba873901d62a4c2378b4b17122e0413482651a3208fc27c857505a213fc0a6861d07560d9433d8b8a81d7023c06e8fe318cd00ce00e8019002e304c6148bb116a200cc61340b984ae07dc00c8017017203ac02a801d002e03f43868d75020203745c48b870c76068a080cb5d18e2319a07ec055031d03d6237815901ba019c00b8ad704962c12075cc2f01ba2d5205cc1f700ce005c0d58c1881130514044404f84e2013a033c0b900ce005c0a28b708173051405c80b48113006404440b98032072404440678032029400e8067040502d6197828c811300741014067814a0cbc0448019002e314461a801d040632bc2e08ca90bea02d40c58067193d02d665784f10bea15d40d381bf183e147c07c825b062a0d946b690108147005c5b8408983920a3200cc089003228c40f5832f002e0a1c0a18ba88033005c05c81010032045c5e282130b02050c0448131096202d400e81f10c8e366c4b083fd14be2f0406480a31f123e141c6831305de103c0928644811302e408080f5016a005c00c80eb144622d424787d70ede2cbc0448117178a084c2c08bdb206e28a2044c1eb065e0222075c1eb065e03ac044c287011103ae00b81eb01fa02e408084b1016a007400c811702862f1410c8f2502aa084c13580eb047a2f0429583f6820303d405a81010246044c31d82b51231048e15a8916822700740f88017024504060ad848f022603d415a80b9002e0a3c31781010cca1a9c33a86890f8a36043eb887a820302d407a815b0c5e191c20282b5051e05840d0810112b5068614780f5058a056a0b0c44f034219dc48d415b89ce03d2091c12319f5044e07a82b50032245407a82b5017207ac1978017050e022464a862f02c23c5207ac1d302b6044c07a80b9003a07c41978017051e123c4f989bb089a18ec0ef86890f8a360425a8e71096e279c4f483b71b45077e33a8e271dd5074e05a815f865e27c20adc0b5003a07c419780170c8e372467d89f1024731ac2f68cfd04260bea089c32f003227ba07ac257016a07ac00e832f002e0a1c0898caf18a232a42fa89f0817303d40f586470172050c00b81e31e4902e607a8647016a0cbc0f580170112050c10c8dcf041213543158629042202e4107821b044903d600b821101ea3cac0a1832f093e07ac00b83bb0d4a19f411d81de81eb0cbc11182090422083c0f281eb0226048c112827904da09bc05a81eb065e085c0a1813d049a07cc07a82931a21048e15582c081d707a467a8cf30bda319205ac0b5024607ac00e81f1065e005c1468287034e065c12b80eb02be08441098df102b5057e0d38613039e057c6338beb15fe306413e8c6882bf057c0d5caed01ba2d420afc1ab02be2b8c06e8b4e82bf14040af41ab9716037459d415f83561ca4565870d0e023f02075ccfb171a303c61582fb17e2084c37f8cfd01d61ca205ac64703ce007400b815f1ee2415c30982130422186c0f2832f003202d40b3415f82460cbc143832f0246141c6bf828d039e07146dd815f04fe045c0ad415f83e2005c1078288824707ac0898251048a079c0f281eb003a0cbc00b86131ee2186c109820d20ae24040e98647029a02d624f82170262057c0488243028610cc05a812284a307ac00b8366848b07ac00e80170422044c3094243896204c421b815e8113005c60080891e49088e0a1801d002e084430981eb064a086e00b82ab05820c0c12241e9958e319c2f485f518d1078e13282188093012474441b38eee005c7924187971217d45c3415782ae061c591419582ae001c0c3ccdb063e337a0abc15716420c8466e4157863a0b3a077cc55199617bc668408784a2094c60140178596005a027c0271bd9005e192804f051a013c00b81eb037a0a1c1c3801905561ae42ea821e802f051400e83870262085c0778019040607940438e3d032e3c9c35c86c3042605bc3328d190c2a004400b833f1d49021e143804e80f310d420084c0802f005c0088403010e0202027c0190d7201e41c385e701de006409e8149028605141dd801d032a1d5415886150d5a19f433f8da108b20fcc0c3840f05de013c0ab41958baa0e1a03cc079003a0e1c0a281950d56090c1ce8202832b051403586470032065416b8c4f16de034c5cd803103d106560a281430c8e006446e868f0b8606540f58bb71766023c07081b306da278425e87711ed63e820d9c5c303d62ecc5db80ef194e328c38c8609196101e632380790366050c0ca8bb701ba2c04589824b15a506ce0a581f70b85055e00e82170286051419985c3032a04dc0f5822317660c9c033804d036501e600e83870d1e179c10b80ef0032078c0a282b103d2199435587db207617543338c15073a1854101848307be062c277807907e60c540ab8ac316222bbc0338b0a82af0a0410d82950376055a14acca516d2019c64b421b8436312c06e8b6885032d4c06e8c2c8437086c28c85791d95086e6558b6d00ce326a0f4c23b0cfa18a4760416182c223ea0a6c965056a23aa089c14301de3c9438d8ba901df0b2c00c8167059603bc00c86b91c8a1afc30282b112f9) (q (ReplayFast.packedGroup 6 0x233206ac0d301aa03b4075402b8cca065c22f802b1e4d03b6148863b01da19d456f89fc81db0cbc39d8dd31d4d03ae34789d5114a201c40280db8522097a06ac0fb13f9034e0b1890c811718ac311808a818304c404840bd87a2133a05cc2911a6d00561488000801f085c00a800f1ec2017a001c003017902ae00181c68147000c24e40998006080204ac00304b1024e0018de2811f000c102408b80060902044c0031aa9021e00184a68107000c206407f80062ef2033c00303fd017e00183d680af000c6634055800603fa028c003029d013e0018c8a809b000c629404780062dd2020c003158900e60018b588067000c57b403180062e52017c003188500b60018b62804f000c58340258006323200fc35d026900060018000800b000c6448c4318360014583401d8abe104413a400d800600346688c55004e2e740698b77003a007c66a8609004a2abc016813b028e026435d402d800631540138b9d01a602dc5bb402780060034668821300060034668801f003a33543048f79016e081200fc039003b000c0068cd118aa331406d8b9d01c62c7402d80331d7e084c07f400d80060074662800d003e2ddc01380df163a016c75f8c86804f000c00f8b77003a331406a8b9c803f000c00e8cc518aa007c06d8b9c803f000c0068045004e2c7400f871e804f000c62a802f003b000c0068027003a30840de8c86803b000c00e8b1d18aa035c5ce802d004a0edc1c78030805b000c62a801d163a06342da800d01ba2ddc015c1ed043d009e001801d163a31540138c2121321c3439c80dd16ee00340168003008a06240c58dc7199632f40c88cd2804f000c00e8b1d18aa035c5ce800d01ba2ddc0228065012e00941db8171190e0e3c0b381110da2030a012c00319aa0b34643401d8006003400f8003004e308400e805b18aa009461b8579040a003401f85b5010604bc18a8337199603bc65e84f501f1009e0018025040a2abc558802a803b000c0128c37001a00fc62a801d173a024c8548c21037e412c0cc8315066e332c65e84f51fa61e0c6b38fd4804b000c62a800d03da2ddc019802500b63afa012c0d31739007e0e48c86803b000c0d3800d18aa007400f80251639007e006801d008a069c2da81ed00fd0076001801d173a31540698b76803b000c006801d163a009c62a801f0409009e0018c550006069c012c1bb18ee332a00ec00d034e00fc38f400d8006300c0068027003a009458e805b040e000c0d38aaf156204bc66581ad0099009600181b518a90076001800d004e081c0128b1d00b63154601813b028e010465e850302d21c243b2801d062a0d047e98cca804b000c02380251841011e001800d041603fa012c003040e31540138c03213219240124039876e0e3a013c003001a00e458e8033040e3a8c0138003001a331401c8b1d0066315410385f1008e300c665803b1d4a0c5419d4047839e3a8a01cc00318aa000c017c0e3198900360018b9d18aa003406b8b1c804b000c0dc81691996011c65e400d8006315400b8c03009e0034028805f184206a47e5870d0e0205a465e8381066e2bec017400d8006013c0068017007631546018025199602040018038809f000c62a804f173900360018c55173a0034027c0db19890036001800d009e070c643404f800600340d38017173a300c61080571f961c343808003076e05a465e8381066e0e3c1fc400d800631545ce8c03009e308402b81a91f961c343808169197a0cdc006404f8006005c01d8c551806022c8258ccb00730c5419b84f7036e3f4c65e878500721c0467f404d984200ae0158c868067000c643402f99a6000c043802d82822f42013c1c318410096001861119a9007e00181af0416308200ec003018100661d883ad0276093a00bc003040d002600f8003865e050c0338017003a00b400180eb1671000e01680a300660134044804f03ee0074001818b1e96412400480250c4a037400c816b002e30bc5dd827118ba3064620808f1aa60b4402a80ed0d8d000e0fb801d0032005c0018009004e037461782710172354a004c01d00ce006400b8af315ae0aec0178dec8007072c0be804f0a2a019c00c801700062bcc56b8aff15da2cdc2ba802f09e217d46f680f906ca0022001c17d009e14540c281cb034e192c0fb8019002e009c06e8aa3185e319460c808f0a3e383c0018c69172602e405583650752025205cc017003230bc00e86d71ace0402016c0a3011207dc00e804d0066019c00c801715962d545c48b5d16a215d40d780b90396061c5c384f10a3e00b407c825b0d8a2e0205cc28d0099028e019804d0112013c0fb801d0032005c0de82852092095c133861d01462d545c48b4b16c215d4076823503c2340a051c04d011206f4019804f1e9600940c581f7017200740338019002e2bcc0518b38817300cc0268089009e06f47a58025031607dc00e8019002e02e406e8c2e817302e4075c0dd18cd02e66f680dd04e1013e0fb804e81470aec6f6404f80ce005c59e8c6b01ba2e32026c067002e2c540a28468806700cc0278067002e013458a404f802e07dc0a58bce809b00cc051801701ba3142019c08903ee18bc00b8143034a00cc13380f48067050c04481f7003a18bc0338019002e00cc5798ad715962ce40178ded06ca0aec7a48c0c8067050c04481f7003a) (ReplayFast.packedGroup 6 0x178c01f83b2802b02f437e400d8002113c0764001801a0054000815e801b003415880151446005c1e4800d09a6285200bc00d116a005c15282a9002a288c72a876f0aaa00cc00680c50192101c0bd8a1c8067003409880a31416003400b82a90176005451184d3142a025c0404017802a288c00688b5089e1a3c098815f138e042400b81a7105641740fc80a70eda1dbc07b806b00da1c94093874b0146282c26984df142a0fd40488291006502461a9848f0262029405980ad06f202442c980bb05aa39341aa8231084a14841314017801a22d44e384d3002a288c50a897107923b246cb8e54802b058c006c0171446003400a8017802e057a06fc5e31cfa0eb405d863f007d037624a8e60805b110c016401f8942007a02bc34700ad034e1728056819b0ba402b40cb8ac6015a063c2e700ad030e19f8056817b116402b40b1861a015a01ac30b00ad005e48b8017138e0a640584017922e00d451488b500fa282c41590390c76287400b84570206368420c800907fe18940c180bc816340bc514401580d20052053c7d7089e0c1a01ac15f122e22d41158a2a801b00d4054800c81370fc402b404d87d6015a023c4b3141e067c48d807d145900be1f28056805b122c2054027805e00b406e802680830d2c02b403987da015a019c0330082013406f80388083038c06e8046806700cc19580e100810266151832880030a4400040978b6a0d5201fc30900ad00ae2ea802a800300fc000405585aa030200bc29101ee05042a083970dd21f0c391868704aa163c0bc80168043116c02b400598be015a001c021000a000c02a408b865e08ca042c32f0d5102061978d1680ff0cbc361407d865e031a03cc32f13d501d619789ec80d30cbc35f4067865e27ca032c32f101d018e197880a80bf0cbc4dd405b865e27a202cc32f1151012619789ee808b0cbc35b403f865e1af201ac32f124d0066197890a80270cbc159400d865e2962003c32f13e9001600283e900063882002c50b000600840478045000a158c0ed40058042175c0b880050442070406940058006008404785d707d201140668059010206240e581c10bae000c02b839500f612cc2f38007000a01ec259803e800f0cbc0068b1100e60a44175400387d2000c30585ff062e3a0406580130936001c0e680848027004c24d8007865e0fa4001860b0bfe0c5c01080670282032c003815d0f1e1c2c2638433042e030c69c81b305420aca009c47907d2000c30585ff0f1e05c471d849b098e10bc21883ad0906121402880490c8e3b8c07882f70c5a0772003c49b07d2000c30584c7085e0d7c2ff8e810a0a008410f81d9074207140e08067028206cc08a807e80073cd400c80f5065e00640b1807b07d2004c59884790132180402b858f095614446b68003006a001c0be81d7050e112c0588079083e016c1b083ff098610fc1d3817480b70fa424d807b095612cc1d6831107a2122431187a5007f0a44197821d05d5001e197807b1662015c38583e9014e01d402d8006806b01ec0098b310b1e00fc053832f00ae1c2c1f4807b00ea00d402dc3cf141e281c0148165045d00fe1f48019013205f401f848500d20f4201fc32f037a01ec1f48013003205f40b1849b0132180438584ab00a204140ba819b083e00fc1d68489087610e4315827b047100fe1978065166235b402b848306c2074401d8215065a065201dc6470679006626183e900262cc402c81630c0200641d6847d0e1638ec01f803b08c20dec02b84ab0282017c03e808b087e018c08d80f300b601fa045c6290c6201fa03ec11f089610fa02fc32f1c76118420f864503660be4145811f1be5016e197828b03aa033410a832d02ad006638580131c7600fc01d860107d20c3c1d3841f00b611dc243801880b70e9c21a84ab093612240a0808a807f0cbc0b98f990cd21fd401487f6807738ec1f48013166218041d983b106220c3c2418361007605cc7cc86690fe500ee21d842f1c76118420f80b303260504061803b0c8e0cf4318403b9afe06ca009c3e9007e00ec79a8601010200fc79a860108c201ec04d8e3b0e1637a41848d9900b6025c24b8163028238ac5d5805f042e004a02fc32f0c0201dc159807c80270cbc2308479083e0454310807f00260a1a01fcf3508c20fa403d8601013203d401f849b010237a46cc83e700b60d84203805e810302047528311076503d6010806681b70cbc35c4075865e01d206acf8500ad034e8078ec50a5a142c1da40a18a8a08b42288073027e3cb4341874480af034c050805713fd028605089fd01522802050c07b0966028202bc057121a035406d40e7814a02b405980e70176030206dc16313f9015e4558a0101b608b402b89bd0532048433540d58592036a02bc05701aa280a02bc0db1402034c05489fd013a03d44fc89f7079603e42da87ad1e56131483782910c76015a07cc0f513f2036c069810b0e560a443d040f59156036c1488a0101a603e407a903913f503e63d080da81eb02a44fe8457013a1cb43978b2f1b2a150407b8d910c5e1a1c2c78193190627da069c0db01a62802077c19d0fad035650080d5121a036c81688aa81ab036c0b180d5140103b6148853c808702dc02140eba076029404440db865e279a06ac27713f9034e06a80d30035035606989fd01aa09dc42b885901b6))) (q (q (ReplayFast.packedGroup 6 0x179c040822d0061004e0038067002600940048001002e004483d8771011a001c009801f003204c400480010146016c0758067000e004c0048001002e004400f801907a60aa405d907b0ef21b8c3b8876700c60194012801501ca132c2c9859900e618ec6da866d0caa1944379401f80ce001c00980090002005c0548010802b019c00380130012000400b801120f61dbc31d80dc8027004c008806700be058c00c809d00b601ec00084a9004a007c010804d0029007e03d80011d0a0092009c02500ce017c28e801300490056013805301aa01d2009cf1b0026127c03a400589361abc0024013804a115482e8f1b0ee2005403a400581360012007c0b70025001e0118151004a001c00f80110fae1dc43b3800f05220a0c41d883704bd003e0118007003e004400680db001e28b44e48001026207ec24780250fae00a450683d30ef21b8c3b78b2f0eda049c07489731782285c015858f02d900ae1aa83b90b6a032c30940298262009422784a108da109c05b8a17079238f404780bb04260bfc01c86168047006c00fc007001e00040b1807b0052011a003c00f0002019c00380178966058c03d8019013a016a003c067000e009422a8f230021003e2f38045001e001c0338025002e004424d81630032384c02d801f0786015200bc02500ce0b8c683400f8bce0114012800f002e08b400e80250036246c24d80470e8e007e0268004802f003c2f38045004a194c116856f0f92005c00ec16301de004200bc01b09360084263804d005e243c2338910801f3c44516822d0f0e272400b800f1231005e012813102c60044683876d17820c8c71e400f905e20cc04f80248013002401b801a8013003c0048025002e28343a3801f003a0f2c502401d807e00bc139400f8092002401b890f045a006c1ea82a68013012401b80250942003c3f08919006a08b400d80b7007600240288485026600742a2807307b617f401587a6803b1284010804d0716007406680228077009407b82910c760e5c84440358b2e012401b8035121e02a4008822d052218ec04c4035804a012405b858f006e003c00d8c83122202840268181071a028c06980f71c9e244a00fc049045a00dc153801a802f0f54024822d054d003e01b801b004a041c024822d001e01cc3a3824900c2285a007c021009a005c0a08139001e085c250838b06b211f41c68e730c6a00dc00f8665095e015c123843e803f39cc01a80b1085a101c067803b007a010a007c017094212bc069804b018e007410b800f086a00d41ef8489003e00ec0f7400f8942003c33284af03f900760638665095e0464058847b087e10042094017894219942578009042e02dc0288017015604cc066802307fe0072024c03700ce00640248011013a016c029804f004a3af402ac06100f1013e010804f01a63fc2029c067004a03dc0a0804f0c760e5c79686f70f8601340698053071a118c0fa404f809e0092029c025020e34f40a98079017600fc313404fa06201d2024c067006e02a400c40378cca1a3c2f38257004a0b0c15782a902c6021405d801100d216d4227905d0e761dcc24187a3006208b45e0842900f2021c1aa805a8063095c34782c3055e058c00883dd0552084c2da802501ce17ec2c7808e80571bbc3a48422804f18e41fd86571c8239e405787ab00d60c6416d83c105fa015a012c8b700b2009c008848f04ee22e483d876f165e0164013800d114600940009083206d009e01280010966058c03d8444804b016445b82c900220094456809d02c621ea012c059059200447d08291004a163c1148686804b02dc02c8291190622bc1e5822d06510076058843e802f11c42408050801b0a44006401381a600e41c6400d801a22dc07d8010801b004c008800d002e042478980bd03f202e407b82971abe36842ea897c802f004c0088053002e042478980bd0262127c12b88390fae07e43bc80f70e66357c02882b9146202cc056829700a9005e008801710f6014c48c87df0fc6097a00bc01113163fd445b40138022123c009881f0d16355c000829705360bb441c40138022123c12b801302621a2c00b88b10212014c3eb81f9014e28843b6876f0ef203dc035806d00e21c94093874b0e66028c15f8a071a4a038c2698a1101220694013401780223d4413088b68027095c00880130886355c251887b1e36022a009c0111162262c4894011944a012400889c5002e25bc00988250cae22cc0d2845502123a3c50d849f003600ac14b82910c7600940278e791b8237440349043146201ac03980d701ee175400e8095004e02f401881371d860472015c1211b1900464598a25002e25bc0098825032e0ab4019891502620aa4064816f00fe18ec81c84750cfa346450d8b6b0022350402880bd1e5a369401580008067054400d40178092089c0d380b50125004e4598a271046209c0248013013e2452009c8b3144a11545138131009220941809039200e1e7c50d84951c7a03240628a09080e028a005c15100360a6411682bd0e56350c3ec80bf01761c9412e872f1b2a1cb43a5843d0242372c096812b08d6118c09487b302a2095c0198df70362112403780d901a2002c50680b7009a2dec00b801280170de41bb84fb05a2002a019c49b01ee014405280a3141a0f541bc837709f60b4401b861f0e6e05dc1704017942e) (ReplayFast.packedGroup 4 0x127c3278dc51385005600980090002005447d822d002f009400e8012802b00040078013004a11540848657045a005407b803b1b821a0c6364015804a004c007800d00023a140b18007002a005c1ea83cb121e24441ac803f1db1005e0078013004a00341168e850042058c24d801712261bf406a8d5f1fe21d343e1810d121d005e5508026802b0004009800d045a00241db81a52035003e00480131392003400781631231003e00980091392002c00980250012272400680070006285c75e80048017000400580248013003c00d800700121d4c00040098012001a007c015000e005c250802502c6004422782a9017604c405180b708da109c07b905d0032285c1e482ff0072003c11b8a1f05b600b200cc02502c6004422780170262028c07b905d072e1dc200ac163002200940008d070ee61e8c00a4017804a004c00b8a0d000e058c008844f20ba123c3b78b2f0df601fa00bc025000e058c008844f079a1dcc3d18015000240ec00382a502c600440098025089e0aa405d83cd0ee61e8c00a800107a61de437180e90ee21d9c3b78b2f0eda049c24681170cca12bc23f867d0cfe17545e080171c9a0ee417e8425087e02f400c841100ee0f7c0ee817f01863c9a00cc02512e625b431c8d0e802f19d40099037142d005600381630026)) (q (ReplayFast.packedGroup 3 0x3c22a80070002005c03e89bf0e8e013400c80d51386124c31c80b70146020c09484850eb6037c6a18d3d138100660098001001e0054012822d020e115407b82911bfd005e0198015804a004c0078007002a005c006865702c601ec0018005121e24448028073122639e4317810e802f0054007802508aa002447d8163002241743b8808d004a004c007845502c6004482e87790dc61dc43b3876f0e961db4093848f026200243ff8007014626fc1e98017044e258c26982b10baa27041a98019014a02cc0568d2901820b6c05d8bf91dee039406582fd084a01ac0208dc5017a270a00cc00f0012001c04480510d5a) (ReplayFast.packedGroup 1 0x980150002002c01280130002003400a800f00fa001c03d8003000a01745024001802a003c00480010152004404e807b137d00060048015004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23686 : (runProg 6 (evenMask 217) (s23686,get4 s23686 0) p23686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h29 h62 h64 h76 h78 h80 h87 h88 h90 h93 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4472 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5722 u29 29) u93 93) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7452 u28 28) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2868⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4929 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1444,(R Z5854 u124 124),Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R Z7732 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R u78 Z492 78),Z5251,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u43 Z1792 43),(R Z6829 u28 28),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2531 49),Z3489⟩,⟨⟨Z925,Z5390,Z925,Z925⟩,⟨Z1982,(R Z7021 u64 64),Z1982,Z1982⟩,(R u113 Z2713 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4532 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5742 u29 29) u93 93),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2213 43),Z7535,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4965 u22 22) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1594 u23 23) u29 29),(R Z6471 u88 88),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7755 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3241⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5270,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1856,Z6856,Z1856,Z1856⟩,(R u49 Z2588 49),Z3557⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2022,Z7159,Z2022,Z2022⟩,Z2770,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4560,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1312 26),Z5767,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2242,(R (R Z7642 u64 64) u88 88),Z2242,Z2242⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u8 Z307 8),(R (R Z5018 u76 76) u124 124),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1652,(R Z6719 u88 88),Z1652,Z1652⟩,⟨(R u80 Z2479 80),(R Z7781 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3317⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5292,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1882,(R Z6891 u28 28),Z1882,Z1882⟩,Z2639,Z3649⟩,⟨⟨Z1019,(R (R Z5656 u29 29) u93 93),Z1019,Z1019⟩,⟨Z2054,Z7246,Z2054,Z2054⟩,(R Z2811 u23 23),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4639 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1383 u28 28),Z5792,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),(R Z7676 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u8 Z369 8),(R (R Z5044 u76 76) u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1755,Z6788,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z7806,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3395⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z5319 u22 22),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u109 Z1931 109),(R Z6991 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2670,Z3715⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5695 u124 124),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2077,(R Z7401 u28 28),Z2077,Z2077⟩,(R u87 Z2832 87),(R (R Z4210 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1185 87),(R (R Z5727 u29 29) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2176,(R Z7467 u64 64),Z2176,Z2176⟩,Z2874⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4934 u76 76) u124 124),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5861 u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2328 109),(R Z7738 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨(R u43 Z522 43),Z5257,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1815 107),(R Z6840 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2551 113),Z3496⟩,⟨⟨(R Z933 u90 90),Z5403,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1990,(R Z7033 u64 64),Z1990,Z1990⟩,(R u113 Z2725 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4536 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,(R (R (R Z5747 u29 29) u93 93) u124 124),Z1219,Z1219⟩,⟨(R u43 Z2224 43),(R Z7563 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z260 8),(R (R (R Z5002 u29 29) u76 76) u93 93),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1607 87),(R Z6530 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7762 u28 28) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3261⟩,⟨⟨Z618,(R Z5274 u124 124),Z618,Z618⟩,⟨Z1864,Z6863,Z1864,Z1864⟩,(R u113 Z2603 113),Z3613⟩,⟨⟨Z990,(R (R Z5478 u22 22) u124 124),Z990,Z990⟩,⟨Z2038,(R Z7192 u28 28),Z2038,Z2038⟩,Z2779,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4576,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1316 26),(R Z5771 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2246 43),(R (R Z7646 u28 28) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u87 Z343 87),(R Z5025 u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u80 Z1663 80),Z6729,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2490 49),(R Z7786 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5297,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1886,Z6911,Z1886,Z1886⟩,Z2647,Z3658⟩,⟨⟨Z1029,(R (R (R Z5660 u29 29) u93 93) u124 124),Z1029,Z1029⟩,⟨(R u8 Z2058 8),(R Z7251 u28 28),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2816,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4681 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,Z5807,Z1389,Z1389⟩,⟨(R u45 Z2309 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5055 u76 76) u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1770,Z6800,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z7832 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5365 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1950,(R Z6996 u28 28),Z1950,Z1950⟩,Z2677,Z3733⟩,⟨⟨(R Z1093 u93 93),(R (R Z5709 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2083,(R Z7432 u88 88),Z2083,Z2083⟩,Z2841,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4520 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1189 87),(R (R Z5732 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2197,Z7490,Z2197,Z2197⟩,Z2883⟩,⟨⟨(R u1 Z201 1),(R Z4948 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z6008,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u45 Z2334 45),(R Z7743 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3226⟩,⟨⟨(R u107 Z551 107),(R (R Z5261 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1828 107),(R Z6844 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2555 113),Z3506⟩,⟨⟨(R Z958 u23 23),(R Z5412 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1994,(R Z7112 u88 88),Z1994,Z1994⟩,(R u62 Z2736 62),Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4542 u29 29) u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,Z5756,Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R Z7578 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 Z2947 62)⟩,⟨⟨Z283,(R (R (R Z5006 u29 29) u76 76) u93 93),Z283,Z283⟩,⟨(R u87 Z1618 87),Z6588,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7766 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3299⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5280,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1870,Z6871,Z1870,Z1870⟩,(R u113 Z2613 113),Z3618⟩,⟨⟨Z996,(R Z5493 u22 22),Z996,Z996⟩,⟨Z2046,(R Z7214 u64 64),Z2046,Z2046⟩,(R Z2785 u126 126),Z3861⟩⟩,⟨⟨⟨Z88,Z4592,Z88,Z88⟩,⟨(R u26 Z1326 26),Z5778,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2250 43),(R (R (R Z7651 u28 28) u64 64) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u8 Z354 8),(R (R Z5033 u76 76) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6747 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z7791,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨Z724,Z5302,Z724,Z724⟩,⟨Z1890,(R Z6958 u64 64),Z1890,Z1890⟩,Z2651,Z3680⟩,⟨⟨(R Z1036 u88 88),(R Z5669 u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2063,Z7261,Z2063,Z2063⟩,(R u87 Z2820 87),Z3884⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4700 u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1394,Z5828,Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R Z7691 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z5210 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1775,Z6812,Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R Z7842 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5369 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1960,(R (R Z7000 u28 28) u64 64),Z1960,Z1960⟩,Z2681,Z3760⟩,⟨⟨Z1129,(R (R Z5713 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2092,Z7442,Z2092,Z2092⟩,Z2850,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4524 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1193 87),(R (R Z5737 u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2204,(R (R Z7511 u64 64) u88 88),Z2204,Z2204⟩,(R Z2891 u88 88)⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4955 u22 22) u29 29) u76 76) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1578,Z6326,Z1578,Z1578⟩,⟨(R u109 Z2357 109),(R Z7750 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5265 u29 29) u93 93) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1841,Z6850,Z1841,Z1841⟩,(R u49 Z2576 49),Z3525⟩,⟨⟨(R u87 Z968 87),(R (R (R Z5456 u22 22) u29 29) u93 93),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2017,(R Z7131 u28 28),Z2017,Z2017⟩,(R u62 Z2751 62),Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4550 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5761,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2238 107),(R Z7604 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5011 u29 29) u76 76) u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6600 u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7776,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5285,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1877,(R Z6880 u64 64),Z1877,Z1877⟩,Z2626,Z3633⟩,⟨⟨Z1005,(R (R Z5507 u22 22) u124 124),Z1005,Z1005⟩,⟨Z2050,(R Z7236 u88 88),Z2050,Z2050⟩,Z2793,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R Z5783 u124 124),Z1371,Z1371⟩,⟨(R u107 Z2270 107),(R (R Z7659 u64 64) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u8 Z360 8),(R (R Z5039 u76 76) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6779,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7796 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨(R Z749 u16 16),(R Z5307 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1918 109),(R Z6973 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2661,Z3688⟩,⟨⟨(R Z1041 u88 88),Z5682,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u8 Z2067 8),(R Z7282 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2827,(R (R (R Z4079 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z165,(R Z4925 u76 76),Z165,Z165⟩,⟨Z1409,(R Z5840 u124 124),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z7703,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z463,(R Z5221 u22 22),Z463,Z463⟩,⟨Z1781,(R Z6823 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R Z7850 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨Z883,Z5382,Z883,Z883⟩,⟨Z1967,(R Z7008 u64 64),Z1967,Z1967⟩,(R u49 Z2694 49),Z3764⟩,⟨⟨Z1139,(R (R Z5718 u29 29) u93 93),Z1139,Z1139⟩,⟨(R Z2101 u72 72),(R Z7447 u28 28),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2859,(R (R (R Z4326 u22 22) u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4474,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1144 u88 88),(R (R Z5724 u29 29) u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7457,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2869⟩,⟨⟨(R Z190 u72 72),(R Z4930 u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5856,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2325 109),(R Z7733 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u78 Z503 78),Z5252,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u43 Z1801 43),Z6833,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2532 49),Z3491⟩,⟨⟨(R Z930 u90 90),Z5392,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1983,Z7025,Z1983,Z1983⟩,(R u113 Z2714 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4533 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5743 u29 29) u93 93),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2214 43),Z7537,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4991 u29 29) u76 76) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z6492 u64 64) u88 88),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7757 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3252⟩,⟨⟨(R Z589 u28 28),Z5271,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,(R u49 Z2590 49),Z3564⟩,⟨⟨(R u87 Z980 87),(R (R (R (R Z5461 u22 22) u29 29) u93 93) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2025,(R Z7162 u64 64),Z2025,Z2025⟩,Z2772,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1313 26),Z5768,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2243 43),(R (R Z7643 u28 28) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u8 Z309 8),(R Z5020 u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u80 Z1654 80),(R Z6721 u28 28),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u80 Z2480 80),Z7782,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3318⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5293,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1883,Z6895,Z1883,Z1883⟩,Z2642,Z3652⟩,⟨⟨Z1023,(R (R Z5657 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2055,(R Z7247 u64 64),Z2055,Z2055⟩,(R Z2812 u23 23),Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4640 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1384 u28 28),(R Z5793 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2301 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u8 Z372 8),(R (R Z5048 u76 76) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1756,(R Z6792 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7807 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3399⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5352 u29 29) u93 93),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1939,(R Z6992 u28 28),Z1939,Z1939⟩,Z2673,Z3716⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5697,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2078,Z7406,Z2078,Z2078⟩,(R u87 Z2833 87),(R (R Z4211 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4513 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1186 87),(R (R Z5728 u29 29) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2177,(R Z7478 u64 64),Z2177,Z2177⟩,Z2877⟩,⟨⟨(R u1 Z195 1),(R Z4936 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5863 u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7739 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u43 Z525 43),(R (R Z5258 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1818 107),(R Z6841 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2552 113),Z3498⟩,⟨⟨(R Z934 u90 90),Z5407,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1991,(R Z7035 u64 64),Z1991,Z1991⟩,(R u113 Z2726 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4538 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1220 8),(R (R Z5749 u29 29) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2225 43),(R Z7566 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z5003 u29 29) u76 76) u93 93),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1615 87),(R Z6532 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7763 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3262⟩,⟨⟨(R u45 Z631 45),Z5276,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1866,(R Z6868 u64 64),Z1866,Z1866⟩,(R u113 Z2604 113),Z3614⟩,⟨⟨Z992,(R Z5480 u22 22),Z992,Z992⟩,⟨Z2041,Z7193,Z2041,Z2041⟩,(R Z2781 u126 126),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4580 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1317 26),Z5773,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2247 43),(R (R Z7647 u28 28) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u87 Z345 87),(R (R Z5026 u76 76) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u80 Z1667 80),(R Z6730 u64 64),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u49 Z2495 49),Z7787,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3325⟩,⟨⟨(R u78 Z714 78),Z5298,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1887,(R Z6916 u64 64),Z1887,Z1887⟩,Z2648,Z3672⟩,⟨⟨Z1030,(R (R Z5662 u29 29) u93 93),Z1030,Z1030⟩,⟨(R u8 Z2059 8),(R Z7253 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u87 Z2817 87),Z3881⟩⟩,⟨⟨⟨Z141,(R Z4683 u124 124),Z141,Z141⟩,⟨Z1390,Z5813,Z1390,Z1390⟩,⟨(R u45 Z2310 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z406,(R (R Z5197 u29 29) u93 93),Z406,Z406⟩,⟨Z1771,Z6801,Z1771,Z1771⟩,⟨(R u113 Z2520 113),(R Z7836 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5366 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1955,(R Z6997 u28 28),Z1955,Z1955⟩,(R Z2678 u124 124),Z3756⟩,⟨⟨Z1126,(R (R Z5710 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2086,(R (R Z7433 u64 64) u88 88),Z2086,Z2086⟩,Z2843,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4521 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1190 87),(R (R Z5733 u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2201,(R Z7500 u64 64),Z2201,Z2201⟩,(R Z2888 u88 88)⟩,⟨⟨(R u1 Z206 1),(R (R Z4949 u76 76) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u78 Z1559 78),(R Z6098 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7745 u28 28),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z5262 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1833,(R Z6846 u28 28),Z1833,Z1833⟩,(R u113 Z2556 113),Z3517⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5443 u22 22) u29 29) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1995,(R (R Z7117 u64 64) u88 88),Z1995,Z1995⟩,(R u62 Z2742 62),Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4543 u29 29) u93 93) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1258 26),Z5757,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2230 107),(R Z7595 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2949⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5007 u29 29) u76 76) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1621 u93 93),(R Z6597 u64 64),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2435,(R (R Z7768 u28 28) u64 64),Z2435,Z2435⟩,Z3310⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5281,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1873,Z6872,Z1873,Z1873⟩,(R u113 Z2614 113),Z3619⟩,⟨⟨Z999,(R (R Z5496 u22 22) u124 124),Z999,Z999⟩,⟨Z2047,(R Z7217 u28 28),Z2047,Z2047⟩,(R Z2786 u126 126),Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4604,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1327 26),Z5779,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2251 43),(R Z7654 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u8 Z356 8),(R Z5035 u76 76),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6754 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z7792,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩,⟨⟨(R Z746 u16 16),Z5303,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1892 45),(R Z6961 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2653,Z3682⟩,⟨⟨(R Z1037 u88 88),Z5672,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u8 Z2064 8),Z7263,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2821,Z3885⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4712 u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1395,Z5831,Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R Z7693 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1778,(R Z6817 u64 64),Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R Z7845 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3445⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5370 u29 29) u93 93) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,Z7001,Z1962,Z1962⟩,(R u49 Z2682 49),Z3761⟩,⟨⟨Z1130,(R (R (R Z5714 u29 29) u93 93) u124 124),Z1130,Z1130⟩,⟨(R Z2097 u72 72),(R Z7443 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2852,(R (R Z4270 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4526 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1194 87),(R (R Z5738 u29 29) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2205,(R Z7522 u28 28),Z2205,Z2205⟩,(R Z2892 u88 88)⟩,⟨⟨(R u65 Z226 65),(R (R Z4959 u22 22) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1579,Z6328,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7751 u28 28),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3237⟩,⟨⟨(R Z559 u76 76),(R (R Z5267 u29 29) u93 93),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1849,Z6851,Z1849,Z1849⟩,(R u49 Z2577 49),Z3545⟩,⟨⟨(R u87 Z969 87),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2018,(R Z7135 u28 28),Z2018,Z2018⟩,(R Z2757 u22 22),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4551 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5763,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2239 107),(R Z7617 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨Z300,(R Z5013 u76 76),Z300,Z300⟩,⟨(R (R Z1649 u16 16) u64 64),Z6666,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7777,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z5287,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1879,(R Z6882 u64 64),Z1879,Z1879⟩,Z2628,Z3635⟩,⟨⟨Z1008,(R (R Z5653 u29 29) u93 93),Z1008,Z1008⟩,⟨Z2051,(R (R Z7237 u64 64) u88 88),Z2051,Z2051⟩,Z2795,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1377,Z5785,Z1377,Z1377⟩,⟨(R u107 Z2273 107),(R Z7665 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u8 Z363 8),(R Z5041 u76 76),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1731,(R Z6781 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z7797,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3378⟩,⟨⟨(R u80 Z752 80),Z5309,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u109 Z1924 109),(R Z6976 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2664,Z3707⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5686,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u8 Z2068 8),(R Z7289 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u87 Z2828 87),(R (R (R Z4080 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z177,(R (R (R Z4926 u29 29) u76 76) u93 93),Z177,Z177⟩,⟨Z1410,Z5843,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z7704 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u26 Z473 26),(R (R Z5247 u29 29) u93 93),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1782,(R Z6824 u88 88),Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R Z7851 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R Z906 u22 22),Z5385,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1970,Z7010,Z1970,Z1970⟩,(R u49 Z2700 49),Z3767⟩,⟨⟨Z1140,(R (R Z5719 u29 29) u93 93),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7448 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2864 u64 64),(R Z4337 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4477,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),(R (R Z5725 u29 29) u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2155,Z7459,Z2155,Z2155⟩,Z2871⟩,⟨⟨(R Z191 u76 76),(R Z4931 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5857 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2326 109),(R Z7736 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5253,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u43 Z1802 43),(R Z6838 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2549 113),Z3493⟩,⟨⟨(R Z931 u90 90),Z5393,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1985,(R Z7026 u64 64),Z1985,Z1985⟩,(R u113 Z2718 113),Z3794⟩⟩,⟨⟨⟨Z35,(R (R Z4534 u29 29) u93 93),Z35,Z35⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5744 u29 29) u93 93) u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2222 43),(R Z7538 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z247,(R Z4993 u76 76),Z247,Z247⟩,⟨(R u87 Z1603 87),(R Z6494 u28 28),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7759 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3258⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5272,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,(R u49 Z2591 49),Z3572⟩,⟨⟨Z986,(R (R (R Z5463 u22 22) u29 29) u93 93),Z986,Z986⟩,⟨Z2032,(R Z7172 u64 64),Z2032,Z2032⟩,Z2773,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1314 26),Z5769,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2244 43),(R (R Z7644 u28 28) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u87 Z340 87),(R Z5021 u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u80 Z1657 80),Z6722,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u80 Z2481 80),Z7783,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3320⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5294,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1884,(R Z6900 u64 64),Z1884,Z1884⟩,Z2645,Z3654⟩,⟨⟨Z1024,(R (R Z5658 u29 29) u93 93),Z1024,Z1024⟩,⟨(R u8 Z2056 8),(R Z7248 u28 28),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2813 u23 23),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4676,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1387,Z5795,Z1387,Z1387⟩,⟨(R u45 Z2306 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5051 u76 76) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1768,(R Z6794 u88 88),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z7817 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3417⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5363 u29 29) u93 93),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1943,(R Z6993 u28 28),Z1943,Z1943⟩,(R Z2675 u124 124),Z3718⟩,⟨⟨(R u87 Z1071 87),Z5701,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2080,(R (R Z7424 u28 28) u88 88),Z2080,Z2080⟩,Z2834,(R (R Z4212 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4514 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2178,(R Z7485 u64 64),Z2178,Z2178⟩,Z2878⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4941 u29 29) u76 76) u93 93),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5870 u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z7740 u28 28) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5259 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u107 Z1819 107),(R Z6842 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2553 113),Z3500⟩,⟨⟨Z936,Z5408,Z936,Z936⟩,⟨Z1992,(R Z7036 u64 64),Z1992,Z1992⟩,Z2731,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4540 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1221 8),(R (R (R Z5751 u29 29) u93 93) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2227 107),(R (R Z7568 u28 28) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2942⟩,⟨⟨(R u78 Z281 78),(R (R (R Z5004 u29 29) u76 76) u93 93),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1616 87),(R Z6562 u28 28),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7764 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3263⟩,⟨⟨(R u45 Z633 45),Z5277,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1867,Z6869,Z1867,Z1867⟩,(R u113 Z2605 113),Z3615⟩,⟨⟨Z993,(R Z5484 u22 22),Z993,Z993⟩,⟨Z2043,Z7200,Z2043,Z2043⟩,(R Z2782 u126 126),Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4586,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1324 26),Z5775,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2248 43),(R (R Z7648 u28 28) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u87 Z346 87),(R Z5028 u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u80 Z1670 80),(R Z6736 u88 88),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2500 49),Z7789,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3326⟩,⟨⟨(R u78 Z716 78),Z5299,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1888,Z6940,Z1888,Z1888⟩,Z2649,Z3674⟩,⟨⟨Z1031,Z5664,Z1031,Z1031⟩,⟨Z2060,(R Z7255 u28 28),Z2060,Z2060⟩,Z2818,Z3882⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4684 u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1392,Z5818,Z1392,Z1392⟩,⟨(R u45 Z2311 45),(R Z7688 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u1 Z414 1),Z5203,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1772,(R Z6805 u64 64),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z7839 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3436⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5367 u29 29) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,(R Z6998 u28 28),Z1956,Z1956⟩,(R Z2679 u124 124),Z3758⟩,⟨⟨Z1127,(R (R Z5711 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2087,(R Z7434 u28 28),Z2087,Z2087⟩,Z2844,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4522 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1191 87),(R (R Z5734 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2202,(R (R Z7502 u28 28) u88 88),Z2202,Z2202⟩,(R Z2889 u88 88)⟩,⟨⟨(R u1 Z211 1),(R Z4951 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z6232 u64 64),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7747 u28 28) u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5263 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1837,(R (R Z6847 u28 28) u64 64),Z1837,Z1837⟩,(R u113 Z2557 113),Z3519⟩,⟨⟨Z960,(R (R (R Z5454 u22 22) u29 29) u93 93),Z960,Z960⟩,⟨Z1996,(R Z7128 u28 28),Z1996,Z1996⟩,(R u62 Z2745 62),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4544 u29 29) u93 93) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1280 u29 29),(R Z5758 u124 124),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u107 Z2232 107),(R (R Z7596 u28 28) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 (R u26 Z2953 26) 62)⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5008 u29 29) u76 76) u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1625,(R Z6598 u64 64),Z1625,Z1625⟩,⟨(R Z2456 u64 64),Z7770,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5282 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1875,(R Z6873 u64 64),Z1875,Z1875⟩,(R u113 Z2616 113),Z3620⟩,⟨⟨Z1001,(R Z5498 u22 22),Z1001,Z1001⟩,⟨Z2048,(R Z7226 u64 64),Z2048,Z2048⟩,Z2787,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4608,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z5780 u124 124),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2252 43),(R Z7656 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u8 Z357 8),(R Z5036 u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7793 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R Z5304 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1899 45),(R Z6970 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2654,Z3683⟩,⟨⟨(R Z1038 u88 88),Z5675,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u8 Z2065 8),(R Z7264 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u87 Z2822 87),Z3886⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4720,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1407,(R Z5832 u124 124),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z7695 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨Z455,(R Z5216 u22 22),Z455,Z455⟩,⟨Z1779,(R (R Z6819 u28 28) u88 88),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z7847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5372 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1964,Z7003,Z1964,Z1964⟩,(R u49 Z2688 49),Z3762⟩,⟨⟨Z1131,(R (R Z5716 u29 29) u93 93),Z1131,Z1131⟩,⟨(R Z2099 u72 72),(R Z7444 u28 28),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2853,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4528 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5739 u29 29) u93 93),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2206,(R Z7526 u28 28),Z2206,Z2206⟩,Z2893⟩,⟨⟨(R u65 Z227 65),(R (R Z4962 u22 22) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1582,(R Z6346 u64 64),Z1582,Z1582⟩,⟨(R u109 Z2360 109),(R Z7752 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3238⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5268,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1850,Z6852,Z1850,Z1850⟩,(R u49 Z2578 49),Z3551⟩,⟨⟨Z970,(R (R (R Z5458 u22 22) u29 29) u93 93),Z970,Z970⟩,⟨Z2020,Z7141,Z2020,Z2020⟩,Z2763,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1304 u90 90),Z5764,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2240 107),(R Z7632 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u8 Z304 8),(R Z5014 u76 76),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6710 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7778,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5288,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1880,(R Z6883 u64 64),Z1880,Z1880⟩,Z2633,Z3639⟩,⟨⟨Z1017,(R (R Z5654 u29 29) u93 93),Z1017,Z1017⟩,⟨Z2052,(R Z7238 u28 28),Z2052,Z2052⟩,(R Z2809 u23 23),Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4636,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1381 u28 28),(R Z5787 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7672 u64 64) u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u8 Z365 8),(R Z5042 u76 76),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1742,(R Z6783 u28 28),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z7798,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3380⟩,⟨⟨(R u80 Z758 80),(R Z5311 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u109 Z1925 109),(R (R Z6981 u64 64) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2666,Z3708⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5688,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u8 Z2069 8),(R Z7292 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2830,(R (R Z4110 u76 76) u124 124)⟩⟩,⟨⟨⟨Z183,(R Z4927 u76 76),Z183,Z183⟩,⟨Z1411,(R Z5847 u124 124),Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R Z7722 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u26 Z475 26),Z5248,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1784,(R Z6827 u88 88),Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z7852 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨Z921,Z5386,Z921,Z921⟩,⟨Z1972,Z7014,Z1972,Z1972⟩,(R u113 Z2708 113),Z3769⟩,⟨⟨Z1141,(R (R Z5720 u29 29) u93 93),Z1141,Z1141⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7449 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2866 u64 64),(R Z4338 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4479,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1147 u88 88),(R (R Z5726 u29 29) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,(R Z7460 u64 64),Z2175,Z2175⟩,Z2872⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4933 u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5859,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2327 109),(R Z7737 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R u43 Z519 43),(R Z5255 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1807,(R Z6839 u28 28),Z1807,Z1807⟩,(R u113 Z2550 113),Z3495⟩,⟨⟨Z932,(R Z5400 u124 124),Z932,Z932⟩,⟨Z1988,(R Z7030 u64 64),Z1988,Z1988⟩,(R u113 Z2719 113),Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4535 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1218 8),(R (R Z5746 u29 29) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2223 43),(R Z7551 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u8 Z251 8),(R (R Z4999 u76 76) u124 124),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1605,Z6510,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7761 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3260⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5273,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1862,(R Z6862 u64 64),Z1862,Z1862⟩,(R u113 Z2602 113),Z3609⟩,⟨⟨Z989,(R Z5473 u22 22),Z989,Z989⟩,⟨Z2035,Z7191,Z2035,Z2035⟩,Z2776,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1315 26),Z5770,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2245 43),(R (R Z7645 u28 28) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u87 Z342 87),(R Z5023 u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u80 Z1661 80),Z6725,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨Z2482,Z7785,Z2482,Z2482⟩,Z3321⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5295 u124 124),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1885,(R Z6907 u28 28),Z1885,Z1885⟩,Z2646,Z3656⟩,⟨⟨Z1025,(R (R Z5659 u29 29) u93 93),Z1025,Z1025⟩,⟨Z2057,(R Z7250 u28 28),Z2057,Z2057⟩,Z2815,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R Z5804 u124 124),Z1388,Z1388⟩,⟨(R u45 Z2308 45),(R (R Z7684 u64 64) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5053 u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1769,(R Z6796 u28 28),Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R Z7822 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3432⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5364 u29 29) u93 93),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1949,(R Z6995 u28 28),Z1949,Z1949⟩,(R Z2676 u124 124),Z3719⟩,⟨⟨(R u87 Z1072 87),(R (R Z5708 u29 29) u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2081,(R Z7429 u88 88),Z2081,Z2081⟩,Z2840,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4515 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1188 87),(R (R Z5731 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2195,(R Z7488 u64 64),Z2195,Z2195⟩,Z2880⟩,⟨⟨(R u1 Z200 1),(R Z4947 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1519,Z6006,Z1519,Z1519⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7742 u28 28),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3211⟩,⟨⟨(R u43 Z531 43),(R (R Z5260 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u107 Z1827 107),(R Z6843 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2554 113),Z3501⟩,⟨⟨(R Z957 u23 23),(R Z5409 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1993,(R (R Z7108 u28 28) u88 88),Z1993,Z1993⟩,Z2734,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4541 u29 29) u93 93) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5753,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2228 107),(R (R Z7577 u64 64) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2946⟩,⟨⟨(R u78 Z282 78),(R (R (R Z5005 u29 29) u76 76) u93 93),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1617,Z6586,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7765 u28 28) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3298⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z5278,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1869,Z6870,Z1869,Z1869⟩,(R u113 Z2612 113),Z3616⟩,⟨⟨Z995,(R (R Z5491 u22 22) u124 124),Z995,Z995⟩,⟨Z2044,(R Z7201 u64 64),Z2044,Z2044⟩,(R Z2784 u126 126),Z3860⟩⟩,⟨⟨⟨Z87,Z4588,Z87,Z87⟩,⟨(R u26 Z1325 26),(R Z5776 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2249 43),(R (R Z7650 u28 28) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2999⟩,⟨⟨(R Z348 u72 72),(R Z5032 u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1673 u88 88),Z6742,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2505 49),(R Z7790 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩,⟨⟨(R u78 Z722 78),(R Z5300 u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1889,(R Z6945 u64 64),Z1889,Z1889⟩,Z2650,Z3677⟩,⟨⟨Z1035,Z5666,Z1035,Z1035⟩,⟨(R u8 Z2062 8),(R (R Z7256 u28 28) u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2819,Z3883⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4696,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1393,Z5819,Z1393,Z1393⟩,⟨(R u45 Z2312 45),(R Z7690 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u1 Z417 1),Z5207,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1774,(R Z6808 u28 28),Z1774,Z1774⟩,⟨Z2522,(R Z7841 u64 64),Z2522,Z2522⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5368 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1959,(R Z6999 u28 28),Z1959,Z1959⟩,(R Z2680 u124 124),Z3759⟩,⟨⟨Z1128,(R (R Z5712 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2089,Z7435,Z2089,Z2089⟩,Z2847,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4523 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1192 87),(R (R (R Z5735 u29 29) u93 93) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2203,(R Z7507 u88 88),Z2203,Z2203⟩,(R Z2890 u88 88)⟩,⟨⟨(R u65 Z221 65),(R (R Z4954 u22 22) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1572,(R Z6310 u28 28),Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z7749 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5264 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1840,Z6849,Z1840,Z1840⟩,(R u113 Z2558 113),Z3521⟩,⟨⟨(R u87 Z967 87),(R (R (R Z5455 u22 22) u29 29) u93 93),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2008,(R Z7129 u28 28),Z2008,Z2008⟩,(R u62 Z2748 62),Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4549 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,Z5760,Z1296,Z1296⟩,⟨(R u107 Z2234 107),Z7601,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u62 Z2957 62)⟩,⟨⟨(R u78 Z293 78),(R (R (R (R Z5009 u29 29) u76 76) u93 93) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1627,(R Z6599 u64 64),Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R Z7775 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u109 Z657 109),Z5284,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1876,(R Z6877 u64 64),Z1876,Z1876⟩,(R u113 Z2617 113),Z3632⟩,⟨⟨Z1002,(R (R Z5503 u22 22) u124 124),Z1002,Z1002⟩,⟨Z2049,(R (R Z7228 u28 28) u88 88),Z2049,Z2049⟩,Z2790,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4617,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1360,Z5782,Z1360,Z1360⟩,⟨(R u107 Z2269 107),(R Z7658 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u8 Z359 8),(R Z5038 u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6763 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7795 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3372⟩,⟨⟨(R Z748 u16 16),Z5306,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1904 45),(R (R Z6972 u28 28) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2660,Z3684⟩,⟨⟨(R Z1040 u88 88),Z5679,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2066,(R Z7271 u64 64),Z2066,Z2066⟩,(R u87 Z2823 87),(R (R (R Z4077 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z4922 u22 22) u76 76),Z161,Z161⟩,⟨Z1408,Z5834,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R (R Z7696 u28 28) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z459,(R (R Z5219 u22 22) u124 124),Z459,Z459⟩,⟨Z1780,(R Z6820 u88 88),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z7848 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5373,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1965,Z7005,Z1965,Z1965⟩,(R u49 Z2692 49),Z3763⟩,⟨⟨Z1138,(R (R Z5717 u29 29) u93 93),Z1138,Z1138⟩,⟨(R Z2100 u72 72),(R Z7445 u28 28),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2856,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4530 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5740 u29 29) u93 93) u124 124),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2212 43),(R (R Z7530 u28 28) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4963 u22 22) u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1591,(R Z6348 u64 64),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7753 u28 28) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3239⟩,⟨⟨(R Z587 u16 16),Z5269,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,(R Z6855 u64 64),Z1853,Z1853⟩,(R u49 Z2579 49),Z3555⟩,⟨⟨Z971,(R (R (R Z5459 u22 22) u29 29) u93 93),Z971,Z971⟩,⟨Z2021,(R Z7144 u64 64),Z2021,Z2021⟩,Z2764,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4558,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5765 u124 124),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2241 107),(R (R Z7633 u28 28) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (R u26 Z2964 26) 62)⟩,⟨⟨(R u8 Z305 8),(R Z5017 u76 76),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6713,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2477 80),Z7780,(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u78 Z703 78),(R Z5289 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1881,(R Z6889 u88 88),Z1881,Z1881⟩,Z2636,Z3641⟩,⟨⟨Z1018,(R (R Z5655 u29 29) u93 93),Z1018,Z1018⟩,⟨(R u8 Z2053 8),Z7239,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2810 u23 23),Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4637 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1382 u28 28),Z5791,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2299 45),(R Z7674 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u8 Z366 8),(R Z5043 u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1754,Z6787,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z7803,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3392⟩,⟨⟨Z776,(R (R (R Z5316 u22 22) u29 29) u93 93),Z776,Z776⟩,⟨(R u109 Z1930 109),(R Z6982 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2667,Z3713⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5693,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2076,(R Z7399 u88 88),Z2076,Z2076⟩,(R u87 Z2831 87),(R (R Z4209 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4928 u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1412,Z5849,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z7729 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z481 u14 14),Z5250,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u43 Z1789 43),(R (R Z6828 u64 64) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2530 49),Z3488⟩,⟨⟨Z922,Z5389,Z922,Z922⟩,⟨Z1981,(R Z7015 u64 64),Z1981,Z1981⟩,(R u113 Z2712 113),Z3773⟩,⟨⟨(R Z1142 u88 88),(R (R Z5721 u29 29) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7451 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2867,(R (R Z4470 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23686 ok23686)
