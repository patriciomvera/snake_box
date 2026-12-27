import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26101 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 98966985670684) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 7600896320263237877800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5704851525) (lf 7674638246268285353998) (lf 5704851525) (lf 5704851525)) (lf 140203773452495)) (node (node (lf 92918464454789) (lf 7600743184681767469072) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884139) (lf 950350789967396872) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071971074416656582) (lf 15570796648) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1720444884831944766)) (node (node (lf 26939175854093) (lf 7379409281792660979736) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 15839420600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385241) (lf 9002947950159027896362) (lf 5973385241) (lf 5973385241)) (lf 3309867)) (node (node (lf 10330573011789929414664) (lf 1144013269854748700) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 1062977064535916552) (lf 105015911276715) (lf 105015911276715)) (node (lf 7047258149) (lf 140753461805166) (lf 7047258149) (lf 7047258149)) (lf 3260771))) (node (node (node (lf 1089541) (lf 139651063988252) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 7822230229749414133804) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 1044938477575929876) (lf 13893165191) (lf 13893165191)) (lf 16846332147)) (node (node (lf 2885804043) (lf 6862900443329807499280) (lf 2885804043) (lf 2885804043)) (node (lf 11879669903) (lf 950350790772703252) (lf 11879669903) (lf 11879669903)) (node (lf 14027448521) (lf 15839592552) (lf 14027448521) (lf 14027448521)) (lf 3285391)) (node (node (lf 114908697043081) (lf 9371720692151699734552) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447603) (lf 1071972722542493758) (lf 103916265447603) (lf 103916265447603)) (node (lf 614427) (lf 7674728336952530599984) (lf 614427) (lf 614427)) (lf 3391803)) (node (node (lf 1269787) (lf 6346436652957855711262) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 127552744914956) (lf 105565801316524) (lf 105565801316524)) (node (lf 6912794663) (lf 1153052360450097232) (lf 6912794663) (lf 6912794663)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 927840490224205876) (lf 11074183301) (lf 11074183301)) (node (lf 128105521225897) (lf 7600896326860307644468) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 17181212708) (lf 128106595147913) (lf 128106595147913)) (lf 134706416484532)) (node (node (lf 80999653353768227677749252) (lf 9371720687753653223440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040386703) (lf 14161526846) (lf 16040386703) (lf 16040386703)) (node (lf 12544182333624451366932) (lf 846773497975144484) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3490065)) (node (node (lf 15944596496389) (lf 7600959361861928157208) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859460757) (lf 1152999579059339272) (lf 134702859460757) (lf 134702859460757)) (node (lf 778271) (lf 129754990002226) (lf 778271) (lf 778271)) (lf 3457353)) (node (node (lf 1302559) (lf 7379508364282998194206) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 8560081960708442816524) (lf 17114341567) (lf 17114341567)) (lf 128108608430249) (lf 3473791))) (node (node (node (lf 11208417415) (lf 954870336271843392) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 9371810782835944980538) (lf 12550758539) (lf 12550758539)) (node (lf 1053955576127045770) (lf 12349489202) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8523833459)) (node (node (lf 9731956875) (lf 9371873810140984098832) (lf 9731956875) (lf 9731956875)) (node (lf 11215908654132547092496) (lf 116011094556710) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 581655) (lf 1153049058962374692) (lf 581655) (lf 581655)) (lf 3473695)) (node (node (lf 954862087250813060) (lf 864783491727163420) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565532881064) (lf 6494001586253917896712) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892581) (lf 129755124301886) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 417827) (lf 7822347315643144585246) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 1099008060846669836) (lf 141300197744817) (lf 141300197744817)) (lf 16846282987) (lf 1144003925214478352)))) (node (node (node (node (lf 1204357) (lf 107214866432028) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7600923341861002149928) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1098981672701820942) (lf 125908377215173) (lf 125908377215173)) (lf 7449944145)) (node (node (lf 92919001391241) (lf 756683904920027152) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577741) (lf 116011094343692) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071970524325265550) (lf 2097340) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141304358985919)) (node (node (lf 44533509398543) (lf 6641584554839210524696) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376486105250) (lf 116011631607876) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1777877) (lf 1044936280431722544) (lf 1777877) (lf 1777877)) (lf 3211569)) (node (node (lf 101715094462613) (lf 954865381221548060) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029098) (lf 6493893502061884063756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 8560226103384309628990) (lf 15906709733) (lf 15906709733)) (lf 3408241))) (node (node (node (lf 1409392645) (lf 1144001175226703902) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 7379562415175108132908) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 1099008061383540756) (lf 57729796874309) (lf 57729796874309)) (lf 2007157)) (node (node (lf 13624254603) (lf 7822131135164449013776) (lf 13624254603) (lf 13624254603)) (node (lf 16040468647) (lf 950363984912433172) (lf 16040468647) (lf 16040468647)) (node (lf 114912791167120) (lf 16376496244) (lf 114912791167120) (lf 114912791167120)) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 7600869289869380583448) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996995749) (lf 1099005866588143720) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056413) (lf 1062963873080541232) (lf 2056413) (lf 2056413)) (lf 3408193)) (node (node (lf 10671579283) (lf 7379454321087469649950) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 846766899294666764) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638257831) (lf 1153052362060709992) (lf 15638257831) (lf 15638257831)) (lf 3219847))) (node (node (node (lf 1105927) (lf 1144021519816441908) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 7600923348458071916596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 96768432144426) (lf 128106595131529) (lf 128106595131529)) (lf 17114783975)) (node (node (lf 79174300680324) (lf 7822230214356251344912) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071953479747289230) (lf 15973638254) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 134705007206549) (lf 9002812838871671652388) (lf 134705007206549) (lf 134705007206549)) (lf 3473689)) (node (node (lf 46732801187861) (lf 756691601501437980) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 12349145096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14765719760) (lf 107764757495876) (lf 14765719760) (lf 14765719760)) (lf 3391821)) (node (node (lf 10551960982613777367054) (lf 7084387480700872769566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 129754721255436) (lf 140200551866527) (lf 140200551866527)) (lf 1049465172316979368) (lf 878285499884830736))) (node (node (node (lf 22541666164743) (lf 954876383787122766) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941055131661) (lf 7600959383852160712768) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061718728716) (lf 17181327410) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 17114816747)) (node (node (lf 113809185431687) (lf 774702701744455704) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460905) (lf 1044951123167608870) (lf 12953460905) (lf 12953460905)) (node (lf 2023641) (lf 1062946280223146022) (lf 2023641) (lf 2023641)) (lf 3195173)) (node (node (lf 253975) (lf 810742494416699420) (lf 253975) (lf 253975)) (node (lf 864792845361676440) (lf 7231916385199915925512) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1876131) (lf 140750643232836) (lf 1876131) (lf 1876131)) (lf 3359063)) (node (node (lf 1466531) (lf 7379472340983537303592) (lf 1466531) (lf 1466531)) (node (lf 141300197695665) (lf 96766553096206) (lf 141300197695665) (lf 141300197695665)) (lf 15772246187) (lf 810737553325326360)))) (node (node (node (node (lf 1204359) (lf 107215269134364) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 7822320299542938452008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 114359142055956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 202317522337872)) (node (node (lf 6198790635083801870468) (lf 864770297587531792) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6936768500368374268044) (lf 950357387439915022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465169) (lf 114362363281476) (lf 5436465169) (lf 5436465169)) (lf 1153061709118554302)) (node (node (lf 44533509398537) (lf 7822176175558769311768) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 15839420604) (lf 1482805) (lf 1482805)) (node (lf 1777817) (lf 882808892869345328) (lf 1777817) (lf 1777817)) (lf 3277107)) (node (node (lf 119309428007061) (lf 954868679756480540) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 90169349013516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 9002947964452679057476) (lf 16443613413) (lf 16443613413)) (lf 3506545))) (node (node (node (lf 4630814725) (lf 864783498371137576) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 7600959372857044434988) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 96768029491236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 958549)) (node (node (lf 11476885643) (lf 7084306408210998558736) (lf 11476885643) (lf 11476885643)) (node (lf 12819194023) (lf 11140751398) (lf 12819194023) (lf 12819194023)) (node (lf 679955) (lf 17181868148) (lf 679955) (lf 679955)) (lf 3293449)) (node (node (lf 3422724115) (lf 7379535382582227583000) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 76974940848136) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728667) (lf 1153049059767681072) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 12550627467) (lf 6862963501421172195358) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 8781388846397831544844) (lf 4228341791) (lf 4228341791)) (lf 9076870068535266164902) (lf 3441021))) (node (node (node (lf 2617368583) (lf 927848738104918074) (lf 2617368583) (lf 2617368583)) (node (lf 10994520700901422022666) (lf 7822320306140008218676) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 12349472816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 25233883224)) (node (node (lf 94567664820356) (lf 7822257235954015617040) (lf 94567664820356) (lf 94567664820356)) (node (lf 1450033) (lf 116011094540324) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1044938478649671716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391773)) (node (node (lf 99516071190661) (lf 864777994168942620) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228276263) (lf 15838806024) (lf 4228276263) (lf 4228276263)) (node (lf 843877) (lf 1098982775032021054) (lf 843877) (lf 843877)) (lf 3539277)) (node (node (lf 87421510402190) (lf 9371783745845017919518) (lf 87421510402190) (lf 87421510402190)) (node (lf 175926223028272) (lf 1071960074803331084) (lf 175926223028272) (lf 175926223028272)) (lf 1925227) (lf 878296495001272336))) (node (node (node (lf 40134926082057) (lf 1144030866671910996) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351106279510409228) (lf 9371900858127027437632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 100949364644900102929465414) (lf 15570763880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144052310303654074)) (node (node (lf 10671480971) (lf 900803493189877784) (lf 10671480971) (lf 10671480971)) (node (lf 97318390276241) (lf 116011094638640) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728663) (lf 1044938478783889446) (lf 1728663) (lf 1728663)) (lf 3162407)) (node (node (lf 10671546515) (lf 927836086473162780) (lf 10671546515) (lf 10671546515)) (node (lf 67623924949035) (lf 103366442156040) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 140751448539216) (lf 1892515) (lf 1892515)) (lf 3359067)) (node (node (lf 88255274414894044227608610) (lf 6862999535715749363752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151792) (lf 15838855182) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906717868) (lf 878307490654584856)))) (node (node (node (node (lf 1597579) (lf 116553869975580) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 9371900844932887904296) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 846766899831537684) (lf 5302198343) (lf 5302198343)) (lf 202317119488048)) (node (node (lf 7379454317793767399558) (lf 1143993478645252112) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707709974640019669132) (lf 1071972719321268238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663625) (lf 127557308317776) (lf 663625) (lf 663625)) (lf 17249059008)) (node (node (lf 79724190736521) (lf 7084324427007554584600) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 17181597884) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 1071960077219250224) (lf 680011) (lf 680011)) (lf 3424567)) (node (node (lf 972878684850667668) (lf 1144024264971190300) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115557138605) (lf 12349177868) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547813) (lf 1153049061915164752) (lf 16443547813) (lf 16443547813)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 878307491996762156) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 9371873825534146887724) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 127554355527716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 134706483601589)) (node (node (lf 1946296333) (lf 7084324422609508073488) (lf 1946296333) (lf 1946296333)) (node (lf 16040583339) (lf 14161428530) (lf 16040583339) (lf 16040583339)) (node (lf 1728659) (lf 8560036937906308562980) (lf 1728659) (lf 1728659)) (lf 3162383)) (node (node (lf 12013723795) (lf 7379562404179991855128) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1152998479547695112) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020867216195738) (lf 103366442500146) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3293511)) (node (node (lf 156132597514260) (lf 7822194193255813709854) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953575611) (lf 1062942979943383052) (lf 12953575611) (lf 12953575611)) (lf 860233) (lf 3359103))) (node (node (node (lf 13355786375) (lf 900825489529700416) (lf 13355786375) (lf 13355786375)) (node (lf 12550774955) (lf 9371900851529957670964) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 127555160834096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2056315)) (node (node (lf 43432789794823) (lf 7822284257551779889168) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288702993) (lf 1071972720797663268) (lf 3288702993) (lf 3288702993)) (node (lf 778329) (lf 8781532974780047196196) (lf 778329) (lf 778329)) (lf 3522845)) (node (node (lf 810731505810817156) (lf 1144001175226662940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703145) (lf 846766899026231304) (lf 106115288703145) (lf 106115288703145)) (node (lf 876647) (lf 130857722904686) (lf 876647) (lf 876647)) (lf 3457359)) (node (node (lf 855771350710796430) (lf 9371810767442782191646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 21475369008) (lf 1153029266142167052) (lf 21475369008) (lf 21475369008)) (lf 16040960235) (lf 878307490117713936))) (node (node (node (lf 92919001325703) (lf 6641512492847125954576) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059301) (lf 116009617580070) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 2097336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 25502367860)) (node (node (lf 13892837519) (lf 6346391613663047041048) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 1098994319501459506) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 1062946280491581482) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162411)) (node (node (lf 13745439023113) (lf 864790088797028380) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 1098981672299167752) (lf 105016045559979) (lf 105016045559979)) (node (lf 1990851) (lf 140753059151976) (lf 1990851) (lf 1990851)) (lf 3539291)) (node (node (lf 125905692598437) (lf 7822230227550390878248) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 7231862345302922264590) (lf 1614019) (lf 1614019)) (lf 7449960527) (lf 1144003925751349272))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214463729692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 7822257249148155150376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6778593349) (lf 1153018271159943182) (lf 6778593349) (lf 6778593349)) (lf 17114718439)) (node (node (lf 110510650499205) (lf 7822104113566684741648) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 116010825875464) (lf 130303739125901) (lf 130303739125901)) (node (lf 936862535504150670) (lf 1933500) (lf 936862535504150670) (lf 936862535504150670)) (lf 1720444884026638398)) (node (node (lf 44531361898509) (lf 7822131139562495524888) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 130856045183086) (lf 102816485367955) (lf 102816485367955)) (node (lf 729161) (lf 1062947380405878832) (lf 729161) (lf 729161)) (lf 3326251)) (node (node (lf 1261056275853262856) (lf 864793387331960860) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015911211163) (lf 1153049057083326472) (lf 105015911211163) (lf 105015911211163)) (node (lf 7852564549) (lf 140753864458356) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 872488965) (lf 927848736225869854) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 9371756731943835041836) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 1098981673104474132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443662515)) (node (node (lf 9597722763) (lf 7084261372214724771856) (lf 9597722763) (lf 9597722763)) (node (lf 16040468651) (lf 950357387842568212) (lf 16040468651) (lf 16040468651)) (node (lf 114912858284177) (lf 134155988795496) (lf 114912858284177) (lf 114912858284177)) (lf 3293443)) (node (node (lf 114910844559501) (lf 6862999526919656341528) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 1098994320306765886) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007643) (lf 8560172052492199690288) (lf 1007643) (lf 1007643)) (lf 3522875)) (node (node (lf 2080612379) (lf 6641584558137745408030) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 15838838796) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1071986469256413288) (lf 16040927463) (lf 16040927463)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 927848737702264884) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 7822257255745224917044) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013061) (lf 12617826342) (lf 119311039013061) (lf 119311039013061)) (lf 1103514964915290292)) (node (node (lf 95117487743115) (lf 7084360451406527102992) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583311) (lf 15570108499) (lf 16040583311) (lf 16040583311)) (node (lf 12544308436063486623764) (lf 8560081973902582349860) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3375385)) (node (node (lf 29139004497941) (lf 7822320290746845429784) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 90169080578056) (lf 134702322458773) (lf 134702322458773)) (node (lf 17248788689) (lf 1098981675117740082) (lf 17248788689) (lf 17248788689)) (lf 3490121)) (node (node (lf 10551960965571011592206) (lf 7600869293167915466782) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 1062946278478315532) (lf 140200686117023) (lf 140200686117023)) (lf 128108474212521) (lf 3506559))) (node (node (node (lf 13356032135) (lf 1144019869408149568) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 7822320309438543102010) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5033730061) (lf 12617924658) (lf 5033730061) (lf 5033730061)) (lf 8523833451)) (node (node (lf 113809185431691) (lf 9371900831738748370960) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 950363986120392742) (lf 11879686313) (lf 11879686313)) (node (lf 12617996333166321254422) (lf 828759099599880230) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3490079)) (node (node (lf 1237015) (lf 900812289282998300) (lf 1237015) (lf 1237015)) (node (lf 105565532881048) (lf 846767998537875464) (lf 105565532881048) (lf 105565532881048)) (node (lf 1925349) (lf 1098982775300456510) (lf 1925349) (lf 1925349)) (lf 3473749)) (node (node (lf 1351843) (lf 9371900839435329765406) (lf 1351843) (lf 1351843)) (node (lf 106115557171377) (lf 140753327194124) (lf 106115557171377) (lf 106115557171377)) (lf 16040943819) (lf 1144021517400522768)))) (node (node (node (node (lf 1335429) (lf 105557411520540) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 7822284270745919422504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 9002947934765865107470) (lf 117111478853765) (lf 117111478853765)) (lf 7449944113)) (node (node (lf 110511187435657) (lf 774698303697944592) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 129756533194764) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 114361960628286) (lf 1712209) (lf 1712209)) (lf 141304358953151)) (node (node (lf 26939175837705) (lf 6862945483724127797272) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 127555966140499) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564368585) (lf 129754721550384) (lf 14564368585) (lf 14564368585)) (lf 3162419)) (node (node (lf 101715094462601) (lf 1144016568389681180) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 846754804666581004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 1062977068159795262) (lf 16443580645) (lf 16443580645)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1144001175226966046) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 7600923344060025405484) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 1153055654958497812) (lf 44535120437257) (lf 44535120437257)) (lf 958579)) (node (node (lf 10403045515) (lf 9371657637358869921808) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 1071972719723921428) (lf 12819243151) (lf 12819243151)) (node (lf 1728595) (lf 2097388) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 936845489248256140) (lf 7822230218754297856024) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915996995733) (lf 17181802707) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810587) (lf 9002947953457562779696) (lf 1810587) (lf 1810587)) (lf 3440961)) (node (node (lf 10671579275) (lf 7822176178857304195102) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 7231862344203410636812) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 140753864851572) (lf 16040911015) (lf 16040911015)) (lf 3375485))) (node (node (node (lf 1006706695) (lf 864793387331960867) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 7822284277342989189172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 12349423658) (lf 128107132035209) (lf 128107132035209)) (lf 139654554599654)) (node (node (lf 774698310208405636) (lf 9371756716550672252944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731369614) (lf 950350791846445092) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704470204565) (lf 103366442385444) (lf 134704470204565) (lf 134704470204565)) (lf 3490073)) (node (node (lf 99516071190675) (lf 774706000279355420) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 12617580552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17181671640) (lf 15839232184) (lf 17181671640) (lf 17181671640)) (lf 3440973)) (node (node (lf 86441664369572064459407374) (lf 7379535385880762466334) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 882808890453426188) (lf 17114325151) (lf 17114325151)) (lf 1049465172316979368) (lf 89619861569552))) (node (node (node (lf 22541666230281) (lf 1144027568137027662) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 7822320312737077985344) (lf 24741897609229) (lf 24741897609229)) (node (lf 182524299526156) (lf 1540280) (lf 182524299526156) (lf 182524299526156)) (lf 17114816699)) (node (node (lf 10671497359) (lf 810731499300290584) (lf 10671497359) (lf 10671497359)) (node (lf 11879653521) (lf 129756533407782) (lf 11879653521) (lf 11879653521)) (node (lf 1777815) (lf 9002812839971183280166) (lf 1777815) (lf 1777815)) (lf 3227941)) (node (node (lf 10268893331) (lf 837764092583575580) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 7674638242969750470664) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1044949475376562256) (lf 1925351) (lf 1925351)) (lf 3408215)) (node (node (lf 1351717) (lf 7600833269868454576168) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 12349194254) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906717924) (lf 878300893584719896)))) (node (node (node (node (lf 1335431) (lf 109962102112284) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 9371846801737359360040) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 15838904340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 202317522337840)) (node (node (lf 7379382255801213173892) (lf 900799095143366672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 116010825924622) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 127556503011396) (lf 5436465225) (lf 5436465225)) (lf 1153061708850118846)) (node (node (lf 10035389090457605750796) (lf 9371702677753190219800) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 130856045215854) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564270233) (lf 936852088397889584) (lf 14564270233) (lf 14564270233)) (lf 3424565)) (node (node (lf 119309428007049) (lf 1144019866924613660) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115557187765) (lf 91268860657676) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906676933) (lf 1062977068562448452) (lf 15906676933) (lf 15906676933)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 927848736896958504) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 7822320301741961707564) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 12349374500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 958517)) (node (node (lf 13624500363) (lf 7822176171160722800656) (lf 13624500363) (lf 13624500363)) (node (lf 11476983951) (lf 14161362986) (lf 11476983951) (lf 11476983951)) (node (lf 1745107) (lf 6494001601647080685604) (lf 1745107) (lf 1745107)) (lf 3195149)) (node (node (lf 10134659219) (lf 7600896311467144855576) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 6051162634893771505672) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056395) (lf 1071986465498316848) (lf 2056395) (lf 2056395)) (lf 3178821)) (node (node (lf 837756402512576650) (lf 7084324430306089467934) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 846767998806310924) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3473789))) (node (node (node (lf 9597689991) (lf 954865386523361338) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380184383522) (lf 9371846808334429126708) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560226109437932765320) (lf 12617908272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 206715971502168)) (node (node (lf 1171471) (lf 9371783738148436525072) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 950363985986175012) (lf 3288703017) (lf 3288703017)) (node (lf 9002984002601856041108) (lf 129754989887524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440925)) (node (node (lf 117108257235077) (lf 900806791724777500) (lf 117108257235077) (lf 117108257235077)) (node (lf 170428463464470) (lf 134149546344456) (lf 170428463464470) (lf 170428463464470)) (node (lf 876645) (lf 129756332228688) (lf 876645) (lf 876645)) (lf 3359055)) (node (node (lf 104464276209814) (lf 7379562407478526738462) (lf 104464276209814) (lf 104464276209814)) (node (lf 21475369022) (lf 1098981672567603212) (lf 21475369022) (lf 21475369022)) (lf 7449960491) (lf 810737552788455440))) (node (node (node (lf 79791760605864921497911300) (lf 684626310076760080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 7822347338732888768584) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 1933496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 25502367860)) (node (node (lf 13892706443) (lf 927825091356753944) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766673) (lf 116010826219570) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023623) (lf 1098981674312433702) (lf 2023623) (lf 2023623)) (lf 3211559)) (node (node (lf 10671546503) (lf 954857684640038940) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 1044936277747367944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 129757942874216) (lf 1990891) (lf 1990891)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 7084360464600666636328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 130851414065166) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130307833233580) (lf 900827138058944536)))) (node (node (node (node (lf 1335443) (lf 116559171977244) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 6862999537914772619308) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 846774596413046804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852679219)) (node (node (lf 7379454317793767399556) (lf 6198817656675055681552) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707709976289488437388) (lf 1098994317085540366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 15839395920) (lf 5436416017) (lf 5436416017)) (lf 3162371)) (node (node (lf 114908697059469) (lf 7379472332187444281368) (lf 114908697059469) (lf 114908697059469)) (node (lf 1387172460461703204) (lf 1044951124778221630) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1007699) (lf 1098981674983522352) (lf 1007699) (lf 1007699)) (lf 3506487)) (node (node (lf 7969822186296669536392) (lf 954876376337989660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565801365684) (lf 12617613324) (lf 105565801365684) (lf 105565801365684)) (node (lf 15369543845) (lf 1071986467645800528) (lf 15369543845) (lf 15369543845)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 927848737165393964) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 9371900847131911159852) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 15839035428) (lf 114912455614661) (lf 114912455614661)) (lf 134705544077493)) (node (node (lf 3020038157) (lf 7379472327789397770256) (lf 3020038157) (lf 3020038157)) (node (lf 16040419471) (lf 1728696) (lf 16040419471) (lf 16040419471)) (node (lf 1744981) (lf 846770199440212004) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 7600923333064909127704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 78074452492296) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810645) (lf 1098979476094484530) (lf 1810645) (lf 1810645)) (lf 3375433)) (node (node (lf 156132597514252) (lf 9371720695450234617886) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691405471) (lf 828759097855049740) (lf 106115691405471) (lf 106115691405471)) (lf 860201) (lf 3383707))) (node (node (node (lf 10134610055) (lf 900827140743299136) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 7379562422871689527354) (lf 11611234443) (lf 11611234443)) (node (lf 647243) (lf 15839133744) (lf 647243) (lf 647243)) (lf 1040507)) (node (node (lf 9961376916589078724614) (lf 9371810759746200797200) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362477609) (lf 1098994318561935396) (lf 4362477609) (lf 4362477609)) (node (lf 729159) (lf 8781587017975575740452) (lf 729159) (lf 729159)) (lf 3359007)) (node (node (lf 954846693886673028) (lf 774711497837576220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703129) (lf 7231862342004387381256) (lf 106115288703129) (lf 106115288703129)) (node (lf 942187) (lf 134156257788020) (lf 942187) (lf 942187)) (lf 3490127)) (node (node (lf 303139) (lf 7600959365160463040542) (lf 303139) (lf 303139)) (node (lf 106115691421881) (lf 1062963870664622092) (lf 106115691421881) (lf 106115691421881)) (lf 16846266603) (lf 927848735286345744))) (node (node (node (lf 110511187370119) (lf 6862873421732043227152) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 116011228192830) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967755) (lf 12752224318) (lf 131405666967755) (lf 131405666967755)) (lf 3113076)) (node (node (lf 7600770206283894702214) (lf 6641539518842936737816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 14161510584) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 129754721501226) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 1261021641035644936) (lf 900818886352863260) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916399648939) (lf 7231979435594699227144) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 130857722937454) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 125906229469349) (lf 9371756729744811786280) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 8781388847497343172622) (lf 1630403) (lf 1630403)) (lf 7449927759) (lf 1144021517937393688))))) (node (node (node (node (node (lf 1106053) (lf 102258473984028) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 9371783751342576058408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899512325) (lf 103366442205198) (lf 4899512325) (lf 4899512325)) (lf 17114718415)) (node (node (lf 92919001325701) (lf 9371630615761105649680) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 116011094310920) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 15973449838) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 14093884496544365527102)) (node (node (lf 26939175854089) (lf 9371657641756916432920) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 134154580066420) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973286937) (lf 9002812845468741419056) (lf 5973286937) (lf 5973286937)) (lf 3391789)) (node (node (lf 1261056275853246472) (lf 900822184887795740) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001528610987) (lf 78074720927756) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852564517) (lf 7674728344649111994430) (lf 7852564517) (lf 7852564517)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 954852741804097566) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 7379535393577343860780) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 140750106034196) (lf 1646665) (lf 1646665)) (lf 16577880243)) (node (node (lf 10403029131) (lf 7379409277394614468624) (lf 10403029131) (lf 10403029131)) (node (lf 12819243175) (lf 116010825973780) (lf 12819243175) (lf 12819243175)) (node (lf 14027448465) (lf 17181769832) (lf 14027448465) (lf 14027448465)) (lf 3350935)) (node (node (lf 114910844559497) (lf 7084360455804573614104) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740181) (lf 129757942186067) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844098957338) (lf 1062957276010676272) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3350935)) (node (node (lf 3959660571) (lf 6862945487022662680606) (lf 3959660571) (lf 3959660571)) (node (lf 4362592315) (lf 17181016076) (lf 4362592315) (lf 4362592315)) (node (lf 16577798375) (lf 1099008067020685416) (lf 16577798375) (lf 16577798375)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 954870335466537012) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 9371783757939645825076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 127554489745446) (lf 128107132035269) (lf 128107132035269)) (lf 134705476960436)) (node (node (lf 95117487743109) (lf 7379508356586416799760) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780697633505422) (lf 15570985064) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134704738771093) (lf 1062946280088928292) (lf 134704738771093) (lf 134704738771093)) (lf 3408153)) (node (node (lf 46731190542357) (lf 9371846792941266337816) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 91268592222216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17248755921) (lf 140750106279986) (lf 17248755921) (lf 17248755921)) (lf 3539273)) (node (node (lf 10551960982613777399830) (lf 7822230222052832739358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 1153018271025725452) (lf 12819325087) (lf 12819325087)) (lf 128108541542600) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 954873085252239432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 7822347331036307374138) (lf 1417261) (lf 1417261)) (node (lf 5436383245) (lf 15839150130) (lf 5436383245) (lf 5436383245)) (lf 8523833403)) (node (node (lf 87420906365063) (lf 711652306021744664) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460909) (lf 950367284655325222) (lf 12953460909) (lf 12953460909)) (node (lf 1777875) (lf 846773498109362214) (lf 1777875) (lf 1777875)) (lf 3522847)) (node (node (lf 2080579607) (lf 954855485616750620) (lf 2080579607) (lf 2080579607)) (node (lf 101716906541208) (lf 8560036922513145774088) (lf 101716906541208) (lf 101716906541208)) (node (lf 1990885) (lf 140750240579646) (lf 1990885) (lf 1990885)) (lf 3490133)) (node (node (lf 1368227) (lf 6862963506918730334248) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 1153055654421626892) (lf 141300197728441) (lf 141300197728441)) (lf 16040943787) (lf 89620398440472)))) (node (node (node (node (lf 1597573) (lf 105564055535644) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 9371810772940340330536) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276696404162) (lf 12349243412) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7449747505)) (node (node (lf 110512261177481) (lf 810727101253779472) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739076749) (lf 950340894765252622) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 127556100358206) (lf 5436465225) (lf 5436465225)) (lf 141304358887615)) (node (node (lf 44531361882121) (lf 7084306412609045069848) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 127557510332520) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564368537) (lf 1098979475960266800) (lf 14564368537) (lf 14564368537)) (lf 3195187)) (node (node (lf 101715094446217) (lf 900825483422728220) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 7674485122781442850828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 1153052359242137662) (lf 15638241477) (lf 15638241477)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 837761900606865448) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222823) (lf 7822284272944942678060) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 91270471270436) (lf 57729259970569) (lf 57729259970569)) (lf 7852679221)) (node (node (lf 11476787339) (lf 6346436645261274316816) (lf 11476787339) (lf 11476787339)) (node (lf 16040583345) (lf 1098994317488193556) (lf 16040583345) (lf 16040583345)) (node (lf 696403) (lf 134156391448686) (lf 696403) (lf 696403)) (lf 3211529)) (node (node (lf 936845489248256136) (lf 9371756720948718764056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702859460787) (lf 1099009165123027054) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728715) (lf 1153035865627951152) (lf 1728715) (lf 1728715)) (lf 3473729)) (node (node (lf 12550660251) (lf 9371702681051725103134) (lf 12550660251) (lf 12550660251)) (node (lf 8523358271) (lf 8560027917512914272268) (lf 8523358271) (lf 8523358271)) (lf 16577781927) (lf 3391869))) (node (node (node (lf 2617319431) (lf 864793393975787578) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 9371810779537410097204) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906121) (lf 12617859114) (lf 128107668906121) (lf 128107668906121)) (lf 206715971502168)) (node (node (lf 94567664820362) (lf 7084387473004291375120) (lf 94567664820362) (lf 94567664820362)) (node (lf 1071961176731336846) (lf 950357388916310052) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9003002018649834406084) (lf 1044936279626416164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522841)) (node (node (lf 117108257235091) (lf 810734797835190300) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 114358336749576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17181671632) (lf 134153036562548) (lf 17181671632) (lf 17181671632)) (lf 3457357)) (node (node (lf 105014032031895) (lf 7600896314765679738910) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019871287689374) (lf 936852085981970444) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 128108541313192) (lf 107212047613968))) (node (node (node (lf 40133852274697) (lf 1144030862041055267) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 9371846814931498893376) (lf 26941055082509) (lf 26941055082509)) (node (lf 182523896823820) (lf 12752191550) (lf 182523896823820) (lf 182523896823820)) (lf 16846315707)) (node (node (lf 113810124972175) (lf 837753097467166744) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460881) (lf 1098994318696153126) (lf 12953460881) (lf 12953460881)) (node (lf 1728711) (lf 103366442401830) (lf 1728711) (lf 1728711)) (lf 3309861)) (node (node (lf 10671562903) (lf 864785690750451740) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 8560081958509419560968) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990887) (lf 129756332261456) (lf 1990887) (lf 1990887)) (lf 3424599)) (node (node (lf 29140078370853) (lf 7822194198753371848744) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 12617629710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307833233580) (lf 878304192119652376)))) (node (node (node (node (lf 1597575) (lf 109964249595932) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 7822347321140702724136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276495052932) (lf 134150351650836) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 202317522141232)) (node (node (lf 7379454313395251101828) (lf 927820693310242832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707655931444491223180) (lf 116011094360078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523123217) (lf 15839297604) (lf 44535523123217) (lf 44535523123217)) (lf 1148555360443678910)) (node (node (lf 10035389090457605750792) (lf 6641602569237720039448) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 134154580099188) (lf 64324987412517) (lf 64324987412517)) (node (lf 778315) (lf 1044938479454978096) (lf 778315) (lf 778315)) (lf 3506485)) (node (node (lf 828746454143238280) (lf 927851479636181020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557187757) (lf 93467883945996) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676901) (lf 1153049061109858372) (lf 15906676901) (lf 15906676901)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222821) (lf 9371846803936382615596) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527523827993837576) (lf 12617809956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7852433461)) (node (node (lf 1155085) (lf 6641602564839673528336) (lf 1155085) (lf 1155085)) (node (lf 16040419495) (lf 14161412144) (lf 16040419495) (lf 16040419495)) (node (lf 1728707) (lf 828753601907441700) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 10403094675) (lf 7822257240352062128152) (lf 10403094675) (lf 10403094675)) (node (lf 134702859493557) (lf 6493884492663606050824) (lf 134702859493557) (lf 134702859493557)) (node (lf 1663131) (lf 1153052358302613552) (lf 1663131) (lf 1663131)) (lf 3227973)) (node (node (lf 15944730714125) (lf 7379472335485979164702) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 1062940780920094732) (lf 69823216705567) (lf 69823216705567)) (lf 860263) (lf 3506557))) (node (node (node (lf 10134560903) (lf 954870335869190202) (lf 10134560903) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 7822347327737772490804) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 104465416306736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 25233784920)) (node (node (lf 43432789811215) (lf 7379562399781945344016) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 1044951123033391140) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 1098981674178215972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693)) (node (node (lf 117110136316053) (lf 927828389891653660) (lf 117110136316053) (lf 117110136316053)) (node (lf 170427658059798) (lf 6125057697579801018376) (lf 170427658059798) (lf 170427658059798)) (node (lf 942181) (lf 129757942841448) (lf 942181) (lf 942181)) (lf 3408207)) (node (node (lf 104464276209806) (lf 7600923336363444011038) (lf 104464276209806) (lf 104464276209806)) (node (lf 175926223028272) (lf 140750105968652) (lf 175926223028272) (lf 175926223028272)) (lf 8255266859) (lf 837759150552727568))) (node (node (node (lf 84122371432583) (lf 5829855753602429288464) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292621) (lf 9371900862525073948744) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 15973417070) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 25502367860)) (node (node (lf 10671480967) (lf 954846689523630104) (lf 10671480967) (lf 10671480967)) (node (lf 106114751733905) (lf 116011094655026) (lf 106114751733905) (lf 106114751733905)) (node (lf 1630359) (lf 9002947947960004640806) (lf 1630359) (lf 1630359)) (lf 3227943)) (node (node (lf 711652314142883974) (lf 1144008871808172060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957843482) (lf 129754721222664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925315) (lf 1071984267280367720) (lf 1925315) (lf 1925315)) (lf 3440987)) (node (node (lf 88255274414894044026257412) (lf 7379508369780556333096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 134149948997646) (lf 565315) (lf 565315)) (lf 15906668716) (lf 927848735823216664)))) (node (node (node (node (lf 1597587) (lf 116553870237724) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 7084360466799689891884) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 103366442254356) (lf 13893181639) (lf 13893181639)) (lf 13651140117478999998514)) (node (node (lf 1006739467) (lf 6346391609265000529936) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 140751649488910) (lf 11879669927) (lf 11879669927)) (node (lf 663569) (lf 130855843250256) (lf 663569) (lf 663569)) (lf 3227907)) (node (node (lf 114908697059465) (lf 7600833261072361553944) (lf 114908697059465) (lf 114908697059465)) (node (lf 1387172460461703188) (lf 129755123441726) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 679963) (lf 140750106263600) (lf 679963) (lf 679963)) (lf 3522871)) (node (node (lf 972878684850667656) (lf 1144027563506122780) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565801365676) (lf 107761535320076) (lf 105565801365676) (lf 105565801365676)) (node (lf 7047274535) (lf 1099008065410072656) (lf 7047274535) (lf 7047274535)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 864790095440904244) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 7084387492795500675124) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 130852890460196) (lf 110514274869385) (lf 110514274869385)) (lf 134706416615636)) (node (node (lf 1946263557) (lf 7600833256674315042832) (lf 1946263557) (lf 1946263557)) (node (lf 12819161231) (lf 1728700) (lf 12819161231) (lf 12819161231)) (node (lf 64327135043605) (lf 1062942981553995812) (lf 64327135043605) (lf 64327135043605)) (lf 3440913)) (node (node (lf 1220629) (lf 7822284261949826400280) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 6051171642093026263048) (lf 103915996881045) (lf 103915996881045)) (node (lf 778319) (lf 855787295239290930) (lf 778319) (lf 778319)) (lf 3408201)) (node (node (lf 1279038238836817932) (lf 6862999530218191224862) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117051) (lf 846773496364531724) (lf 140200686117051) (lf 140200686117051)) (lf 7047028777) (lf 3408255))) (node (node (node (lf 11208351879) (lf 927848738507571264) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 7600923351756606799930) (lf 15772000427) (lf 15772000427)) (node (lf 876619) (lf 134152230699056) (lf 876619) (lf 876619)) (lf 1007723)) (node (node (lf 9961593089371192508422) (lf 7822320286348798918672) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288670225) (lf 950357389050527782) (lf 3288670225) (lf 3288670225)) (node (lf 729111) (lf 9002947946860493013028) (lf 729111) (lf 729111)) (lf 3408159)) (node (node (lf 954862087250813074) (lf 810740295393411100) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973658265) (lf 8560027915313891016712) (lf 101716973658265) (lf 101716973658265)) (node (lf 876611) (lf 140753864425588) (lf 876611) (lf 876611)) (lf 3375445)) (node (node (lf 319523) (lf 7822320294045380313118) (lf 319523) (lf 319523)) (node (lf 141300197744829) (lf 1153035863212032012) (lf 141300197744829) (lf 141300197744829)) (lf 15906726091) (lf 954842291477176336))) (node (node (node (lf 110512261111943) (lf 7084234350616960499728) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 130856044576863) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 13154877508) (lf 131405666967695) (lf 131405666967695)) (lf 2089087)) (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 116011228921918) (lf 3557187603) (lf 3557187603)) (node (lf 5973385289) (lf 129754989936682) (lf 5973385289) (lf 5973385289)) (lf 3244331)) (node (node (lf 10330573011789929414664) (lf 927840484519739420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399583387) (lf 7674701293364533772296) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 134156257820788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 99517413499013) (lf 7084387486198430908456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 846767998940528654) (lf 1663171) (lf 1663171)) (lf 8523735119) (lf 92369915805724))))) (node (node (node (node (node (lf 1138821) (lf 102265520603164) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7379562412976084877352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 129754721271822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1144045712696983758)) (node (node (lf 110511187370117) (lf 711647907975233552) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812916909) (lf 129756533161992) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416623758) (lf 16376103028) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 141304358985975)) (node (node (lf 44531361898505) (lf 6346436649659320827928) (lf 44531361898505) (lf 44531361898505)) (node (lf 837768498751226002) (lf 116011228954686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 729113) (lf 103366442483760) (lf 729113) (lf 729113)) (lf 3457325)) (node (node (lf 84122774184073) (lf 927843783054671900) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010609527555859234970) (lf 6051171644292049518604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6778560549) (lf 8560172060188781084734) (lf 6778560549) (lf 6778560549)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 954870333990141982) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 7822257251347178405932) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 1153025968144105492) (lf 40136939708425) (lf 40136939708425)) (lf 16846315699)) (node (node (lf 11476770955) (lf 7600770206279531741200) (lf 11476770955) (lf 11476770955)) (node (lf 11879637135) (lf 116011094409236) (lf 11879637135) (lf 11879637135)) (node (lf 14027399313) (lf 15973843054) (lf 14027399313) (lf 14027399313)) (lf 3514795)) (node (node (lf 792713258540826760) (lf 7379508360984463310872) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025331) (lf 1071984268823871592) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810635) (lf 8560226095687728234544) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 3959676955) (lf 7084306415907579953182) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 6125057699778824273932) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257863) (lf 140753327947880) (lf 15638257863) (lf 15638257863)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 1144013272338382900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118009301034123428) (lf 7379562419573154644020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 15839051814) (lf 114912455598217) (lf 114912455598217)) (lf 17114783987)) (node (node (lf 774698310208405636) (lf 7600869285471334072336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731369638) (lf 1933523) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 121510330671253) (lf 846774597486788644) (lf 121510330671253) (lf 121510330671253)) (lf 3424537)) (node (node (lf 46732801155093) (lf 9371900836136794882072) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 96766150443016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752254075088) (lf 104466222612542) (lf 140752254075088) (lf 140752254075088)) (lf 3375437)) (node (node (lf 10551960982613777399822) (lf 9371756724247253647390) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 103366442188812) (lf 17114325179) (lf 17114325179)) (lf 128108541542568) (lf 734170311808974864))) (node (node (node (lf 1122313) (lf 1144024269602144328) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 9371900854828492554298) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524299526212) (lf 134152364916786) (lf 182524299526212) (lf 182524299526212)) (lf 17114816755)) (node (node (lf 9731956871) (lf 756688302966538264) (lf 9731956871) (lf 9731956871)) (node (lf 11879686289) (lf 950373881725190182) (lf 11879686289) (lf 11879686289)) (node (lf 1777863) (lf 8560081975002093977638) (lf 1777863) (lf 1777863)) (lf 3178789)) (node (node (lf 204823) (lf 1144006672784883740) (lf 204823) (lf 204823)) (node (lf 105565532782744) (lf 846773496096096264) (lf 105565532782744) (lf 105565532782744)) (node (lf 1876163) (lf 1098986073835339844) (lf 1876163) (lf 1876163)) (lf 3539285)) (node (node (lf 1400995) (lf 7084324435803647606824) (lf 1400995) (lf 1400995)) (node (lf 141300197728433) (lf 90169483231246) (lf 141300197728433) (lf 141300197728433)) (lf 16846250155) (lf 107212584484888)))) (node (node (node (node (lf 1138823) (lf 105557613084700) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 7600959370658021179432) (lf 15503532199) (lf 15503532199)) (node (lf 954873085387358340) (lf 12617678868) (lf 954873085387358340) (lf 954873085387358340)) (lf 7047094321)) (node (node (lf 110512261243017) (lf 837748699420655632) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884109) (lf 950349690858405902) (lf 130304812884109) (lf 130304812884109)) (node (lf 663631) (lf 15839248446) (lf 663631) (lf 663631)) (lf 1153061709118619838)) (node (node (lf 44533509398541) (lf 7379454317788934766616) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376418857106) (lf 127555966140511) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777865) (lf 855787295105073200) (lf 1777865) (lf 1777865)) (lf 3227955)) (node (node (lf 119307280490633) (lf 927847081589604380) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224218816401005428890) (lf 1152999579327774732) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15638241445) (lf 1153055657777070142) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 878304193193394216) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 9371810775139363586092) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 93469494558756) (lf 57729796874249) (lf 57729796874249)) (lf 958565)) (node (node (lf 13624270987) (lf 6862945479326081286160) (lf 13624270987) (lf 13624270987)) (node (lf 16040468623) (lf 14161313828) (lf 16040468623) (lf 16040468623)) (node (lf 942163) (lf 17181818990) (lf 942163) (lf 942163)) (lf 3227913)) (node (node (lf 936845489248239752) (lf 7084387477402337886232) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573461) (lf 5239505895649074839560) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 1062977067220271152) (lf 2056403) (lf 2056403)) (lf 3522881)) (node (node (lf 12550627475) (lf 6641602572536254922782) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 1062939681408450572) (lf 69823350956063) (lf 69823350956063)) (lf 15503777959) (lf 3416479))) (node (node (node (lf 4764803079) (lf 878307492936286266) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 7600959377255090946100) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 127554758180906) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 25233883240)) (node (node (lf 94567463469188) (lf 7600896307069098344464) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071961176328683662) (lf 116010826104868) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8117540287063797563540) (lf 129754721452068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375389)) (node (node (lf 117110136283283) (lf 837756396002066460) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 127552476479496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17181638864) (lf 129755124269118) (lf 17181638864) (lf 17181638864)) (lf 3490125)) (node (node (lf 105014032031887) (lf 7822257243650597011486) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 129754989690892) (lf 1581121) (lf 1581121)) (lf 128108407095464) (lf 774708755769425936))) (node (node (node (lf 40134926016521) (lf 1144030862041055299) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351106279510458380) (lf 7822347334334842257472) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 182524299477004) (lf 13960151120) (lf 182524299477004) (lf 182524299477004)) (lf 16846250171)) (node (node (lf 13892722831) (lf 864774695634042904) (lf 13892722831) (lf 13892722831)) (node (lf 106114751766697) (lf 140751649685542) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023635) (lf 1044936279760633894) (lf 2023635) (lf 2023635)) (lf 3326245)) (node (node (lf 10268893319) (lf 900814488306286620) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 1153018270757289992) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 1098992670905106512) (lf 1892547) (lf 1892547)) (lf 3490135)) (node (node (lf 88253503491431971867082756) (lf 9371720700947792756776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151800) (lf 114358739402766) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307833233580) (lf 864780748853870616)))) (node (node (node (node (lf 1204363) (lf 113262784528412) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 9371873823335123632168) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 17181081620) (lf 1630279) (lf 1630279)) (lf 1657385142991847472)) (node (node (lf 7379454317793297612932) (lf 954842291477118992) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488486540) (lf 950363984509779982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465169) (lf 134153572876356) (lf 5436465169) (lf 5436465169)) (lf 17249067201)) (node (node (lf 10035389090457605734408) (lf 6862963498122637312024) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412501) (lf 17181409363) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007711) (lf 129754989985840) (lf 1007711) (lf 1007711)) (lf 3359031)) (node (node (lf 972861642219094152) (lf 954873077803057180) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399665325) (lf 96766418878476) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547845) (lf 1062977069367754832) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 837764099630121004) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 7822347323339725979692) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 107763145932836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7852433461)) (node (node (lf 24740957921293) (lf 6862963493724590800912) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819193999) (lf 11946057778) (lf 12819193999) (lf 12819193999)) (node (lf 1990867) (lf 846768000416923684) (lf 1990867) (lf 1990867)) (lf 3293453)) (node (node (lf 12013707411) (lf 9371783742546483036184) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7231754255613330292744) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056347) (lf 1153055656837546032) (lf 2056347) (lf 2056347)) (lf 3342661)) (node (node (lf 1279038238836817932) (lf 7600833264370896437278) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341855) (lf 846770197829599244) (lf 8523341855) (lf 8523341855)) (lf 860261) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1144021520219095098) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 9371873829932193398836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 114361021104176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 206715971502168)) (node (node (lf 43432789794827) (lf 7600923328666862616592) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477613) (lf 129756533391396) (lf 4362477613) (lf 4362477613)) (node (lf 729171) (lf 140750106165284) (lf 729171) (lf 729171)) (lf 3490077)) (node (node (lf 117110136283269) (lf 954849988058529820) (lf 117110136283269) (lf 117110136283269)) (node (lf 170428463366166) (lf 6493992579054663139336) (lf 170428463366166) (lf 170428463366166)) (node (lf 827459) (lf 1099005864776204392) (lf 827459) (lf 827459)) (lf 3440975)) (node (node (lf 104464276177038) (lf 7822284265248361283614) (lf 104464276177038) (lf 104464276177038)) (node (lf 175926223028272) (lf 1062953975059824652) (lf 175926223028272) (lf 175926223028272)) (lf 7181262891) (lf 864780748316999696))) (node (node (node (lf 92918464454791) (lf 6346364587667236257808) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577771) (lf 9371900865823608832078) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929432590) (lf 16376070260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3113082)) (node (node (lf 13892706439) (lf 1143997876691763224) (lf 13892706439) (lf 13892706439)) (node (lf 864788446778294416) (lf 1071972721737187378) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023575) (lf 846773498377797674) (lf 2023575) (lf 2023575)) (lf 3326247)) (node (node (lf 1253401) (lf 837768490630152220) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 1044938476770623496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925283) (lf 1099005865044639848) (lf 1925283) (lf 1925283)) (lf 3490139)) (node (node (lf 99517413531813) (lf 7600869298665473605672) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 6125057700878335901710) (lf 581699) (lf 581699)) (lf 1957999) (lf 954870333587488792)))) (node (node (node (node (lf 7158066364012550996100) (lf 116561319460892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 7600869300864496861228) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1098979474081218580) (lf 13490512007) (lf 13490512007)) (lf 16577896691)) (node (node (lf 2885787659) (lf 6641539514444890226704) (lf 2885787659) (lf 2885787659)) (node (lf 12819243179) (lf 950349691261059092) (lf 12819243179) (lf 12819243179)) (node (lf 5436416017) (lf 134154378182736) (lf 5436416017) (lf 5436416017)) (lf 3252619)) (node (node (lf 97316510998665) (lf 7822194189957278826520) (lf 97316510998665) (lf 97316510998665)) (node (lf 1387172460461588500) (lf 129756533604414) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1007691) (lf 1062953977475743792) (lf 1007691) (lf 1007691)) (lf 3359035)) (node (node (lf 972878684850651272) (lf 1144030862041055260) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103916332548268) (lf 114358605185036) (lf 103916332548268) (lf 103916332548268)) (node (lf 7449927719) (lf 140753327751248) (lf 7449927719) (lf 7449927719)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 878307492533633076) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222793) (lf 7379535397975390371892) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 134151425392676) (lf 114912455614601) (lf 114912455614601)) (lf 134706416615604)) (node (node (lf 3020136461) (lf 7822194185559232315408) (lf 3020136461) (lf 3020136461)) (node (lf 16040583335) (lf 12751364158) (lf 16040583335) (lf 16040583335)) (node (lf 12544308436063486623812) (lf 828759099465662500) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3457297)) (node (node (lf 15944596496403) (lf 9371810764144247308312) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460773) (lf 6493893499862860808200) (lf 134702859460773) (lf 134702859460773)) (node (lf 1040479) (lf 1044938479589195826) (lf 1040479) (lf 1040479)) (lf 3424585)) (node (node (lf 156132597465100) (lf 7084360459103108497438) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953575583) (lf 7674638245168773726220) (lf 12953575583) (lf 12953575583)) (lf 7047028777) (lf 3441023))) (node (node (node (lf 13355835527) (lf 954868685058244672) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 7822284280641524072506) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 17181311024) (lf 13893197963) (lf 13893197963)) (lf 1007675)) (node (node (lf 87420906365067) (lf 7822347307946563190800) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 116010826121254) (lf 4362477585) (lf 4362477585)) (node (lf 680007) (lf 1062977066414964772) (lf 680007) (lf 680007)) (lf 3440927)) (node (node (lf 954862087049461892) (lf 837761893560287260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288604825) (lf 8781388844198808289288) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 936853188714823742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)) (node (node (lf 352291) (lf 9371846796239801221150) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 1071986463082397708) (lf 141300197744825) (lf 141300197744825)) (lf 15906726059) (lf 954842291477438480))) (node (node (node (lf 84122371432581) (lf 7379382255796850196496) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059277) (lf 639585919447449608) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717199) (lf 13960183888) (lf 131405532717199) (lf 131405532717199)) (lf 1720444884832075870)) (node (node (lf 9346855575561) (lf 7084261376612771282968) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717953587) (lf 127557510299752) (lf 7717953587) (lf 7717953587)) (node (lf 729173) (lf 140750106214442) (lf 729173) (lf 729173)) (lf 3260715)) (node (node (lf 1261056275853262868) (lf 954862082686615580) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 138001394393259) (lf 8560145008904202862600) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1099009163579523182) (lf 7852597349) (lf 7852597349)) (lf 3162467)) (node (node (lf 125906229502117) (lf 7379535391378320605224) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 846773496498749454) (lf 1613893) (lf 1613893)) (lf 17114718443) (lf 94568939094044))))))
set_option maxRecDepth 524288 in
private def p26101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4f40dc4e9581a63a52772c08b1bad3b8e72f84c29dc337543cd4edf80fe01d400f4edd8c6a1942390c7af0e411c5e3dd87169db717fc4f449ef9cfa1e624f6c7bb0ed2138a4f4c6470c9215f24f2c5231ce5268631486508e5f1cc4397495b8f821d663c78758920f0b7c1ec48ad92b627944d08169115a144428489071d6a27b24f3c14502fd22b64ad81a31c82279c75789ef0d2e27a445680cd01722e92757c541076e3aba76cc6330ca127a62a784a70be217344f485b91b4d27964ad89e50a22142448389ed1da3059c75ac1450c6239324f5c53f1d6927964ad89eb13de27941e18ed09da71ebc3d68ec98cbe19da4f2c95b13d627bc4f38ec913ca0e741d283cb18f53b264f383c9035a3b1471a81d509ee0d9c74c80eb055e22b416f8c509c470e941e949eb9da63b24456865b1c461eec3dc89ea9c471b3c71189e5034a3b5e05c81ba9c471b0c3cc8eb3077638d40b184f1120e141c6da817f0c52388a76ac53f0cb61a02769c9e7075a3aac4f281ad1da60f140e94ed382da0d9c1e28c6c9da31a5c2a585290a563b3e3478ecd89ee074a764c65b0a7e3b244f283b30d023b2e3dc87bb0f5619da764c1ad07763b1e07581d49d8b0f246dd44d182aa1342761c5030b721952760c0a9003d3afe32d8e729c4704f40a28e2313d93af60a181b89d77059c0be49eb8a7e1a0433f83a3076617f44f289eb1d7306b475bc0f903a93ad61d986809d5f196c7578db09d670eec6dd4eb18966388a372c7310dc91c663cf87188d8f1e7c3634e818f763a02757cdbf1ce53ab63d787ad0ced3aae3328ea89c7f38fc0e24ea9875a39be7378e749c7738ec3dc4ea7878a36ea752c3c51c693a8e1e18ea183a614dc3474e9f8cd2199c2be4e9d8076056400b80ce9d371eec36d8db29d3319ac1e486949d2f12cc2684e95816a049a266c4b309993a4e0b3817e9d2306940dc4e8f837238de36886c49b87068c0b28e370389026e6e1817e81330264002809a9d1b1c9c1ea4e8b8bee185a6a2c2fb1a893a262ff86030af93a1e0a28e47895a391a742c65f0ce93a0e17d8d3c9d0314fc3dc86809cff06ac06f81d0833f0bec0cf4e4d8a0212b4726471d8e621c7273ec7bb0f7139ee2f18c949cf303fc0db4e778cb639d629f83ad0d0139ce29f83b70d0139c61d78e489cbb397436b4e6f8f721eec736c72707a539ae0d3865f1cd315040b482fb07620dcc39087af0dba0712733c41d08ad39963d787ac9cc715041d381a7038939863d887610985397e3b28e5d8efa1ed433a4e5b819a39662f88e5781722e8a72ac4391ca71d7c728c7af0e791d863cf87609c9f1eb43d787bc9c9b130c0bf8e4b8ebe1ebc3624e498a7e196c71c87ad0f5e1ef43404e47898639163b0879f0da606e2371c77d0dc5390e17d8c608da31ebc368465d8cba19da08ac067022939061d58db31c7f0f4c71ec6db1c771eec3934e398cb619d271bc1b90db61eec3674e3582da36ea0f9c03103e51bc628381828b5f01cc37887a70d5516b62d785ad09f1018e0f285af00c538ce01d80ce9c631e8c717c77d0d9538b612c83a09c571b343734e298b523852713c1e7014e09fc13140d18b2217ca066c0cd000e0342700c1e91c011bee2cb863e8aa301440ed86fb041615442ac81f11c42389237dc1db0de21bcc3d387a90dce1bec0f885531c49380609b832f1c01389605082549c4714ec2684e218df21b9a70fc1e9064e188c1854e1d9c1a1b9a70dc3f5097a101a6d7c1e91b5d386609b815e9c2f027408080c09c2b16242e3406380c608422f1c0430bc5384e0d881af003d38461dc83868d671ea4359469b8d36000a170c10105c11c2e0f18041067a081a366c7a70e151aa635486cc882b0fe420a4e0f80c613e2706c7a70de11e160f180450b36081237ac5a30b8d1a7e34f86f48d4b157c35287849c1717ac704c5db0bba14e2703c6230c7d1c4637987a90df51a8635087109c0b0fe4022859b08211be63d386f89c07177c2f7470d8de61ea438646b78ef61ada39ac7970e693806311830c9bff078c022859b04051bae3cb86ea9bfb17a405982629bf714ec28485488beb0a3c2f8c5f10ac617d26fcc1df00a2082a6fbc7bb0db537d62c685c49be7165c2064df1893216e46cb4c2199a20c646104def809a16741054ded816614e26f5c58b0c7937a632a8de787ae37963ce879f0e5526a62dc85bb1351378e3d08de18f1e1d026efc50f094e15222e7c5b9138117362e785610b993776259850909f12d7610e821516b9376e0538275018d3766685860f1aa919be337866d0af911660d5801e88a7116427384528bc70fe42658597082917862f185e10a71375e289819c9bab1ebc3af4dd3836e1d843cf86d29ba3116c2344dcf972208d45cb475b89f21a1c29c46a78d4e1d6a6e6c25905c60b2a6e5c4a1083a121a6e4c41d0942120a6e3c66b0d21371615d838c9b871b6c3dd86c29b831a046dfc6e30efa1f0a0cfc1a506e506560cf84eb03290e261be80b104c50e1e1c48537070d07e60fc85c3048d36f62c585c482270b7c24e80b9022536ce2a081a31b6536ee0d681d29b730bec1a94db789e613a40478454863b0bec18e4db58a0e19426d9c3ab1b6305a40e240a9814a02a429c4daf826e0c2a5d5c1db03e52cde5d5802b004a2cda5d5cbab00462d6a6d6c03b0191) (q (ReplayFast.packedGroup 6 0xbac0934c118b2e1042322cf7d1bf631bc6088a2d0c62327c19d86418c8a15943204f818c623dfe78384c29efb37ec5168919028a25b2213c501095a18c46da87990f3627b46ea8427097d3dee0b8813a9ef31a8c3b94f6f8b1a10427b2c76d1ea53bb6725817c9c4b029c0674def808a166c1034dc388b611c25aec18508e11eee2668e9702ae10423d7c4670a3e19da3d4c04308211e9e2fe84708f3f1b6c4b6479d891610e439e8749094a3d923cbc0350072133a3cac05909f11e3e09e84d28f0714ec2a34781891e119c23881850e8d1dfe29e8f6e8efb1434776477b8a82370a21ac1a7086907ce2c381f28ef30774712477784362d72398c21f1bdd071e2a081c686030784180420b83ba082a12ac1df04a909460ef825084af077c12b425383be094a203c3f5080d07c60ed81f083eb076c0fa44738a7a11ca261c4ad098512fe25684be8d0314fc34041cb8a82072a0e1c541038507262a081c88cff14fc33f46858a7e1a1223cc53d08f111de29e847688e314f423844758a7a11d20f7c1db03dd1c8e39887228edf1df43b747398efa1ce2360c77d0d811b5e3be86d68e871df43a140038f2e000a357c7970d5d1ba63d486e88e9b1e3c3a647078f1e1c1a35fc78f0d7d138e3cf84e28edb1e7c3ce47138f3e1c4a3b5c7af0ed51d263d787488e0b1ebc382461d8f76187239bc7bb0ed91c7e3dd871e8e4b1c9439b441b8ef6106a358c77b0d611dd63d387748d371e9c34d46b98f4e1ae230ec7950c39157e3c0855e8eeb1dfc2af47738f06157a292c7790a491dc63ba85248edf1ddc292476d8ee214923b5c7730a49138e3b684e28e731dbc271469d8ed6138a20dc7390835000e34e80029e1719940d38f0a9eef05a40e2c54103893dd60b681d28d0714fc3414f4d8a263d32103c1e3040d08160f18204881b0fe4206441387f2104a1c4c1e7071104ee25c813a8407078c101420183c60802108c1e50421135625984d4899f12cc26744d38966134a230c3fd08c1103e1fc840e88230fe4208442387f6108a131c1e704c50c360f4830c861f07a4187430b83d20c2a183c1e9060d0c260f483089bfb079c6fe4f7382d6065a7b8c5f118e53dbe0e1852108e53db620e84a308ad3dae2f88caa9ecb28ac22d84669e2727bc3284f0f8be2352a776c199033a053476f4ee180ce0ffc22849b38c6e26ca730c1a31d5d39463da874f8efa1d3a4d9c4ad136537ce3b287b49b2739443a44a2f834606e24d9c6750292398236dc8ad0d96246436d89b30a1228b24d9c9b30a1e28a24d9c5bf10711b6e3658919115a16ec4d98839145a14ec4568ddf0db526ce45685bb0d9624645148839145a14ec0bdc07102f520e628386310e821da6770865281cb037c072801e8ebf058c0b28ec513651d062838eec8d97144445686cb0db722e417b82dd0db51b2e365839d115a16ec2f88d730b9a377c25385271ada3ca42478a2a8db722e42f880cd01722f0a365c8ad0d9614ec36d88b905ee0b742f88c5a8db722b42dd8ddf0be2173465046cb8d963c6c4d981a30a8222b42dd8a2d095a13fc318865502d21e643cd87bb0f5e1b6c3b4875f0386138c25f80d3082e0ffc3a088b905ee0b7406a8c5914563c3c2e64741945a18c42f88741094e022c2284741945a22b42dd8839145217342008da51be6364a365cf6512323b445168509145d10d60b28f1282f712cc28385bf1ed2195427087a10f461e3c3be87410d9610d40bd83ff027a133a7b4c50700e216fc7b3cf1903053d962888a2f945e22b434c85bb1eca28b429d854a9ecb196c27f8f638c623d867ab864c9ebf196c3198f589ebb13fc7adc6311eb319447abc79b0f5b1ebc3d686749eab1e6c3264f538a0e19527a8c54102ca07127a7c13d1d2d1cfe3cf873e8db31cc436c4f4d82da022c0cb4f4b834636c2740c6551d021e62387c7970e1d1ee63dd87b913d719944f5419f8cca0ecc0cf4f498a563d1e1e581d29e8b061439d44c1895a13027a1c0b908b611aa74dc0eb03ad39360a28e4c9d1b0eac74d8e8c9e830eac6f44f3f8f3e1e7432a4f3d8da21ca235ec73f0f3e1af278ccf190d953cee20c84369e7318643ce879f0f153cde38c83568d47000c3bd86a29e6b16242be4f3382ca05fa6d8c541076e36c2798c5bf0ca93cbe1b081949e5b144c045812f025a028c067803f00761144795c4f5032d1b266f086c89e3b19543ce879f1e393ca60778dc89e3f19542fe8f1f0f411d963be87649e4f173465247538a22152a0c2c7bb0ea505ee0c284dd02f53c9673e87869e47148c0dc4f21895a13fc0a4863509853c7e30b878d8f1e1e3278ec72b07b13c6e1e48e349e331df43d1865493cf14044f34f1798a20a840ea4f158b761952789c65f1e153c460a281b89c7f150471f44d18966134277ec6511cc73bf43d643a7874e05941e98e3d1cc53c3e3028dca9e1b050c75e8e3702fd3c2e1da8dc18a7e3702784c1430c663bfe2838efe9e0f3b843284eed895a05147764f0582ae053c00f4f038b7210da780c1a51d7906de05c81b69dff05fc71886509c8f052431a8e469dfb1ebc3cd4efb8dae1df43da4ef98cb63b8e25684ff0c623b8a77bc65f1deb18cc33a4dc19b820712779c50d03313bc6294852b07153bbe2568eed8c62130a775c5070c623a1a774c5b9194138ee71d83d49dcf) (ReplayFast.packedGroup 6 0x3d0c4644cbb8a0e32ec82888c91fca2942765c3590d2e3d6452c865b2116290c76589eaa1170d6434b8f5914b2196c1ef8ecb21133afc7e389c51d7229527acc4ff0d2e0d7c1ac90890c62196c7ac5089925a3b444c04f079e0e12fa843c1691b71421634b8cb0a107118429c502588024092840c35f06b205726dcc3b11b711dbe3b787b4a0ff1904658507d820a2fd272fc3c107e1130e72f84c2a0f719a434a50698dd61ad238ac71506393bf6275854a9977377c8344bb78c663bf25d4cba9176e32ec67b4bb784ce09b45db4cbb84d62ef25d4ccc1175232ea83cc26719f92ea61348ba8a0ef04cc0ba5075808241ce2cc82068137059404d8f50a0e3010c20a45a78b4e169427c506f89323952836c74908d541ae0ef826703e541868308c86a0d316e4528506788021302832cdf31c713c4e319865b1e261a02831c0a104a1418663183151869417e1dc905d84b20e3282dc25905214166177829aa0af0f942a5471d8e3a1f127c0c4ff1f0141560b38efe8e2b1d9438a5053876636e2828c50f0a95413e6da904d93de27aa825c7b90f553bf677e8ef6a0933c4c4f55047a0821e6c822c631208713fc32850419cca18c4742503f970a2cec0858be8a07b1b1c7c8503ba05a113a81cc1a503752f662008bd882c33a3c0be415d82c200240ae50378c6219d2776ce851cf3399436e475d82ca068c28081451dda130c3ae87671bee1b6473c81c2a06b02b400f407d80fa007a819c65b136540c632d8fa0a05f149c2a3502d80721052815c3fd0a7140a627b81d89f731c6c38c86e313cb1efc4f245c38b82170c2be4fb7841a09127d7c76d1b693dfe2ec857c9e1716ec32b4e9581aa070a64ac2e907d928761da86848e4b08241aa46ef8c6636d236dc1671f5d1b2e39286ee8c8b191436d86cb02aa0e844b6c5f1190522e60d181c48d97191436d86cb0a7614442678e970b2e0e8445c8e05143922e636d86cb12da0e8429d8ddf117203342f880b9179d1b2e36d853b0c8a14442678e970b2e25b4365835d032a1e5c0478410973b108c27c4a1d943a303c61a83131c0e318a516c6411b0528ae0b48f0a8db728b45ce813d0db62874514c4ff0c6e3dfa3b1c7b10cf51b6e5168b9d12da1b6c09e864502a20d743b18a2b1d2a28a420784010be2325274ac5110942023c20e84511f6e115a3b1c45b091e13fc3b18e9514511d8e3228511011e375c27a863109861d8c6ea874d0f36119c7dc864ca04f1eac3394b9d945a2e7450e896d074205246075025897e1e74237502388d61f0e3a787c28ed31da425f4b9d945a19144b686db06ba0654044808f010a22e40668a29081e02e42008b9ca043197c39b501f835603c40e8501d8ed2130a39cc7390f451e7e281879ea0371b3c6fb81851fe33fc40e150199af2405e2c58dbd202b15b431f472386e61c8c3db4e4789fe391a809c6e50f494046310863ea01f028c063500d8cd61a52805c41d0901402603c816f032d3e0e3688e651f05401e28f846a9f9f3f3c233500589d213dc0cb500389ee0662800c4191b853ffe07880f5003d3ff63b6864c9ff708340324ff9811206527bec0891ef93fde044819c92331db448c4ff58b3610527f9c16d03393fc627084729fdf0ec40d38f769fdb17f423b847509c214840e14feb8bee1a527f4c057048d3f9e1ff862909993f960368f909fc713cc24446458c8a22e472d896c9fc3059c4f3446987fe11a27efc7590f821a0a72ac4011caa13027eec03f08213f6e3138dae9fb314fc0b387390f8619fa7ebcfa50f813f56238895b0cfd3f4e3cb824c9ddb3bb42614fd188d63f3e28f86729f9b051c31b84c29343268474b4fcb88d63f263a686d48e8b01b428284190b7210dc3a286a91f213f1e32d8fba9f8b024c00881589f870f2c7e0c66b0d1d3efe06680b917c53ef63ac86e09f7717f433f4fb987fe16cc22a4f9b80da3e6a7dbc5c308293ed601d80c69f6711c47d8c51f0cfd0986130838c9b6337dc73e89e593ca36c27d7c635028e3bfa3c1c5090f053eb63de8fab9cca3a127d4c5071ebd3e9e32d86311cbe1d027d2c75908e93e8e32d867e9f4339cc4f78db48d3b12b422b8453082e0ffc34e8dd5097d3e7e0368f9d8a0a3e6e2dc8f999e323e427cbc1ad03b13e5600b8158890b18142424e539ca612fa3bfc6df0eae1dfa718cf911c6236d2353c6a70f693e4e33286809e9f18a47a7447f8bc211fc2304f9182ce060a7c7c41908e53db601c840e923318c43cfc5b90c991916322848b1bf628b43cf89190be212642478a291456143c046841d1eda11442e1896d082a05140218c129f1b03bc2424dd3828a374c3a04f8981de04b27c3ce7d0cfd3aee0ea84f70a6e1a5274ac4010982119c3cec74d0ec51d7e38b8db88c8b191448c84a7094a28a45158505083216e43af8067086e1d143548ebb094e28a42528a2b083216e428284370e7a375409e85f112da1d04655879d145a15142a18f868f2311c430886a70f211d7e32285f119561a6448c84a71f123e2c3af8a290b7232842528a2b083214143cf8f7102fe090474a4f8b873a320a74ac45b0d861b140c2874908e63a542354f89894e28a42528a2b0832116c09e8a290b7214142f88cab0a8a150c4b68145145a133c1ff8d938862364c2334f8787fe133a7c2c171003d3e0e79186749efb))) (q (q (ReplayFast.packedGroup 6 0x8645b04b5799662d5a867c009019143362dd88aca19700d404b50c9869e04dc18750c7979e334c1358cfca18b001c00b815aa1870d6464a50c18432087466050bd8032003406750b9836614e285bc037216b165410148379fde209a41ac8371069045e05c8116906f0bec41b50b385da0fc282cc65306c9408e04083649967087c6594fe7802e057a7cdc0a9214a031a703c03b02bd2b0e05f81bc957f14ec284854a956f03345d24ab1807e295e05180c8949f029c0644a41808201142674a3f8ad2002c2bd81590c7e3a5a3e1c76d0d8e1f0a129c6f904a528be28c84709387141c2dc806d03061b2421c497d8c0a371a463c50702fd02061ac86530a1214ec2a58697010226043298dfb06b20d7c04088c7094a223432d86531bf60d641af853b0a12415c04088c70942122c4be879b0e9239943398629099a3a5c1ff8e05008611bc20880b50176164c82c896892fb3b0c4bd48c78a1214ec46387bf0eda1b1c2cb892902ce1f0e28387c31b69231e7e3897c9083075c29a84f5091103c63b68ec281030d641af86530a7637ec284854b07be1a5c38280f1010224b446581670a0e377c2528a531e86295c20c853d21262afc55b8ac306a208c4558408186b2194c29d85091bf603c41af865b0b2e020425284a110f223140b385070b7219543cd87a31cca38bc33987c39e9e05fa040c3590ca614ec28480f10a960f7c1af8929118e210442185071bbe293c2dc86550f3237dc7a580811385165e32d85090a7637ec245845b1f8e1ef43a48e6508ce3f9c339417388b617f423587c30cfd03c61ac835f0ca61424382853b0a961a5c1f483df1bf6415c078817318a642dc63d41738916248c52285071f3628fc2508a410172116c8118fc681e30d641af86530a121c1429d854b0d2e0f7c82b905f070e093c078859702e51c16284853b2166188c6d790b48b2f141c382813d099e3a5c2cb8e0721711c160b3817f0d8a1b443828a2f135e02dc16c826ea173141c0b386291b6a415471887990f3604f46fb87051cca133c2cb90110716068485c8e39138d42e675781c31446041407f826e82e724b473088fa81e3194c284853b0a960fa41ef905706be0d647bd8eb3035a42e485d817303aa0e1c1c580f103ce0acc80885670b2e16642c590bca17f164431f505f8ca6142429d854b07be415c1af8359217e06bc12c905f070e3f6c33690b5216542fe85c9048a17b007c2678035049142ee284853b216313348588e96a173142429d8e1f216542de631835106da310c6268231056a32043058c84a16b18fc2cb84cea1673a5c26681372163010c0ac50af8a5214ac1c649a18a0e3fbc0d386df01361db409e89a0a15b096414950ab8aca15cc2f550a9872a3daa4f7c65b0ca227bc33f408181020392853c5dd08c1020617a83bf01d63a8c0ea808109d614ac852c03b007e133a851c07701ce049a072cf7b01c93f6e1c68fdb070d039607284599ef6075c0ea817308b102067bd8ea301d605cc0ea81270356020400f4edb93d21a4a3bac0e101ce007a3b9c08100ee007a399c49d08d5197674f845d8d1e3b6c348441b88ce101c399865d0ee9013e28c845b08ba27b43b9804f083542862b28308a13f06b40ea509d89d613d422a40e9884203a4241509b8b022eac70e820aa0a70024185471d93d61c74829509985760762843c9eb13c53dee0d4817103a51c6e0d48f7a8dc70ec40b49087034e1c6c37181caa12f0eec0ea509582e23aca848c6512117398c33d50898c66321a38ac6351e42052438a5081835214e283fc45b08e941463148efea09309641c34fab8a661a427c2c5fd0d053ae60a28c0e9cd3189c1854cbb82e63e123d3c49908b610643d346db8346026a329c65319760d7c36d8eb91ce624d43198e68833f067c39087bd13d539a60d2865f1cd2240c7d587bd078627ac4a34eb999760d643208633190e18cc1f283950be236aa739c149145136e6252854c928713fc281894291e70ee41f8465399761b6c1af88f50c6a13fc329816302d2239475988ed209223dc1e1c6970785194e1af86db197623d431a84ff06b2194c47b86510f3237dc38b8e7d20a623b46dc88e5077606b40ea8fc701f223ca6dcc3b71ce60d5c3418523041217dc0e580d305d20ee4166465391ea18d427f86970ca616e447890510a5214ac3208bb711da422c6d546538d2e0f0c47286530f321e8438b878d1b72422447646db997618cc8408359197641fc1ef86970db6141c4cf81670c66196c3288fa10f32255c38b8e7d20a63f1c4c48eb91335420665d909107ca050c8408c0e9d470efc74d43c38786152c27484eb1d45424e39c8654a123424465d4ecd8a1e129c22b43c38a5614a41e18ecd07861a3a470c53f0a7a2382848d0810286305a81ec5072079423e1df81d69d9718c47834cbb99763b2c1ac86411eb1423628784a70a9d3d663188cb09e8716e45294ca58b723292726c1671c9932ee1ac8f430d8e1db47ac8a4306be24ac2838ecb0caa32ec294852b1956422e2f88f65872a417a7a1c35912fe3b2c3a58f430f161efc1ac8f5914863b2c7b28a5921130ef43358dc70d1e17dc274854f091618427b2d0891d7e0eec4e24f5986b20d7c4958f591eca3f963d88ec89eb3197c1ac8ecb12fe19dc3da874f1e8716e4528850f0a9e122c25084a714aa) (ReplayFast.packedGroup 6 0x3ac46089128a3e7111c3cb8410a3e30b6405d8bc29bfb37f429c45c3849a170c8f651ef81ce083416450139b6a404c7f751ed849a09142d48dbca33f1a5c1de919f0a95469634b91a49f3301ac2dd8f98a3b71a5c8ed447f88fe1eca5b0c5bb16c13dbe2228f6ea3d704dc192830aa3d304dc1c54eef89fe3bba8f3c58923ba38528f2c5950409478e2ef85eaa3c3162c80a85c6a3bf16242e291dd8ad617aa8edc2f31cbd47662b185730c7d475e06a8472a17f42ac85f51d58c4219c42b190108e630edc39851d380a602428d1c6972345474614685f0a39f158c2b9863ca39b3554667822516e935666858d550c1635628e5c2d91a15472601f8414a38f42ac8db4e9582ca3a52813c65f2042409a8e2c2890be1470e24e8c9aa383140c84850218a8240828dfc1691dfd46f6077812aa377097c1c651b98b3208128cdd19b0f793ebe7d787b08e4b1c9416351b78b2218f22afc35306ae0c042d0855e93cb1b7c4f251b58eda1c646da83530c520be41a44d65878235928d9c421091146c612c82c6a35f16fc2008768a35b02b416651ab81ee007a7b4cf69143146a61de8dc681970a4c0654fe99fd209328d3c6310c66290a7f4cfe9012546961de83ee9f270ed47c951a387820fba8d0c3bd1f81467e2748fc0a33b164c83840e3883a038a8cdce65206d46668748776a32f166431f507ba1be41ec2f551958cd637b41c6519385ca0fb20fdc1fb069d46463cb8196a31f18cc7a8918d9cc6193a8c5c78d0e5946263189166a30f0eb41d289d0a30b0f4c71f87290a46399477a4e678a1e1284733518388b603540e18fbd08e5460679c86549cdb0b6c16b88ac8d030ebc7368df71cfa1a0216ac2d507b145fe1d78e3f0a4639ba8a1d0070ced01f628784a1083a113c22b803900f93d46319867a8d030ebc34085231ea138ee1d48e3b22853d9e2838f66a2fb116c20c9158a2f718cc3188a4a840f098c2b18206a2f30fec25a84f8a2ef030c062801e9ee714340a68f728ed313fc3b45175860604ea2e5c5630ad6172a09dc16b0275400e27490029e5705bc03244e789ce3caa896c08b226e44b28b9c45708a23b762c684148e4313fc76e43738f7a1c841b951719036207c00f4cb38b7232ca729c5fd1e3e185c26d8b5d0f0d10c67298430a2df05548b2455f8d42157a8b6c4990806119a8b5c6331c9145a62fe868312b641fa8b3c4ff0b7210043b45021834e40828b2c35d1ff10d161a783450c460c3a8b1c16f00f6065a783c503080218d478351618bfa27328afc08f06ba06528aec3c5213d456e1d491549dfb07540eb852b1df9456633285fd1fa9455e2dc849908b610643c851558c6239228a9c50f094215228a8c4011d95453e0eb81d509d614ac2a4514d81de181424346579d2e44a431483ff0cae378c218514b894a152427384eb090614d40e850a38ae207940f385770c0e0b1a6ecc2eb2145354e6ec8d52a0df13f48374e318a0e38c2785c5071e153e662838f989cab13f472a514982e207428a3c2671a2d3e462838f908c3b12bc30e50e98b4638527e6c05521d1250e283894283e714047e641db83b607ca8a2c16d1d6544a62849128a0eb0d0c83a51438cca0ea4340447f8f1a186221ec539015e11fa211c059087a108a3c0c45b0f0145060d681d0a27f05b40ce8e7f1dbd44f6176812ea2770ee41f551398c6618c442251378ade159c2e344c38c6e130a0b9c48f02e544d6284853b099944ce1fe83fb094a03bc241513187f20fec2b785670a1e129c2278451011a171a897c3f90af2159c28684cf099a055431f4cc38ce214e265cc18709f12d962dc87f28eef2d5c6618777197208845b2512d87f20fec289845499cf42746eb4383870614e2661cb5716da330c10b8ce6a257219c200887081c7038c22f84828c2b127430a51298a76133a0ffc39704b207fc1484e878a023a1a4d0c3b113414136283904d0ca9449e28381670caa1e6438b8354a24b0d3c2c883450c4618f27dbc03f0b26105203bc0771f6d448e3188a0a8e630ec446941dd83ba1cc2715ce2b060144860f382630aea007a85ac03d2169447e2c7803d0405447630d8300a237088c13688ac8d5f1abc37e5119834e3d4288bc58f047a440e01b8202846708cc88146b18d621bb287fc58521fd445612d801ea22726241d9899ea22316ac108510f876623da886c02b013a03040fa510b8b520842884c2110591441e02b8053059144162d485c6a1f7069477550f9a1f643e44ec4e219c4207d2881c5a92203015c1084f6782ca3d9a87fc02b03e943f66df86848bab17542eb876f0cf141a61ac83ea818341a406050fb876e0ecc4e4459f809a167a87cc3b114c143de2e98254a1eb03f406450f380a2082a129c2530dcd167e2cf820aa1e30e5c1c650ef80a2167410550ed80a603ea875c02b03dd43a60c39076804b00945d550e780562eaa763c3bf1d8d3dde32f83b103463ddc3d686dca1cb14440cc50e385da0faa870c6230615295e019811914ad437e2ec85eaa19701540c390caa1bb11242c680390825409627e9024a1b704d4055801ea1b3140c2dc8ffca1af17f47ef87a6a1ab143403f8153032d17be2ef859504fa17ba869c5b9102932563298c94a1a30c3c1a64a118b762842659c5bb12c52d862dc89f496af2d5c111821d044e2d525abcb57044a)) (q (ReplayFast.packedGroup 6 0x11cc8038a0701a602d47be480b9bf6129c2528a6908b6122c8b78155140e44a42dd864f07fe48c23d1d22502fe37ec24584a7094a1e2c84847439bf6122c25384a50f1624e43a1893a8f17142431486331d6244d41ff87a302aa291c3c58a488f4724e449d878b8a0616e422d925880bb0b2c02e82108ee33dcc00f46c98cbe3ab43cd44058b261644266418183021b2479d41c58076056a0c1c0671e7505fe20281a31dd610140b292251e1a060c0bf8a4b038a19143b8908d1bbe4a7c34c47718a0e29ac2dc8499246e1294537923d0bee17f453883c70aaa096417382f9058e082489341c583463f24950848b091e12643678a6f14d637dc20e8ddf0386149c069848282ff101478681a302ca48946fd85090a76489c24584a7094a1dc40bf8a47149216e40bd80f108b610644f986df0f221dfc0e285f701a60e8c6e6417f9bf61294253848b0a76068c2838165101616e407886df0f16070c30c80d305a219547b387a300ce38bc093817f027a4912405c50714d2116c405813d1e661b143a4846707fe155419791349017116c29d850902ca44a41ff84670f861d2a3b8cdfb09163f24322451d86660cd474b41838346141c0b2851d14be197c33b92ad0f561ed43228df70dae38bc0e190390306034c05a80670caf0b9c093451d8a0e142429d86570a3a04f474b87398c52424232bcdfb094a129c245853b0a123c340d1850702ca21344278a5b147a29747e485b902f603c422d84190efe3cfc322865713fa1b7c3a580d30bee0bc40e2846b074602d46ec82cb04b63c1228ece911c6e3cca202d225080a26443188771094e489439c8405a44a37ec24584a7094a05942a0898d131e16e420c90930a3a146c2024771a2ce2632202c50702ca1504407880b131a263c2dc80f108b6106479f874b0efe1dc48b685fb0bf2119c06b80d9095e12c42028f78a127141c8494fc9817e4ab49508fc9200d4abe0fb8259072e0a4a956d2a122a33bec33b47398a0e05942a089910c62454439c898ca55745dc148446988b611a2954c4f522e53ff67fe87bea54f1dd409351fb8a0647ea79ec33503293cc62818f3087ab0f5479e81baa2eb06bc8ba52a5810a05440ca4dbd8b4e36f2951c5271b914a8605f81baa53f0f1c935c39724d532962c081f48e1b1c34652529d85b6259294dc5271e5148961d58169244915561e3928c86030c042aa81f49ce318c473852998f7a399494bc65b0ced4a5619a8c80a52702dc0dd529185ae0f6239cc50f0e714a3e0b283ab24494a361cb9048a4574294064440b88ce48ac339404788161e5c8528a41008d4a2e27f863121214a261d583d2a50f02e424e81bb22871b5436c874d0f6e450a800c48d20014a1606b8f789bcf379c3275283894e37ea940c5110a9128fe00d8a3ea4ff1374328527d8f6e3a1237dc4cf0df63a5a93dc0bb228549e639483d8a4ef1d2473287af24eb48ac33d52739df606ea3a1c5030b721d0c33d501b81aa116c80d81ba9e1b068c0b285071e1949c66d980f10dbd49be05c8fcb1dad231e74788c6a4db022c1739177025d49ae12c90ae964b2c94849526985660a527a0c5030b723d02508c5b91421499e2dd85b9140d498e2009262a4cb16ec4ff526389fe12fa930c1f7049946563d2872f07a5300e2048db6978b465429c4b6f978a2dbc07f8c02881b164c206525f875646160b491848d6b107425191728d3f1a7c35a525d8a1e12842a3525b8b76193a8cac66b232a0e342f4c5e908c137462488dd0a4b310646c952578f1218527ebc5fd1fad39e673c8fee822b372c73380d3022911b6915846c8e87106422d84990f561ed43d981850e9e1d0c3c6847308d63cec30c80d3016a019c1688126a4ab16e47a952538a123ac2928c50f083a1284228524f83ee0d9a926c0fb0589484e31992129fa31d247328fd09dc30ffc2374739895a141c7708651082e1ce2925d0671baa49263cd8ec2a48f04f489452458a1242948fa524381762f8a8c5c61923160f6281dc4a1083a143c81d8e66a483164c2c4844e9dc3141c328879b0f46375471784bf1dc2060a91fc5b9148d48f653585b91e7d48ee35986aca47316e430c52379936477c64c52358c1611c28c7c5b9231d460e2a09182a467137c3b54feb8a6e3faa918c79b0e92119a8c1c45b01aa12448c181c309be1dac36e522f88b6409a074c4a501d148b60698dc8a4570ffc3149134a45312946fd44c3828e130a913c699157d38fe32d865f14c11c362c485c48c3705a471f45af8e561db436387191ea636d446386f106a60d5c30d81310e1901360ee804d0b5d1c36180870d03b948961e98e3f0e52148c75652238d8e231a910c5070e4e1cac38b876d0d8e0d4c6da831702fd3cfe3088f3f0f15487e22d81850e6e137c6e1457b8ad215ec31f521d807a46e280ac56120291c8e3918e84a437159c2bc863ea43316b410851dd8ac247728bcc56f0af2192c8bc4cc38af215d41fe8cc2a42f159c2b785c4a42b169c2e252138c622962908c5690ae2171a907c5690ae207940f185c5048d3fd60228ff4a41b158c2b585c6a4170cdc904c0410409481e2dd9180a40b01ac7b3520388961732864d0c9068d48062dd8c70a3ff158c2b28670a3fb04dc18651fb89324602667cd0b199e09b45e451f99c0a44d28fbc61f0c7e158432551f58a12) (ReplayFast.packedGroup 6 0xc5c61f4fc998f60db462643018dfa1bac38783009efb16348e44ddba4da0812031c0630422018427c4cd587724a3262fc3e518bd331e06380a503a1306e61a8c53042a310a60ccc1b1832335418b8cc69837376c60d83151845376e18c83131a851c0e0818b968def047c0198dda8d63009c358807284171bdc381820b0002095275bcab114ae1142756c4a70a1e151a70cc3bf1d6d2de60b6819d227e04740d481d093f7196c3d38ead0ea927e60c28df703463fc2076c4a501d923ce0ca91f31bf51b8e60b831318d11ad61978dae882b0bcc35a839511e6105435a83951f920f7c82444158d6a0e547e4835f225a0d6c20a92830116144c37189f9032e05ac18585650ada42743c2885e93f34a0c20a8fc906b60d7c89686e30d6a0e5409b815f0082217a371c0c51c3227e235acfc90dc60bcc9418415257603141af912d13f204f4846835f225a0d6c1ef80e50116144c35a84a70d2e04b406989fa94ab123c7be49fb9f0227145218a5914aa0ec44d1c48f22d11b8e7e492bb05e64a0c06286e3134642324fcc08b0a263f8c0cb816b22ed268e1ad835f07ca022c28984a70c8245cc27a841f0c662de2371c51301160d6c1af84a71bbe153c09691730a561a5c1ef80d309ce3dd409e86e313f63be44fc46e38dc628a450146e38dc6268a95dc08b05e64aea5bccb1516f2346c113821b1aee33cc2d38210a57b04d40d94fb187723ec280ec4ff20393f2604582f31f924aee253812e9f93022c6eb816f02d61054898917699cf3b2422d84ad0edd268e4d58a29134515c61ca8fc8882b4a0c04582f30a2615a42b8800b00364aec20a8ce706b642740af8196a13b022c2e3909c99cf022c2e38ce6a577078c0f2835f04891ac635881daa573477470a84548f1718cc3c55099879206b47e08dc709ee4262630cc6d18960db463052b78eda411286dc19d0332014c01a90daa56b00dc2c782048e173fe4044870b0489482625c84b302bd34b69048d310c1234b2904c60d0c163662847c16d211d4646286815323213a8e0b68ea28397069c0b483b1039546b61a19208a047408c6694bc5879206b43358bc484c746b41314dc5835a19ac6e28e9889a3143426840478a16011a2f3c5e704c54ac63688e6525614ace36787ab25633a4474287a3827a1e8a103c697157d0646194827906f606441868017040d4aa619c91b8a54f09e41988200a297088c8734cbf997e333410e8cb4a047345c1368bce973b16b45ce4fb185ca0e541f54685826a056223cc08f1ccd11d6811836283933ec423a40ed81da452c293852b090613d40e841c78392071c27085210a4611e44ad8684a0db116c24880d50172068c0e1906d0db94a960b681d6a4db0024002830b0ada08420c8c009000e0dec13c82630ae60c3202fc05b00be13e40c88362a4b331e462883e718d5461e3978e22a2c7033472b5059a0b20d8a8a4c3ab230d419e27e90669fc7144c8b1451583524522027c515009d3e6e2598f9a9387127c4e1491989fa2462213c167084d1a4e7f18692a47b39f47c94dc182d23702918c3c720193aa632d8ea8a3f70a5c8f28290980309641738296971b2e340858c00a35712e425b830a89470bc4126407785d601da0fdc35903f5038e25180e2a2eb0eac1eb502b896a40aa321c5670af2190a8b2c4b9096e0c3a795c20d1e55449e09e9050a15b0ffc7e740f381e646aa838c2d90c31416e1e3845c9fe3116c06a8ff0a00f0bac9534fdf86ba4a92760c4f102de3b027e4c2e721593df62fe8fdf1b8536fe6df81ca9ecf13d48b9804308a109867098261003d3cfe0b5814b032d3c6628385bb1e32279a799c7c313c93c1605480ce9dcb0ec452f4ecd89321e9c2fe845b08321d5c7ea851b09c53ac674b84d50a163812717c4cf18223a5a6f1c14b22e937661738259058937360b483ab039136762898153008d217e173905a901f3b9c74b47a38c52494a3c8c13d01351d463068c6e8e6f0d8c63547259302051c4cf46c983d2079c1c346019bc63b0a0bfc13d1d210386945817f0e6e48944c8860114d6140c070917b2121038624c81a310be218428886c914160d7404492a522ca067409e814b02de007c39284a514de116c17580e1024e02d4061846b0c8a1d4436c8ac28e4b0bac070812c8d9312642dc81691e6247ec3cc87a10d920b4416987171cfa1e3452f86451d7e184412c8a710bee15541e382f90e491806912873702fe129c04586010c8245ec5258f510f621db432785b31d9a114c73384e720e229bc2c9848f1b3918060bf808b094e144439b860106ba4a949548ee48c03377c2948527211a1a640bf808b094e489439b89910a22282c2dd87a309b61e44537900b1cce4944300858d0b8d1e4634c808b10be2184247845b0f2217dc4078151029645cc279841f0d2a49b41e385f1073a35b2407c08b032e458c273816b08a2115c8b9926d23ce00fc322880b817e2f6a3d1c5bb0a4e19543648a5f1e524a7c5378645091e0b4c8c0478ba4b61e6c3a1ce651ea110ce20c848d08651a766f08f3a82ff1cdc0bf92250a8224f431884ff22ce24e428784a702d21d0c2d985bb0d3a0234486474389fe18c4845864c8e6f37ec25284a7091605fc91285410f161d0c3d184d709b6140c4c68a690346116c4058a471ea249dc3d587b50f361d5439b874f24b6)))) (q (q (ReplayFast.packedGroup 6 0x2e5a309c6130e811d6622d865b0a7e3e8c7ea87bd0f82137c3b587590342451c83f46139eb617c460983c30c26248432d8fed019a21dc05c849d02e62f6c250891c9fdb129c076891d091e326a309c5f107863fb40668e5711823ea445a8fa70c2614ec2cb915311793fb69648dde9eb7304c47483c312ea196c2838fa50a763d6c4b94fa58cb6143c8a985491bbe25c4245888b1cf73f1c22d85fd02e618543e081011f49304e609894b11d239ec445908d25061a5c4b989750c6240c273dcf6b0d2e17c44ba849d193612844b880d51f8e07243e087591fd9304e60988f91cf6246c43b4e7ba11a4a0c34b891f124218c46e9c3b71c91304e9638c1313761a5c7b54c138346246c7b586970be223042539283193628ec0a28dd30c62304c2328e7b19514b1e48d8e61113a4a0c76889b8923703f472d4741923625bc3a08e5b11751d064b792c7136a0f0c0768a3514623f1c3de8dd50e82165c51952c98a563b1a963c96f03464b1c29d8eeb14654b1e4b792c5146a467c1038a2521f628ca962ce6112dd3c7e0b2906c836f068c78f81b6a57f4afc7b68194a0e7290483952c38b7226d25cece0f173910c627e8401091a1064218516381fa458a743c1a31d0d38de0d18f4b25821b7235ac6230d6905f671b817c9f8b00d47e24cef814636b2671ccef0446338a960c6d11dad4afe021840ea57714340b6908f232245e47ff4e83874a3a0a94ccabf0ca54a460c99218a4830dac18752238a1a133270dc02f1c354476098911ca44331341358c34a40b02ec05f8872a39f02ec31751bb8c6622328d6d1d90be52e568d68b9504ce2e428d6c26d04d230ba8d2cb9b04d23132817c2650be1187613280cc8b5f18742d74ec18d8e3a4e2838e928c5b1cac3638e928c3b059c91042ff8c5a0bfc30e4de59bca19423e1c15524a51b860b387c28d970b8c14841c98dca1f14370875901aa17f40e446bb8a1e1284817900a8b0f0d6c76044078b0e101c36581da892b0bd4044812688ef106424a847689830514260400380061aec06d4e5181d603948528797024d10f676283c90cd613dc21e81d48dab394433b446d8daa1b643a687b70cee19ec28f846ca28f034c0ea4fab835a14e2349cfab0d25450629d9152808f055c023512d801e03226e8c0b91ba143c61df8b36a0f314441ad81551c56065280dcefb03790216042819a9ffb0e1c1c681af21c105060b681409e93068c05c849120353c7e4fc86ce9e1f18143484ec1872646926fcc6290cf5375e075915c9abb19046ae4dcb89e6114259bc16d225916662cc91ac8ef306b433583c90719156670686f91bf215643bc4027804e2cda396c5890bd507661e580f90d2a14cc29b848909ea076235fc08f1bad1a0e24b8f1e82270eb41eb87271cfa3a34341872d0d7e1cac3b68112936f04f492941138bee3b0c2fe89b5136e372c06980ef02262272733c0a50191393e3208c869acb0a8c1c84d3783d2079c1c8475f8cbe3bd45db87ab09ba1d7a169ce6d0c8a0b4c16c88b099ef2e5c07f8b4699a705bc3ca4c49986231241358b96982f473c06848e38c6218ba2f0c6310c66271223dc16b1d8111862f0847b08c1237e1ce8c5291bb16ec90248d999a641e48a38cf691a318c47428df31ddd23260d581d0917f3ff47c948b39a9a0c5c60e48a999960c5469c4897803e384c8dd48838462442a3efc16d228118562fe865b0c2a3e1c3c3462f8c26232402788d906e618cc31786411aba360c32983e3072a22cc69b82d3117d1f760ae8c168c270dcc02788d90772013c46c862f06e60e4c1f88613115206b40ea81d3054213ac857854a8c27013c46c862f06e60e4c1f7865311660fc42dd82d10fba220c3178373009e23647a987990f4239f43c68ebf0c26238c2fb91a88fbb0dcc02788d9072618bc1ad83ef009e23641dc83728c5f013c46c83730c5e4514454869711c619e694c8ebe8c5f220c33c85b3009e23642dd85b911662374329804f11b21a5c471862f1106059c3ee88df1f8e488c3df47dd8a1e10748a9903b0942149c9208dc909020abc6a9462f86e6013c46c8883112e050c4648393027a19e42dd862f1166194c7874679809e236434b88e30cb6141c1b986551d021e641db8e7d11523f1c0d68e1911bd18be1b9804f11b20e4c2dd88b30ca607dc1779125255d18ae15083ea86e718ac3de8e6506e6238c46886650ced18ae1b988e313d6234220dce4f1d910dce02788d906e6106c1cc869711a20f0c45483b1009e359446c45b588d6394433c441b917e234432f8897034a4ab21b9c8c911a2013c46c841b1152225c0d283c311c619941d983728837234473588c886e70bec1b989ea809f013c4548e41112d05067a48752809f225c3ee87df25223b0c46e92bb21e21c9c394872b0e923994363917311a20f2471a88830a0e059c6da8f531d263e44317862b0b6616d40a080671cce237c027848f08354aee75488e2a5231e643d28e7d0e5e43c473b88e2a1e3225c8b988d1035a0f243358e351106059c9488f09117e232412c90f0887b10f434a51c98c820e6c844512d8a2244b495251739d9245a68c387b6a27f461c3d2512da1b6074a84ec16f00f6375a814d0290d293f7635187009c5714ec2adc79723e9154e2a9855b1c5607d2285c50b1fb93fc6288854e9fc713ac0314c3f8626) (q (ReplayFast.packedGroup 6 0x20ea435c7291c4520ee74886d924f91fde1e58e9a86e71fd41fc800d003a20ec1b987f7225244d4433c15910bb0cec1a08c6a8fef485c2bc85670c7a21744338b650fee21a63188ca290cf219c2dc8ed110c9219e1d38ed1104e0f2c1d28c8c90bb434c40f863110a34634742484382ce424a1b9c1ed06e51dbe32f853d08b61dba1b9c373208e21921b9c36b001a007400c80150a0616e4421917124e2195441387a50e5e0f2c48392a501d60dca421c65f1ec520ee2ba856f0c0e485c0e683f90d3228cc43385b91b2a2afc8954833a07a1caa3fac7f503da411c43048238c62218240bd12920ea44d23fac7f11022197c1fc81a51dd621848949135027a18a472e8e908fb70f048c9476791523532316c3bf1ee90c360b29182839b205c18688510fb61fd40e6885d1ac2141c3168e22861b20ec41187db0fea20cc435866b0ece14ec186881690771f6c3fa8507039a217440b83ab1ac21b6a419c1cd1d522172261c50109851f6e40b88331046073442e80e11d1a0b7c3ed48338a2205b48bc883302da3b1442881ed208e21a2419c1cd10ba205c72088228ef714342674767835a40aa35fc13d1d25073640b81cd0fea35841fc81670d7e414489a46bf839a1fd4186c1671d6a21a20e6c1cd228a208c0d1830d0b0e3abc435430d839a07b42bc85670c7a21a431891451046068c288800d003a210c185815f02923c8460f8c230ece0f6c82b86d9039a14a4295838b15860e5441d41ed8a7644ba0e6c85103da210c40b81cd10460ec435f87f50ef604f40aa830c8ef7214440b81cd10460fe489488690c623dda35fcd610ef507360f6884310a207343fa835b02da2d4443488d1027a43920e6c851102e07b442183f9096a3b4443483c30a761424894913510d6330c8bc834106760ecc0e68d468c87143435f430d91a221a20f6c1ed10d20c4490d83f9226907b600e857906220c34428800d0ade159c00a84bb0c6a190c17d8d3b0ca620cc108820519d6332410a81ed1a0a0b9441d4dcf847a4ad2367c7b90d9d35861fc813d028a44a44344ce78c623a1a657d0a5201d322e1ca85f0988f16442be4c1384724aa25d2c53b0a1e1b82598c101166110ce20c840108b610cc7a2847297430d6c5a84b939daa18c47d64b5182aa3bca519c5fd195d28a68508204944b2d6410d8cb692e30bd483448e18b723a0211fc2df02ce0eb471d823e917b0b7c7a048bba0b231e23efc419092617f47d947c1828628a23b5c2bb09011d062598bc48d7f055426941dd85be3a320e4c1651e65071e24b8b50809f39f47c24025809e0724012896d0be2071c445849d1956326c34b85431f4a25d20e3c96d019a17c40e38e570be2230434b8caa838f25b433e891b11c24514730889c804b072402781dd004a398401281c71bbe129c29385f10ed5071e4458645075e12740e389710942454c6458b930a4e0ab480540258c8a009451986bf0a761f7a35fc6450f82222c8a9897102270b7c30a40258f8222f4012889d035a22ec45b40258f821914012816d0225009632282df019a191401280b90e81009606686bf01720092089c2df022500960128b96917b1f0451284a1117a033433e80b90d322e9245ec89d117a05b40e881d301a60e8c4d14a258cfa1a647f845b781f222f20eec1c9009e16dc0ee87c19bbe14ac5128ea5073a1ef43e045b7809e07745d0889d0b6e23025d0c1dd019a17c472b8a331f152e4e16f8c5696a30ebc0e34a339d4a252a518d1550c5d2896941928b137126d632d92970bfa3e1c3d541f18cb6123c22d8fc70bfa07c47ea496f8e8e11aa309c5fd0c2619fa470c96d116e2384445496da50625b2470c8e10942454c6fd852712da402c460862f0bee19948cd8fa291c3238494188c10b2e22f2470c1a512da230445e88e10c5e1994673476f8ede3b224b6c511094e4234796808b07d206747b3819491773aac32247df92d6456c4b947c18f8205b407581d08f8317c43229149079a35823dec16d1e8d184e8ac81f1a4661ef20e4c613146a072432281f11d5628920f8c613146a072402781f101c226d471a87df01da0e8c06989a3146107c6322896f1176033405c81f10e81184e02781c90c8a48944da85b79e360e744b641c9809e07244da83c3228a28d4512851da0963b220e4c04f258a28d434b82071fe228cc25686310be214746d584a50c8228c42c3845b204e28920e3c5fd039203540e3451d92de3efc45d423f8b5e0f5a0eed2250c89013e027823f136a077430986451bae45cc512423f83ba184c07041dd809e17c4309864511760b7c62d82f70c260772116c0f922b907c632288bb019a0b7c05c8b93172d013e02785f103e24a0c945891e83e323a40668e5710ed07766398213048208d4116823f06c6328461d8c4716a20c442c081dd03e1013e28786130f82377c2db86450be2033472c8c831da20e84639851d009d16de2f88645019a222c16f8ba318b60bdc1098c73048208d4116823f194230ec6238b510b6e439c0eece1d03b92e4e5cc80259b9e09040128581174100961098b971b9e0904116823f17422e4c59881dd1c3a00923e0c6130be232ac3e086450be214ec60980cd1cae3b440274c138a861f042f8853b0a4e326c2478f291da228da3e0c5f10a4e32ac2a191c311161dae64d848f1e5225c23a0c2f71cda) (ReplayFast.packedGroup 6 0xcd4596858503ea1b9c37486f90e120af454c82550aba1a6c0248883164e154e11182690a4b175c17091870a4913961ee839c86032a5c1608b2084af095c557428b843a2b5212bcabb06622af2115c269013e095c1458301154a2bec19f822b16090c061988339154e08ac58a428b959e2b4454f833504a22b6c37e870f062d095e134809f062207ac015825702620a2c55242578aa60c0412b428b84d2027c1888aa7153e0cd40158aad0b0a07d414586e6870b2a0c1988a8485171be4128422b862e1a8437f8250833712dc2598dea80d32c0455982691442027c0f1887100d2084c1158a8316060e1456f406983c621c45598a2100d22bec19e8aa480d309a401683f5013e12cc27884e5027a12f40cd8afb06520a2c48f88ad03be2a0c5798b0300d204c47ee90f68b9310942e44a2195f6445c1458b0090e3168c438495b8c622882346c68d0d3121c625b84b50b123dfa039c04b020a01ca433cbc904d233ea388c71104da09a465e4711975e099c5dc45d384da2b5a2cfce050b3213321c2c5d30b3e1c4412a4383870a0e0a432cb9518912186318926290bb13dc7f148578cd6416a203c0791e5500c6018840689831404260484f8a1238aa422c26d229520fe1ef9298862f0c5c88e4821850e17c2013c067004d204608d8ab08b07160c70d45e9a26607322afc03718250a3614690b4816702cc2f444e189c2157a404c1672369200e29f8ecc830314140c047f389fe492a3f8c53d243d1fb6247917c8fcf13fc76547cd8a76491223bc67f12b611da3a6ceed1fdd147e3a685210a3e454476b474d817211ac937874d0a461ecc33b47c983464a4a3acc16d21aa03923a0c033201d1a4e11d92a88d0f1a4c3438cbe8d27338c65a4687842a0864684464383ce3dec3219121002a03d422c464383ce001c00c80ad08b118ae6538c5b0c1632822c3c2e3255d076630281d887db0f2c30280f90d2607643439028865f057c00f816f0ef907363158643065e07341fc87410fe20fb48949135027a18a48df43ed8fe2339c43041cd839a18ac321832f038215e400c8567002a07b431e80e101f6390443087d90c6203545fa4373877242ca197c37307f215e42b38587065e0ee4176877e865f15e42b385870c7e0fe431e9129065e04f419d837307260fb46fd848b0c8618ac0d181cd036e14f40f887e28b0f073431586430b0e1d6431885750ace1f223acc3f9226a44c47a4862e8b0f0fe489a862b0c86068c1b9800d0af200743ac87cd1d5e21c43358697077a467c2c391a10a5644e4422815f0616400c60a8ef118ce0e441af92a7187d1f361fc9135001a15e400e86310f9a057c185921714651f361b98393190d1d661fc9135001a00740ad87590fe63584432814518291d662ba85670bd6485c774464387f2190c3148631226a207a321c7590fda20541b983f9001a15e400e80190ace005432183b905da1dfc89a8c97080245c23bfc63d0c7e44a41c9833b07d5190e0e687ed102a123420c862b0c861f9c0b28507038214f40068019002a03ec3e6809301aa01b43bf8a7f09c51fb631581c1039a15d400c8567002a17ac89880fb0f9a03545f846438aea15e42b381ed0c8618f43e4c5eb1951190e1fc86290c6618c44018643103d1d664088741a44a18aa1b9c3730e8218ac0e688570cb617f466488088e83341434b83730c56213c72088088c570dcc3158e5910121fb41fc8ed110aa1424894913510ba134a315c1cd10ce396472e84eb035a3a6c3a083c30776425c31588210ff61d643e448218a0e003400e8019002a20fc41091710bfa22a631889ee907f3b44438862f0eb317f424887588c570fe489a862b09a51d0645488671cb239740b183f90fe220447688f0910c220fc89491350a762afc1a087410d313a6e6eb88669b2b0e4c82c48a99152396472e81631b293716894833b226922a61e788671cba13dc0d685750ace0f24335900d03aa17ac45482bb1b8a0e441d08e8d864231ca6cacd951d521fea6cac3f91d52365489491272269397675388669cb3219c752837303da4a2c42a47578eae1efc3ef49ed82ce27b2267c4cd0686133a71dd0231159387e31891708c570e4c1fc801d1c3e133c197833b0c560e1a70fd0af1de20a8470f83ea89a70fe4006801d02b2486c2694de59cca1d243d74d9590e2208476887fa9ac318c44324d3b9d3213dc7624d058aea159c2f58caa99d70d7c7fb486787f2003400e8ceb225244d40f6886699d74a2c41343ed877a1a5c675838705460fb2675c697235133261db90fd1e952f6e05d8bda998703649424c8d8b7a3cea454c259078e19ac1fe8579096a007429c926b11512d960d6909691530c2c1c848378cca3eea1b9c373039a003400e8019002a2d9441b9171040e165c4104837839a2d941fc8c8d115220dc656ced30db920de1b983c3106d32360d283f9115214f40f8887096cb12ec2bc856706e618f40e6863116ca421431881cd0aea15bc30388210bfa32b25b2c4ad034a1dba309c53d0cca184a519cc67182a328c519865318ed28ce0068567040a30fc5b043d58476482a1b9c37322620f523fbc16d0fed0f5682383d48feb37941ec43d587aa207c1fc9135225215d42bc85670bd618fc19d83411a950f563fa81a5146618bc16f80b9074a0f52519c3f9115344a489a813d0c52))) (q (q (ReplayFast.packedGroup 6 0x377c48388a080070e8c7ba83a3079e0d8c1018f7b02b2000c002803504220a9c12640039a72078409e84cb00060fd46a442039a720d4467641fb879e0e6c39b41f5875619ac0fa894f139e196427f89b283eb19ac333830907460f3c1cd853703a605b40ae83630c8222cc69c41ef874614dc27581d30cd60eac28484fb0cb2253c4d989ce80a318cc6a6404b8cb214a43688e6503723d3c33a40218a121bec8fe836300a1000e6028d39183a0bf40ac8021007600d45e38b71013a03fc025800283bf1a246444131844a32da06ec08905d6093204fc47f1d91014617d8d38809328dc2fe8a3a80532b1c09881df00520124559852f09de07bc34a805107261a62028c02900922acc04f80dd00a2077c09881ef050222b42ef81e705a212dc25a84b904c6083c2be830f0b220d2c1f2839c83df0a041bc84e48263027c0248ab3162204c40fa84b7096646dc1a6413180922acc028809f01ba00a4277852f0d2a07ec0988561096e12e40f7834d061e083c12c88ac83f7080c01484ed09de16c4098cb1100922acc2ef81e7096a12dc2be859103be04c40fd86988263012455980b500a2027c06e82d1026222b2101c0491566080c58841f5896e12e40fa42038bbe1cb20fac381061d07be25b84b30c79077e58c804915662cac14085f08323111c7b640dd813e012455982650ba607bc136809f00522b643058ad4813f077c0c881df162101460248ab30426014410d81f501ba09f404f40dd83ea014410a804915660374568828103dd07d6028821515ae014410e821b00922acc1c28b1104f20cc488b8afe83df1624701409fa16e0e12028c05115d6027c0efc0490bde2aca04fc051042612cc565822304422ba454090dd15ca11949018ae680a30124559809f03be16a402881ef044208cc54341ef8b522b5c028c1e7096e12d402841df813e2abc1118ac4826312dc25c8259026243420cdc975076e252a098c1e7096e12d412e8c470535027e0248ab3013e04c4588819186622c02098c1e7096e12d42ef85950af9027e2d4809f044e2bfc1988b0c813f0e142b0821300922acc0f384b5097200dc02b9115040501462ef8f34805301245598191013e2a7c0148215033500a60248ab3032200a404f8a9f04da04c454685f7062207bc37386ed0dd2383435c86b70e1201440cdc2b5154104c602482bb1565027e0248ab30576027a06ec2150515036e10e90ee813f064401480491566027c098819b155e09942fb8311042a07bc37386ed0dd2383435c86b70e12014454a832115220d4412b4051813a040402890f31c2e0b8406d80dd0b4236cc22d848f1f7a11c20cdcafb05022c02098c09f00922acc1158281056a2baa04fc19100520124559809f04560c440cd8321066a0ad45768add159609b4577858507ca07d432286e70d9a0c5c1d2813083370ad456f409f832200a40248ab305a208240ef8acf15f609b404f806903360d2a0efc1e703be085410e82c283bf079c18884b303be094456882b91529094618884b304a20ae4161cad510e22b5a15cc0510202027413681ef115a1b9c37686530d721adc32280db1c82385a128c33506420c442598a8f15222a6c13681ef115a1b9c54e86530d9a1a343228317074a2a5a0efc311096616741288321066a077c5478a91153609b40f7911b0dce194c3668645062e0e9412bc2b9152d077e0ef859d21e61bcc3748845159a0d4415c8ad284a32b4454a826d03de3874879419180922acc15c819106620c8c0248ab3056a094212ac21d0d3e43ba128caf5160e0d44570419180922acc25b825115fa2bec0c882b515e60d4456f425180920ae4559422b856a2b82098c2b915c5027e1bd916480d3091c34388ac80930124034809f06520c84567409f809201a457d832315a101a60248069045607a457d809f10e22c4204fc32704d200ac04f8311096e12e40988ca503ea1614594422b80920c8455d4029805600a454f41df8b0215fc56d404980922ae2098c6e70df24904128406983be0124134809f062200a4115806906460c9c1908b1315a22c5487b85851c4101a60248029045601a457d832d160901a602480290456093c259825502620ca458680691fea2c22098c02904d2027c1888b0321ee1bf43758131159d0956014822b04d2027c1888afb06522c0c2bf90f70dfa1bac0fa8ace845709a404f8af715ea43dc37e86eb15e60c441988335159a04c457c41df809209a404f831115462aac55290f706460c9c37e8a9f155a1bac87f41318b0a07d2024c269013e0c44115836d04ae00ac0248aa7155204c419a8aad0b0a07d437386f921ee2aac15f8aa1042a15441618a8c82632a94024c257005609a404f81df062204c412a90f70dfa1c0437581ef03ea084c11182150aae1614351804906de0c0456f910b15fd0c0619a830086df2b848858b0c86032ca44418aec84ab095c115830115920db412a836f15fa0b0c549436f957a2b041ed82c30d1a2a7212ac2550426088c10a8ae921d22baa12ac36f06e209a404f8311095643ac2a886e70dd229e437c87090a4a0952180c257005608ac1b6836f06e209a404f8311095607942ae8afd164229ec5838335164616140fa86e70dd21be4384830104aa2c7c43885531635157612b822b057e04c4015836f06e209a404f81df062212ac53e8b031626) (ReplayFast.packedGroup 6 0xd9437486a30eb71d645098a17135a140c2dc84190a7a05a459247598b7634bc5c0822119bd1c4631991c114251c26941853b06221be436a82071bf6129417a87090e211cde2dc8d548e2318cc387c3110e17356c8ec90150c0e3562384c35f0c664a0c103870123822512380c6330dff422c6da46f98a76142480b8257081114667ea85191fb1102e2fe865b08b63e1c3a387ab08151bce282807119191bb605985388d3744d42b986210ab9167e520859f23723ac2197cceb06be1a6c0b58153065d1bae2b4857b08111ba63ac83df16f11b5628490bf080a1022366c51102da065a0f4c1e703d23842313c30b060e46ac3138faa8d7f0c2c60c46b997520a4445646b78c66256a190c77711b222b20a3c321028e23ba352c12d006604aa351c50d031a156a350c4b3214a3c1234fc61f0c951a6e1af8ff886db10b41b64267986a31341338c528d1b0fec1fe848103991976053865c84d3345c67e8269179d174e00b85d280370884698400b8016006c0af418f831e482465c4689802200140af40ab815614e2343c2d924b119a67ff84588ccf1264200846e8cbb00cc067426d98b630ec1368ba28c9300cc3a08cc68c7f03e40e6463587660edc4de4603944e0ed44dc45d790ce342a2e9c009019d16c60038fe6840300dc10045a1810209322c5c2d1022204145c6458587662e4a14ac25b0529157613c86852105155e30186492461154e0cc816b068915460aa819488ff11fc3df454d802e433a297c3871cd20e32292cf750a561d4a290c29b052216448f144fb9a12088466644ef8d321532276c63316c2369a125c08905ea1c2c122858f0495139676480f10f6102ae29892bd015202ac09344cb893a0c0225bcfa31e4a184225ac66b072109ae3888cc519f209ac5e144ab8cb63d7223fc6c70d7e2022238c49d01720c0476b443b8c1a316a1c4c3891bf902161ae8084881344d43d4925287eb0fd4084811116750fd65a3810717d10f6e23e84a886db087c026c023009908de2c782370b8d0c5e0e6865d0c0d0c0629085230daa11aa177c1a5250d0b8631d8e96804312947c6400380060f0c170836d00420bbc0d2831706010dbe89a840909510c06333852903ea0dba170c30106da0b84495863105de190400183c10d2e0f0c6c783b111f50b8601082ef00060db4180815d07b60f040d2866b0a52051434b83f514a216e4793808105c10fd62878ead0a8e18bc245830887df199c3348e891db50f6e1ed88d112550f6e1e08697078643ec61383b113890c0601082ef0cce14a476487b50dae0c047484385834a49cc74243818a1242c21bdcfc918c50de60f281e7058d0dc67488ec10da50dbe735864120b218cc1b7871512050dbe0a18c1e86db000c2948262826304c45b143218292050c49e42fd880a17aa13cc0071f29012e8cb91f8800719ac1cd802105de0694001853704f21a2417e83210662143402586dd1eea3fbc4df4331a2f6393a190c6890cce19ac29b85291eea18cc77b8e730f6a1b5c748813d03de19044eb8ee51ac50bf617e802105de000c33385291dee39cc3da86d71e023a4449e8301827a07d217ec02105de069400186670a520c0213cc27905f90c5e09e81b90db21edc77b43099dae02e48a142fd80420bbc0d280030cce14a417e8301924a3bac525850903ea012c09e86c51d250bf601082ef034a000c29482fd1d5a3d443da86d71e0206ec05c887c85fb19ac001802105de06941cd82fd1d7a1b4c3b686ee85fb24e431985b92032360a177c0210006199c33586590a520bbc51e86330cea1ed43d886d70eca1db47908a5f05fa2724284866b0a6e14a42a586891eea36d449742fd947a3c340d182fd125d0bbe177866b004214a434b8263157e248c0ae8641148618c40a28c2a85df0084294826305dd0bf677381ee85df19ac32c86330cea1ed43d886d70eca1db479082ef1b6a0f0c47e42ef8cce19ac2948f0d034624d477381f480430bbc010866b0a521a5c1e1875311ca23ac73588ec85df0084001866b0a6e260c4bc88ef05de1a247358f7512a10bbe00189790c6619ac01088ef0736199c29482ef23fa07bc51642ef800625e4335898307363512170c3ef07e60bbc1cf40218cd600844bb800312f20f0c4a681a70d2e141c0bb847507620b844bf86311ab90b8633385290f2207d2161c507176d082e352820a83bf363c6a883e51ac500860ef8641004218cc84242b98bee455a0efc207004305dc00186670cd614a41cd8983004205dc0ae81df028f051c4c8428b827a3bfa140c1470c6a307a131c6970ea5095e2c6858b0999077e320839b22f6308a001c5370006098c14086891ee9000e335800304ae077a140c26304f314a43a942638cd607ea12bc3a5075626f2128c63112fd04c60988cf084573b7c0cb40038006077e33583cf0736077c63d42038c663ebc77a41f58a121bea0f7c50d0df5074e0d2901b1d09000e1d1866b079e0e6c33383091d0607d40f783ab0cd6199c18483cf073614bc29486fb000613341fc81d3147e0d8c85882030ece04cc2cd85ad1d3d074e1d180510a52133433585370a6619642978abf03121d6c2a481d30876272c0f0c0f10f623bd2001c5290cce07d40f786fb075619ac18483cf073614dc32c8629202a18fc8cb858b00063bd43d887b70eda1cbc32885031396)) (q (ReplayFast.packedGroup 6 0x7a43358697234246a42ab847f09be1f6c7b2847509d213cc2ff8323062e0a4414985931cce1624019845489bf18148d4447f8d2e468427491a90cd63d94302852b0952151a0e7c06909be11fc0e789dd0a42278c6ef8527094e0ee4794926b0c06184a0e7c06909be11fc1dc8e6114ea073c2538ddf0d7229dc9358603891e17c464d447f8d2e11fa26fc4df0d2e01a430189fb0c26129424c8c9b191631fa309ce6113c1180e1dc89e302ca1ae41c989711ed1137e03483b905da42a41f8447f85da11ce1de83f11b2a0fca0d5c45b0c2501a623f83c300d224d428e894680d311fc034865b035618bc05c81b5093a05cc7cf8f9914ca298c50184a10ca631ba0dac0b90d9d06ae32d853f01da14745328fbb03e205cc3df81b51d8101a61e18a670356069432f80690c0219dc53b8a750f56123c3b781850a3e137c3178473077e129c069914e88ff11fc49a84231205180634d8ec888ff1ea442286010efe219c301847e8c033abc4e7447f8cfa0ecc300847e908b211434b886791763dac1cc8c888f53068c0d289ce8c071dfc1cc85f10c060f74655477f8cfa148421a877e8c0717c432d8677191e1ed430186d7255a1ea40d189ce908b299c21189e2906718bc410c49d0a3d20260fb807725551ea60d292a08a6714cc29a8f648ce719cc47a45198a0a10642fe85188d731ae44a3477f9e1a290a3adc39306b631aa3accdd70c5d1c3e3048d148d9f1b3c81c470991ea16b62d6899e8dd318cc7b045218a42271235ccf0d14b11a7e1d98c548d37398c92a44778bfa11da2cfc59f133d19ce7cf89968ce33224635860187be31ea2f3c6771df64a4a2d6c247132d11fe5159087076611fa2d0c8f512ae15c40b281a71b7d167e21a89568ae33e4c4cf452192063ea44f144fb9d5e267a244cf7b1ffe075a211ccad1fdd0e0e75489e286ff12240e6432f85be20cc1ec4321920e0bd67698728859b3b1427b8fc2848f16e482641cf894a073c8a98a75093216e491b41cf894a149c7948a75093231fc64d85f5104246f20d5c45b14ee01a676482ef1cf201a20bac1a50cbe4ab2034c62f01da278a030cd9923be367a02cc4930c021bca025d2830a1214ec02580590e22167a02cc2ed250614ec02585cd065e37ec2528abf040e142425981ab00b200140048797214a049c03481cf00c21c242d680eb02e902ae14d80ab0521073e29d83e5039e0e6436a9268839f17342f882b304d622b486684fb16e501a629d850900b21e5c852812703564a0c02585cd065e19cc6fd84a5040e2afc259877700c20f940e785f100d209ac05982cd0726091a166c009000e179c07590b8839f081c1cc824680c31ae4030829b015710148f140618be238ea02cd28323ea06ac02585cd065e081c6fd80610242432c04b805700b2377434f91f723ba0cec1a0829b204601a2030d28323ea06ac29d804b065e19cc6fd84a5040e14242598247067618e431d8341059a0fac03080ab0be2437c2f58e0b0bbe148405292bd039e0b22055c4b3250614241038dfb094a0cbc02591f5035619cc123863906820cec1f580610b9a02ac17a40618dd20efc030907685eb01a41908e25204502ae94191f50356081c6fd84a50ce60cbc025824706820cec1f582cd0c720a4c6fd84a50166081c29d84b304ba0efc33880aa848f14ec36a8246859b4a0c6fd84a50ce60cbc02581ab059a47d435a8cd4859b304410385f1048e18e431d83b90efd091e2e685090966405423a91f70e1e018c3bb859713ed06ae9298247029e14240d58dfb094a081c29d9283081215842b186070ad215942668043009617a455f84b30c96018c3ba82c9024e0b3405983831c4e0f7c86442478a1214ec9418409080a15942b184cd24a6010c19786731bf6129424582070966157433885710d363a74811837f04d506ae6fd84a5040e14ec94184090ac214242b284cd24a6012c86584230c963772025c6730a76081c2f48dfb094a142494184b305ea0204907804b0e221d643ad92530812053c2b282570b421dcc17a82470dd23f340d58ec68eb71c4431d91f323d91d6694185090a76012c38882f50ce602041038dfb094a12cc89491350c720d048f683eb0eb20efc7e647598dd236f412347119c0a133a34dca230816287a025d2830a1214ec339808105ea1be438591f5065e081c6fd84a50966012c123869b0dd204cc0ac46e9973a16b4325469b8a1214ec38591f5096615942b9840920221572025cdfb2506142429d867301020bd437c870b23ea0cbc25284b31c0a1a6c025432fa50641e41978509157e37ec29d82070bd24a0c83c86eb0dd21be436a8673094a167c38883e90d461d6c37c853b0daa142429d859f0b2e1d644fb4791876e3a02388d2830a7619cc83c86d50df22d846aa470f9e86355234ec69d0f410cbe17692830a761be437585e90a1233ac1af808902d603743859007065e381406188168e1729047e947098eee217434f8b9c8ce74a0c38587091bf6129424586330cb6102c33987b10eda03c492d8a0e8e171c24319865b250614ec18886f90daa37ec252848b040e0bd4385835f081619cc3d8876d01e21bbc4a047098c664a0c29d83110df21b546fd84a5040e1424384859f0f221c3c09291cd0e211e4610387092506142429d83110b3e1be437586d50bd237ec2528abf07d2) (ReplayFast.packedGroup 6 0x1b443b686c706ae40e47618f151ea60134378402f804224f40178a710d32008473089d71f52292c024862f1f3e29ac0da80b903f2297c55b8a6f078a49ac92e40499cc2275c0248dd714bd012682685b9211a29aa017c021009200bc0d683ed14de375c31784970a3d00be010893d13ae00bc024816701c218bc7cf8a6b0c2641b494f915314dd092e2aa830305ce09641e3808d0b0e20240e5872d046217fc8d841cb88ae114c279841707fe48c42fb878080930084024893c80c314f42dc84931d8610643cc8843030a28ba024ca5f00920f2c06b80eb229e18042538a6a8093297c4eb8ee5195a4462017c93d1e1a292a010c02f004201244ab91451036207c1e1899f2226392431983bb12fd012601780210092194c1ad89650f1625fa024c1cb005e0124030899f076e0ee47d8862f005e25cc2f880cd01762f5a030c1cb0092468c317802f072a322c4b98061019a02ec16c81f187ce2f0a024c1cb009200bc1c98c8b12fe19043198d5a839700bc010898903960d6c735897e839700bc4c481a703960ec4735897f03e2468c27d41f18c5e00bc1cc89730be2018406680bb07ba2f5a0e5c02f1312072c20d85708397468c0178e6b12fe0ec432f81a7073219dc2f887ab1bee1c7c73e81cb06ea15c417680d3049e0f041658b1d0c0a1dbc4cd40dd8da211c2024c3b921c500be0f880490ca600841ad824b0c5e02e401783e905ca2ada017c02f077200848a2824b0c5e0f6c2888613072a09641c390af235615248a980dc87b712741ed89e303f227821edc4df1cc229da06ec2590c82173450880dd23ba42ac325806323620f6c162424b804200bc034824a862f140c7af424b8b9a19045088511228a0ee417680dd191642ac2f88259070e42bc1858daf0a9200240b58197024247ea06ecda51b16484c1db85e0809307c418b840305da00bc1dc8fb10be20fac0108069009228442e68d548093008403485e90a2202247fc8ceb0496483c2d88e3302d605bc00f8495227a010407782b30916037413585b31476012425b4317862e100e317802f1f62246a1b9ca4f05250c5e01782ed072644ea186c16f033907c601780210eb607c434b802f233e0ef48d4830d062e0fc415190ae862f18bc01783951916458a186c021005e01a41b9802f1916194c2e6864109da36aa0f8c021005e1d6c33583bd233e1a5c295868f07e646a432390031b5e0a8c25a402f861a00bc01083c314ce196c0f8862f017205cc53280f9211d0c36186862f004200bc28e831687770d6c87841bda28606f218bc49d017206940b683c3228606f409e90e50ca60d6c50c878b14b10c3601781f19d460082017c1f1005e273c3d48eae83e31474017c0210f5200bc4e78a6704c61a5c1e085291fe21a4405e848b0bee299426f91570c5e01a453140d98a5202f2017c02f01af0bbc31740bd87823c3a017c02100d20bb401784a501de3e247f8812b01121a5c50c85cd14ea16ec6f884990bea35aa034c41512d900be76487b30f1a1ed43a787ab030a197c01789e310da21bc53b8a7508b61dbc24790011f1e11ac8b684af096217e42fd80d701b202f47bc402f85da098c34b83c10a523fc41f986910916194c2fb87f10c2229cc2de8a14804301a401083c3133e00bc0d6865b1bae386431783bb133625cc05d8172805f01a44c480210786267c017862f03e207e44cd8e190a56454a0fcc49d0cb639ea0f8c06900420f0c384402f80d200841e1899f01da3b1c4cd852b2226377c86b89968043008401780690c5e0b944b981818176073a017c06912ae0084317802f131223d40c0850f03e21a5c4cf865b11ba2594329830d133610742508317072a09642998dc920163adc160829703f2437a18bc49d12e617c416c8d28861b127422d80d51fae3eea0f8c3b90c5e01a40f8899f00c20e5412c8c95215e259492e82dd0c2a266a0f8c069062e01820c0c069004219cc31740618c5e25cc05d8ab6804301a4017898912ae0bb40348021132e377c29585290a4e129c7948f650c06266a010c06911ea0594034849911ea1414239899f077216e440184b7133617dc25280ef00420b2c09586a508be0964067402f805e0bb4030402f805e018603489570c5e06040d3865f11ea0c344cd816500c2265c92e84a1083a1aec29384830bee034c0e186e50f8a07c4302899e83e3197c50e418180d223d434b859e80c301a47cf88f4805f01a44ab81a70a8200bc8468ddf0d2e149c4cf83b503e21684916899a805f01a44cb849911ea00bc4cd84a50b72018434b85ac805f01a4017818107e61a5c3f6899e83030e8c1e090d7133d00be20c845b093201a447a8505034e197c0b2881d1032194c4b280710de616f439d81811b26061481087f1005e100c7c784af096217e42fd8cc28a43001489641cf8be203345d140698a42073c034861307770e541dd8dbb09ea13ac7bd8b65035a38647b282591f620b9429483870a5e194c2a4832309520a44149881114ae4ae2309ce5b0c5d14860348dd7039d137e05c845b13f225ba0e7c069039e240c26f83098c5e12740d1830889bf0bb423989470cb60ee448184df072a09647d890af0ca6377c48885bb12861e4226fc65b1206068c956891e88e71a5c239447f8942153a18bc3950d2e1f6c18b831120b1073e0e78832862f0ee412c838705ca))))) (q (q (q (ReplayFast.packedGroup 6 0x160e278885c8a0b12444fc42b98cd60ae2239c1190e8111860108990871700fc7b7426188e6170a101c6c904c107ee2938460836b141c4f640478b2246b2009c1fb002606d41e7804701c237ec2529283091614ec10183a50ebe0e2c8b784d1135218a4428438b8a760e6c36a86f90b9e35ca101c601071627320fdc013036a17fc10185fa808f004c0da88211c8245cc4504013957e0f3c02385ad008e07b41e78abf0d32004c0da88210a7605b48c881fb074a1d7c3e9840283f71f542014047808e06d494181fb1bf612940e6853b0a121b8439583d907a60b441d185a283f717fc3658930808f07ec0da8821157e0f3c34c8dfb0a76180c0ec8403008e12a20fdc1fb036b06d4282922925061b1c912853b0b0645bc26881550b9a26a442792950329160e9128dfb091614ec36a86f91dd2276c4e085af08b618cc3948755194242441ec84db2469141641086c7036a0f3c55f8699244a37ec245853b0a0a19ec84887ab0f6a1ec426d8503030a1d3c3b688a524b6193c8a9889b0b66229c22d8dc308ce17dc1ff8db724611416314863309a2227a1c5cec308b6160c3cd41b5879e2afc91286c70d321414941838b036a2404365c5af24910e2e1e78abf07161a62282cdfb10424894284848b0a7621d437085048d8f0f3c55f869b0d311af602384028d7740fc67b810516611ae6268833516a1025629d850905360a4c053922a802705548948abf1bf614ec28484b302da1b348c88b51088e0d7404a801319a6014c34584588d4b03345cc469b8a7619ce259843c8c97188c0f74615815248aa25ed28d072e096418184bd0595184e0808b408c071f542d887c68c0339044e5425784ae48522d8c53b0a1216c2101c5070a76142437090910da61ec410145b18b62388a2ffd2b110d517ee72088fc8bf3142429d83d90b631b84395440b9102102c442432d9bde205a0dac53b0a12141c370872b0da60f4c1d1866b0a1206d4196873903410e2e1e783630a760e2c0d78381217e31ca282c6d30e961ec428245af8da2399433d82038cee18a44db8f22828718cc10181430a463e0c463879b24fd0fbe8f9912887230f2c1f7432d8a7612cc29c80b307220e34195c32b065a494a2d6c7f70d3110f60d6843c87171c141c545a381d613f472844b58666168a1c5c66b078e12d4716838a8b470cd492945a18c46380437d459fa322122222ec6d11cca06e43d1867a87f737dc959422b82da39fc3be850d02aa134411583270e3508ae0b68e7f04550dfe1fd83fd06fd0fbe1f7845c8b071d24732927508cd15c607583cb05d607542958e5080bb096402e45419c26007c12f84b48a7b136c5ae414f82ae053c33441a18a560684407451f8966101470545058cf618a433b87af1e460ffc3c744fd83ca079c16244fb9c1217b2219c4fd091a10ca276c0d3090d137e1cb84bc898307343ba44bd81ce1dd48bb81fd10bd12de1c58e2d072110e62d182c8822f127427e806f0b7a100408b86bd087112c6951925c895f0e5c0fb82590d9512560d683c520b911ce0f281e304890ca6722906684d70ca4135405d80ba46c2042c151010911c64f38e4b0981100e1e581d91ef6073433441d98796076407c84f703ad0f6e27484eb1d410eee6078c7d097a321a1c1cc7d181e160c64342ed85da3a621bac3c91b8d0d5e1e582ca86133f0c176c3c909ee3e5a15cc3c9035a0e42125c293243a0a5a0fcc605039a3a220eec24f058d072e69c8ced06a2351a06ec52b03a1035e77d867a80ef16bc1e9404d8b76027a017c02f009a008403b81cb1d4a035c4d585bb05b6037475281dd13c60eb46f484db0a0629544ee89e12536377a0eecea5036a2784247918a839700bc03b804d03ba037475283831d4a209441381b513c2123c0fc835d03963dc20fcc5e10c82327c84884a70a0627720eec02101ad01de026802f0042035c03b862f05be077419089cf140605b42dd81f914ce0eb40898de914ca140c07c8a6303a214d46e441f981ae0c844e783cb1eea068448392c10e51077616f802101ae0c844e7816d03ba299c1d6811307ae299439580f90eda0744761852b22a6298a0eec85510a600841e58b3706ba472452140778042035c03b9173139e280c3fb80ed05b616ec5338a6508b6123c72940778042035c0fc89cf0042035c0fc82eb074a077403b826505ae237a0fcc08905d614440b680eb0d9a3fcc0e8812706ba06a470341dd8a3a278a03bc0890a221fdc413882513721d7c4e281f71fbe0d7479f807722ee401a06bc0e101ad072e12c82eb1bc60d741cb880881af0774317404d805e008402689d702da035c53886990ea614ac7ba81d10746034c4d180f914dd035e010802f009a275c78d8a5f0fee035a026c02101c20c22024c7791a760aec8ae402f805e01248b989351c82240c0268758809300bc010804901bb18bc026c90701ba1ca2024c0fd009a1a6464488bb1ed60e5c754804914cd0136283804d1bae06d40e681671c823c244f089c503f2277428784a704960f6478e872b0b661b1c0e580670de1092e41282d705b626e44d58397049507e629e85b924aa10643cd88431cca146c33b41b5878e1294302914d09e64032026c0fd1c8201244e780ed079603ac53281d7229e075427b84a70a6e1a5415c8a628093059c2838e23074a1c9c394872b0e2e) (q (ReplayFast.packedGroup 6 0x99432085f103de1fa43f588fb0cb618c427f8e49017e46247b0817307462f8449385b30b7624a47bd80cd01c601f448441ef84ca17c40a48633185107ae6f9886083bf05243198c2a83bb012c13280cd240a2afc2f881f11bf6122c13280cd065a0b4416c902310ea102c116839e83a703d4913826500260e8419841cfa0462ea40dec4051c05035e07a81bd03a607740e781df09ae484c06b88ca83bf1c9c0e7c0bf009609940e741dd925a074c31987270096035c44241d38026293407088db0c66035a0dec0f503a624b44e38013149a45145228265073e05b426b88cb016e06f40108641242623445e9813d0c921b320dec013149a21240b688470a7606f20e9c0f503ba1c9c0f581dd03a609c20ded1910379074e132839f0a76012c28481df13a222ac3198ef7016e0b640e987b3027a1c1c0f7925304de15942b99073049e17b406690c683bf09941cf853b03da2afc0b69191077e077c7bd848907d20c1c0f1857b0ecd09c60ee804b0a1214ec0f58265126e221405b839f0c663bdc0e987b3027a1c1c16c92530df609c48ec8623062603446a041f586022b0a0f5c1dd0e4e077402581f5228a37ec455848b0c6602dc16c867b0f621ecc3b687070f1a496c1389071135a07ac2d985b906be0ba4126808f13bd07d602585090a76099448287fb0ff222145b29095016e3ffc1c090a523b203445e49057179d07c60f88bce83bb004c49f801313b23a942cf40f581ea07d40ee8e611e1a288a0eec0f51cc2077407a81f50ada068c77580210a1214ec0bb847513423ec4522456d828607d20eec0f51cc207740fa45318a1a192c74b4477876e37021f5c4b30c2907d607a8e6101ea11dc0fa892d07d6135e02580690042462452941f581ea11dc26b88210e4e012c4608e6b03ea234a26cce47004107d61ca853b1bf612cc28883b905ca3ec412c835f070e15b40fa44d788ee39cc010804b0dc9132e91e92b288ef398400980e11042236a17fc17708ed082e10588b100e22352105c06d00d6281a0d5c48f035503d607a82ff041512c61f48c8888ef00840ae8145184910de250841d09623adc5ee42ff85fe050c4e384770096208444f42ff82860bfc21b84b79da2008221bc50f00960fac0bb84b70a7610da25bc53b07020efc7bd44378c5238e437087b087d7208446542ff82860fac21b80251da200847cf865b0096231407882fe886f10dc23bcfa7004110de0bb8507077e14ec2848a3f09a6196c23a8f7b070218a480b8f6116c20b94385866887d7294c768802100963e7c46543779bae0e6a105c0f50416004c4df8fa913b1082e0bb801306c6082c017815d22f6190418dc145183d082e009853b0a12077418d8fa9147a082c4f5431b82ee1c14284853b035a0f1425b86590dc20bfe3d8867684171b843df41dd8026050c52641bd877e12220d4c5b90a06127c23b8757083216bc39f8105086d04561df83f081eb04540d48025084a03d44d789bb0a06196c96186e881eb004c3228025084a3a941df839f01ea14947bd82e907d20c1c86685cd0c2e20d469f41a99242245418b8024833f127426581bc822b0fac2ff82e5022a03d610580f5033e26f431a89eb172639f49598020833f067c32d86331ce63d7c33a80210a061eac29d89cb1cfa454c8b0867e81eb14440b6862d211e0efc2958531035203e407a83072146185c95d835f20ae008432092190c620772105c1df13a220a441589c7034a197c17d8ef70c661eac3d88bb710a21c5c38f82ff0e26136426e84d706ee0c6c1aa85d50b0208642ce820a83bf14440b6862d211e0efc2958531035203e407a83072146185c95d835f20ae190490c921303bb077c6a1835119e5045637981dd0cb6045401084ff206e40cc3d587b9124504566fd848b077e3dec29d83810c52012c32d8e390f561ed43d88e7d0d821db433f89eb022a248a312c3bf1c3203e442041158bee067c7af864f10f6140c2d9860b1f8e24c408a893283bb0efc7bd8937125a069432f82fb1ce63bdc5db80210f561374281853b07021c5c38f8355128a40548ec83770412454c30381dc8bff0fac009922722f61a642ff459f8a2205b48bc8013149a218c5308e3f034a0bec37886330e4614ec1d1859e87d7096431385110cda0b941dc8395215e0e1c1f5854923560d7c2b68daf0616005c004816b23f6065c09080c88adb09642b685730c4a0174031860708fa0b120facdaf03e919b675280130cda26fa39dc7b5027a1d3c77091288cdb004c75289d91ebe39cc28189d713a614ec6ef88211145189e12c866d0a660ee41ca90af070e189c47d87050e4f39cc0104627a12a189a336c01311fe375c1e281ad10fa004c49f89251ce618cc49e8e390a761c143da84b70dae19b40fa813d017206fa384c50d225e436a379c90511f6067c47e46f1802629347398a708dcb2084442407782ce01da369c6290c62134401746d1a08a18ba367c0cd17a91b2e86a87708d8f04f436645af8b7216ba31fc41910850ca60a283288c2f4a9431f8b368c07465478a44bd85ce12f2300c4932471004e945801281af035c3e445ff8c820e6c6c145fb8c62173e27f87f48b8713fc31882df0fe9037606e87528027004c01745af8bfa185c3c381851cfa1f7a234c469225114b67e2884e836f12440db41fb8a5a07ea2d6c3e318bd) (ReplayFast.packedGroup 6 0x305c6864287832a154409e8f8108c1053e0a7824d9ee2091e1438c72829f0bd405b8699048e3b440178f71072e192c265814f07460f2c1fd4245849a091422285a91be90fee45183fb2231192e41088cc829f0bd405b82471da200bc265864b029e494c314833f10a216cc2dd824d1161053e3eb87d9029d192e29d85091342228a265cdfb18a22d240858105070a2e645f58629102244d2123c2f5048e0e5c265802f1bf61544245887d125e3b240cf80b90e75132e1cb8631099624bc42885b30b76498448644cb8c6206541a08c76848f1914265802f0aa2091a265c6450c6219ec3da87651dde04f40ca82478cae21f205bc0b700964a2c01040b78d2e0f941f383dd073202dc26582471132195c4ba424787320e4c2f88247111e0ecc6a74247873217c41c991cb12d6091c01244cb89963b4401085090a76192c46080bf0d4919a67bd86688c9749645a4810b020a2e646578bea8997141c94b87ab0f6239f43b68fa30caa17dc2d985f11ab102de1cc80b7099617d6474865710e502de1cc80b70996248434388848997065409e81551f02008205bc3990726192c26580b70956008429d85f5252e1eac3d88e7d01e23f1c43f9153110117d62fa865785b217c468545f58cb6009407881a90f7e24742f3cfa30bee189205bc87511f20b6405b8d0b0bea2eea265c4ab0042068c32d84cb10f6179c48b464b832a04f40aa8ef9004113f616c868487db398446d437785ee2f0a17ac3cf05ea0ddc1f680e1002625343198f5125161ec44ab876d0a76193c6ef867687db0fb41e780e1072e004c4a5928b05ae255c29d85f90c9623921f6c3d107da4a221e8c013129e45a43674377879e1a6417a83d105ea0f3c1bb43d187a20e5c1e48d3b213e17c415d8e8d05710f4607681cd079e0e741e882d108b30f2c075865709fa031422c43d1879e0e74009928b0dca0f441d288071312195c20185090a764292372c0130e521cac732876d1d923b0c4c49283130919de009925f04dd0bd617a861b802619dc30d888724be2232128c2df04a2495a33bc3cf07361a640098f1b0c3646ec37f88728c370b7c1ec872904a33994009849d1ea219ec93b82508a471c1412c82b885eb0f3c34c82f50de20e5c36092790026399433d86310dca19dc44385230756186a378c01307da388c4a7888f05be45d21f6c0130e52399491286ce85eb0bd41cb81ad07da1b041ec80130e52399433d86310dca2254317848f24ed1b9673287490026127493d927712e50bd600982f51c46241c44742f580261ca4395876d05ea223c24e904524ee2622026c49d00991b3e764894e8d83004c16b82df11151afe00982db05be22220f9c1f311191abe2dc8499013d1a16036802483e707cc317467f8c6638c232bc0eb0cad19e624e8bda8cdb0edc789463580fa25e431a84608cb3196c3188ef9028a3e844a841eb83d638e2325c1551e7a1342324c0130956255a321c1eb1d910ebe0098887111a0ebc8c246358cb61c84731903685ab0b5495b872a80ef004c1ce836b0c6a3aa403b89588c6b004c75488f68c5b04240878b2e821b04345c4462790c22632311c8b110fa05ec46a46218a221b341998ff28c3f45d471e8dcc8c2f004c91288e48c2b00bc23045ff80262264255862e8bab004c912894a860f002401d86be827304e418344d780120c1a014c02915e1087e10f84d719c9015e02b818b252116be30f91968b3f2d2c5cd80ff17d915b602a8794818f0994063421f89ae15b46604147828e249210bc4e91b9504c609882170432087c5ac421799a22ddc10b8cf08adb085c5b345598b1e1bd227dc631004100a60148a8880b7016c07d44d7944a088410a8b62891310942544411884a1042091c1230512033223fc4451c09102e2ac86e703b50fa603986af20c50f8644488e700da258a1c0c20505250df601991d2867b03ac1e58efc865b0cb41d283ad13150cc613282f6865b260c1d98992860314ac29483cb1d9d0bfe287847e81bb05b406e42e982aa213a138c87d127201bc4864077875601da137c5b912a509b644880d5131d093e1728e5e83eb18dc6c141f1834e1dba0f7c63108c1074e19f833d1d61072e32d8f62833f02e40cf40f58a2203d20dec63114bd056689485090a7623ca07ac16d033103460ac868523d101f60e9807d01a2078417f80f50096099405f86ce81a303d403e81e102ee1a64068804b0379034634c817701a206f60ae8eb90041034613281770d32034413c8fb5065a142429d8265173648840de8c8281a3099419685090a76494c37d91d90c42188c0688f9b2046431c1f483e1053a072a0f0c0f503c201f40f78265074200840a281770fb907be03e80f503c209941d083e5004205140bb815d1819078655f80f504ca0e841f3839f0a761424025832d019a12cc132886504da0df40eec40509f5073e05f8bc881c709940e740d7827a07d203ec0d701ea074c33c807d01c6077413285f1004219040f085e1017e46245f089c100d203320f0c2650be245141cf86311af90776071872682e74afc5ec40e384ca14ec0258abf065a03342f880e303ba05cc44f41dd8a762afc132832d009603342f880e31bf6196c33b87ab1cfa05cc0f08fbb114a12844534173816e0b640f840e384ca05b48a29191073e408c86383e10c8501f60ee802102ba))) (q (q (ReplayFast.packedGroup 6 0xe5c78d82d300261b0417080cd0be20ba404782f717860cfc29d84d1066a342a19fd1cf12e50ba61748013052a18bc45e899685c31b042fd42d380161a640268f1b072e144401180cd0be20ddc1698461067e14ec0aa82e107dd0b4e288802f0a761e5c0aa86d323ea19ec21287b50dae0b4a1bbc0cd09fe18c433d87b50f621b5c3b2876d12320b4c22f862685a717c432280bf07ba023c169837688bf023c78a896087cb3c5445843dd91aa1f244e9404d80460f7400983e5094601344c491890c6219ec4c287b1011e1db492d895e809b411c22f808f0099128e0b6853b0d71013635f80130c5e01344b2445f85d2004c317899705be1aba1f3c013132e266c28185b90d3a19521f2c6f107bb002c1f289831d921ec43b683dd03de410c23043e5a51600bc1eec53b09a20cd407a43b584fe02dc12b438981160ba219fc6450cf22242199c0bf17450a564eb801312ad0a06009894e84ff2334009888e84af228c00988868397274c009895282bf2354009889281271e5c259809901263fa402a825680171a5c1f283e70046002c025802102be078432081cb130209fc044878b12cd09fe4c088f702ba0a020e5c64109fe196c31881cb206e16e43d58e7d1f463eec30586091a561294253899483e3140c7814159a3e221ca07ac5110a760554170815880171a5c1f280230016057c0f080f5072a07c4010864104fd07c6259852d0a1214ec6fd879722a6111c89a912923b247542ae415f873203d62f883e518e5002e34b83e507ce0f74011833f03c23dc41ca800b03e23dd407a816d254a3dec295803502be454c375870883e30ccc1a5853b22a61be436a8737130a254c1da8d4e8017073414a81f101ea002c59b41f1804212b41a5899d12b207c44c54295839a144429d8dfb0f2e12a4223808f213a144489a91290af6475485f91b9029a007c1f58294867f0f941f383990be203341c484a320f2008406685f108be0cfc3188d5a894710948a984a1004a149c2eb900b057637221c4c399019a17c41f283e700460e246a98dfb222e008422fcccf07d346240124389873203342f883930d2e0f941f380230a8612a4212808f004a175c66791031602158c8ff8388869712ac010431393a646244eb41a98cb606a217ac02f22f63a1a123c78b134d077607089a68337068c4e440b79fde1d346fb8631256600ba057cb4718b20894618404789660772011c2f5016e011c01180af030b23bc28389790c664242057c04705ea008c05b89790d320e6c78d8951015e14ec07088911bf6122c7a887ab0f6206143b680f1131a454c4c7845b23ae136c76c40af8696008e17a80b7008e078401180af0736066c0b141b9828626fa0cdc53b09660384941843d13a6463c4df40af8736078478d80e1137e18cc7a887b50f621d943b68f210c9e00bc2dc928313a5008e05b8047004602bc1b14163a2f600bc7268e73124902be05b804703c20e6c1d082f510423c6c45181a30fae1f6446185111ce600bc29d8dfb1ee602bc245813d1e5e065c92991290a6240240b183ff217e31946f283130dba30ec45c8a4107461502011c0b7008e0bd4011819a833b45ec320815d183d066e41088c3028621f2011c2f5016e011c0f0839b0742000c01140af83721b643db8f508047091c0ca8511033a04cc0b784f1027a0dac132819b11861f643eb8f81005e14ec6fd815308f6384c00f853904be02bc22f851f09521e2c2128d0b16ea2f2467d8c0700460fa20cdc195027a067a023c0b707ca1a5c03e804700960084320819b04ff0574255921311ee1c9460f419b809600840ca813d1f01011e05b869707ca0f9c1ee807d0336128c4c088990c6609fc1ca804712e909fe03e88f7130218cc1cf898b0cbe130c01085090a7609fc2d08c768947066c03e84a309ca3dec27e83951d6617d427585070956008429d8739216113f603e819b094613946368f7b00fa12ac01085090a7642c431486ff076623b2272c94d11ca139437783950f36399436744a389460e542fa850709fa46ec84844fda4b213f45a444a398da0ed44bb870111d90a1e732867a833701f42888ff3033a058c143839509ca066c4ba898109462262272c94d110e252c251c633008f0b6468680471a15066e03e85111fe606740b18287072a066c8dd8dd2833731b4343819a850f0a1c199c98b130239ac4ac4287850e253c1db8c6c850f0a1c38e894c850f0ed463641cf81c225420a7c50311c102de05b83350666494c143834a816f053c05b869905ea073c1a583fb8a7612cc070928312a2263421e80f11fca260a1a5c2f507f5073e945802f0a76142405b869905ea128c1a5866b072e1a8432285f1039d0d2e0a7853b03a64a0c05b80e10656142434c82f51392296c078834b0f6237e2251c14f251600bc29d81d3250602dc070832b0a121a6417a836b073a139425188510c520d2a251c5b30946499a1a5c34b0f76055c32bc5690805139627289d28c973b4449745518dc23f92176c2b905460a84176414f85ea053c19a833324a60a1c1fdd28b08c10a1e19a833324a60936945802e829f02dc34c82f5029e09341438891101a0fec284853b1ee20e5c4c185511d921ec407886bd131909fe6288b4918c2042c13f8b988aa323bc4d0895087f723bc0f783fb072e260c265cfaf1d090fee32282d91a16) (ReplayFast.packedGroup 6 0x140c2dc864d0c3218a436982d1226a188c04982448047002c55f80230176002c0108173211a020c8c489988047002c05d8023009a01dc0e7816301c225620b1d08d01c2063a03bc899075e2242026c0230176002c026908d157e01dc8468abf1d5207bc13740779302267c7838998809b2264446839b22d63d7c1d185071c6a21ca011c0bb0016008c026839300ee423402583cf08c2020c0dc898a81070f3c255846080ef221c44c8a2b111d01360058abf004602ec005804d00ee3fc407084a705a501de4438899112239c4317404d8046058c0c280770106013447b418591de264c32c846080ef0e5c03b402380162afc01183cf0726118405d800b02e642340768631030a262c4cc8e851be6498a0c2c6311c721eac3da8e7d0eca21844c28837132905ce2558898804702ec00580231fe2149406e8621074604745188898804702ec0058173211a06140118ea91316267c0dcc6431331061605d8dd702e717fc44840bb80162afc0f581e101fa002c0dc8185073203341ad81eb004218c405c80bb004a10940b941eb830a07ac320824780163d6401041eb830a008407e8399019a18c405d82d903d600920dcc1b9017203f40c2807d0732091a0dcc185004206e400582d90c8218c40ae88f70e4a30aa16cc18501fa0e6406689750c6202ea0dcc185004206140dc86310c8207ce0058cb0837303f41cc80cd0cb618c433a87b50eca218401280bb801602ec0dc4185830a07cc410899283e7002c55f81f284df01f423090650c4d07ce0c2826f03e620844c1858508c109be0c2863483e706141cb81f301fa0e5c32280bf048f002c55b41f381fa002c0668645017607bc0dccbe5182e2f8a0c2c00b157e06120c7c01312a60c5c4a6418580263aa42e1899e830317c4921417d834e260a0b1c9510c9225620b0d14921f105667308a3481cb002c55f40df957e008206bc49f0e89008e01188ee8107196c0098e6f09560ea44c4404d874e262a011c983132607bc827400b81ae058c0ac82e100260584026800b0046019c0be839b0006061407683c9035a427c0e683631ef634dc06f811d01ca1dcc6fd80830b9a32cc32081810c62355a0c2c013129a019c33f417d82b205f46eb817d072e035c009816112960b5c0b1928b0bf2255a0bec1630a0e035c0ac82e10026008c0be80ed031e06149458988830b411c0c2418f84de008a0c2c01300ce06041d2808d0c0625920c0c01307ce266c249899682fb035c0b083d082c7035c009804d02b2058447282e10046058c6eb88ec82c7004c3f29047030a23d20acc15905c2035c0098161009a002c011806702c606041d0839b02fa46ec6da879b1baa148c0f941818046019c06b815903020e5c360832f251617e431741818016035c0ac817d04fe411c2d8862e82fb035c0ac802300ce0cba0b1c32f04ad05660b0804d01ae004c472816310e60b7c170800b02b20e8447586330b9e148c47a415981ae004c026816111ca058c0d682e1072e23a494588f50a1214ec19580cd008e0bb40ac416381ae01340098873064223b206bc04d0016008c03380d711de058c33f897882c7002c06b869902c64a2c1fd861482c7058400580d712a2013434c80231122058c1cb83c9035a191416c928b0c2a142429d832b008e0bb468f8d031a160d441b3822f19d1058e00580d7009a23bc4c181630a1214ec2a841638016035c4c1865f009a23bc0f784611f5e40da06bc00b02c2013406b83a107361a640be81630a4606e20bec69911fe148c0b140d7801605f40c78181072e1914768802f004602fc236853b0a124a0c6fd855b0916035a0c0c18f02fa002c34c81610046091c0c0802f04df142429d87972506156c1a0865708110606005804d0302063a123c9c91da23b2401787b50f621b5c3b68e91027a213c929808d0c523c2c4d3418f82fa002c34c8161009a008c47f80ed1276123c0c7892f072e0f2484f86450be211cc08e880a831f1fbc0d2876f095a00bc0c2c5090a761e5c2014181a1f6192a0bec00b0d320584026817d072e19142f880bf019a2a2c1238ed1005e14ec21e8e57114505f6005804d048e3b44017853b0a12002c4108551119905860b0928f009a05840e0861682c301340058161030a002c070800b02c222440be8397030219120bec1610016108c4c141618046002c02681a302fa063c28382f502ca03840338dfb0a5a05842239246831f068c49281630a1214ec3cb82470f163d4448687b5011a1b5c7738e2e82fb002c070800b031e0e5c32282e10cd6068c026802300ce091c0b2817d005e142429d85f11f360cca123c82110f9063e0c7800b01c1063e00581c110420ed20bec5011e2205140be404d809a002c1cd86991e36063c0098023048e25343198f510f161ec44a4876d011e09bc32742478016038430d418f831e008c044804d00160e6c12389790f162582123c08900fa3c6c0708247137d063e026800b00460e841cd818f12f218cc7a8878b0f6225843b6808f0f3e26320c7c69905ee00bc29d85110f2e063c8a98e2f0daa1be4351813d033e1cdc0af42f7904239cc461418f839a144429d87971bf612a421f807b088e44d4894857b029a1ad40c7868b0a810ba629587bc85c3002c34c404d8016008c34c804d01160e2407087f705a7072c8c48294809b002c34c8023009a)) (q (ReplayFast.packedGroup 6 0x3a428382dd0b763c543418799130e39f42f3406380c603420f4c2dd110d03a6476888f11ba253a068c00b157e0fc4010864107460f040fa82e080c71a5c00780d100c603a40c081b187661c7426e8f1283030b7444c40e985ba2232031c69707be002c68783b300c503464c589770b76196c319864f0f3239f47d18ebf1f7602be2fb894f0c4a261a031c213130218cc2dd8d1b23c2345202ec3b30ce1016e057828f1686089c61c4057866e3ac2007c395077207a4299825905ca0e1c02b905f00b6003c02e80d104be008417f82d31da2259a02ec395077209641c382e50a6607a402e805785ee17a402b83030646137c25e8291052637648bb85d90b5603a4303405787720e5412c90af00960e1c172905f06ca46ac28880570a92046c60091fb2156414a02ec395077209641c382e520be016c068832305220a4c031818100ba0b048cc405da3ba0172068c0d100b7451402d41af89fe22a2031c2cb058a1484888405b872a0ee412c8387215e0b9482f835b0a2206c48d58549035e015c02d847d00ba46c42b091dd24da0e0202dc0fb00b643b4344819680af0d6c16582c50b56015c88880630d124012007c3b9072a096485782e503d2417c1e1866b0d2e02f41318fc10d22003c1b2864703f209bc0ff42ff8956244a17bc3bd0d2e0fc217ad15512250bb68aa888485c345544c041cfa2aa259a0d8c1b1002e073a16cc01106150b4e12f834a859b0d6c03e42b99eae4112068d05f06c900d601a80d0801f00640074295843a2d12007c00f000e005c135428f815e088c1108b4e84df1484888924c84bf0b9412f424ba45602aa0d7c50d04b242bc1c3826f21c2092c0d7851e84df42bc28692231d2e1e140218fdb1cce0a42136ce670a3d097e00583b904b233549358327064a0c8c74b84d50526097c148426b8d92225a12fc5930a1509462df926481ef03dc2108406848f116c46b424586e60a6a0f9d1910805070616e85ad038107ae1df866883c3326464e860b18ad077e08d8d2c83a713a432386fa839f097c297417382ea493c0b941c18962314a02bc35f00ad06fe00590c88377002c1a241b98016320a0cfc00b18d504560058114833b002c861418f80420a520c0c11906f905d6005834c82e7002c1a4415d80160d3a0a4c00b068d045e1fb84e081b314ec36a40bf85ba045a05dc00b2249024e0058c7a80ef002c629406f81f207347ff4023827a008a026c0131315008e7478e928017002c026802300961904026804b048d008e0b9804c801701340058abf00ee1904010802300de238c0f9406f8126002c05c863117ca0a3c6d5402380ee0134049800b00de2afc0108023073e17c406683bd01760fcc32980bf004a1adc8d788ac817f190405f91f111c62f8205dc023001601348d0864723520ef43a9852b0a520f8c8018daf1ac901de026806f00160d6c63c406f80162afc011804d0786024c005802100de000c05d80bd00ed02ee82c815d0c82178418d88fb10ea05240cf407782ba190467381df030101be026802107260e640058093004601341e180cd0be201bc05f8be2809b024c01180d900160e6c03b82cd002601343a980bb0a760384189404d86c6013401787830a76129c36a8c7280ef024c06c839b0046002c03b817500ee000c00981b90346063c0f6882108ba230c3eb81690dba1e6c319878b1172193c76188b1074616cc46a868f1806215a0c7c01305ee00ba03bc36300ee013600984bb009a067206cc00b012601dc06c80e10c6213fc04980d9104219ec3d587b50dae1d9425f84ad0346004c95081bb0c8a118c1cb902104fd0366049800b00ee024c009800b0976063c06c81bf01760c4a0dfc0930026063c06c8ed111fd036600580d8831f024c0c781b99042095a0c7c023001605040498013031e19141cb81b904fe43ec43e41b99042024a0c7c023001609941ce80cd0be20c241ba9099055e09ac15c418190f23d24494417580463c6c1cd406f8c62009443087610f623a144d8806f122d036619e8022812703640ba80930016012c010908d030218dc27f9090830346244bd41758302036606c80df80164a2c06f40d981260e6c04980230016036444691bb078e06146e388951ea217dc247845b0f5614f484840d98016008c04982cd078e06146e3849d0bee03644bc895104da263c7a886a720fd03661e38dc70bee0942049c00b0126423455f81750046063c1c98021037203646dc41b9895a18c48c48985245e26520c7c093030303840ba4093812605ce1cc800b1ed5024e049800b02ea06044c181a7157e118425691890ede05ca0c0c1810127002c1c98397019a024c9128174830b0f1c4be418182ea07043784093812622420bac00b157e05d4945895682eb002c0b1802282e7263417f898e82c70f2c18083db0a95051e200848d1921039605f8fcb037d01be0d1832880d701ac1f0806f11e102ee2538ff08127060432240838c262ce2035c17700d60f82026c4bb002605140a34023804601f4005804d07323daa026c083009a008c009800b01ca29c4846918914d9020e01184ab001601de55f802e809b008c03e80bb009a0e4c1cc807711a605d446040778176002c2558abf0c5d0136011807d002602ec00588db095618bc3c185090a76074c25a848b0b2e4a5c46b87b10f6612843b6878d02be) (ReplayFast.packedGroup 6 0x37e00785f101be320a0acc2251865050e12c802481a3303463b83191865032e1598126816f004c403409b988231a418a8cb0802b00540d3800b0af6422200ec2e30049006614988d900490056005800f0aee15a42f68c82801b001c0f39034800f00740e685750ade159c2f580072262171400a800d10b5005600985670ade001c89885c50aea17ac0e68815001b12946f84007801a07b42b385750bd600341fc801900161424894913509a636b41a180150136001a00ec00f0aea159c2f990bd002b00341fc800b102e02da006c00d0196485a006c1430026159c0e6903b102a050c009800d003a006400a80d122ce45c20a1c14309f6208c0a1c00b0af2159c31e85750bd635f2065c5670aea17ac00581cd07f200341fe8019226249442508dc920761a3415782bb226e020411e80ca81a3003400e8019002a387a066c2e7004902f62148b7e8137026c02540b7804a012c04d9022810309a414b802480970a648638024806b1b8c620402587d2034404085090a7612cc0128abf1bf6122c01a80ed009607343228699002610f43ff896b0b72027c2b88e6c806b00d405b86450026222a05bc035078602dc03e888a816f00d41e188c1004a16e46fd848b017a21dc05b904d116d02de1e188c10cb62d9428c85b68103034401a853b004a175428186450096081c44e888b118216e432d86e9116a02dc45b80bd010221da05ec025084a41e205bc65b0dd222d421a88bf0da621da040c0350096222c0408e611181020601a804b11163c3445a87d10f9e142429d86970cd6151c05e808110ad00d601a80cd1296033405b80350a76004c32282631376009432d85b9084a140c3749079135d033605b853b02da464406682630c8a004c3ff8402819b02dc29d816d232244bc066864502862e8403e41438ffe07aa066c0250a06109429d816d2322142400989751c5e05547af8968816f009401a80b7019a0f0c47c85090a7605ec456894b028626bc1ac819e819b19140098f9f11d102de01a8f9f11f2248405b80cd0c8a004c47440cd81f22d9428e8916816f24840d4891c810318ec1b74035a44a191401a8081004a1094281891b12ea19b483c89688103020401a8e61124214ec28486e10dbe00d473081a31d2a28e47cf914102b1020601a85090a7623a40e48974806b4894322853b04c61a5c01a8081078202dc48b8f0d1f32286c0ce88ac8103142429d88e9134225aa01ac53b0c8a1a5c13183bd234246a428480fd019a14ec2a3800b0c8e1b2433580fd030a07e41b7863b1ffa074c15182bb006a0202068c0210c8a004c4b940af815e03420d3c83d002620020aec83100261ff20a4cd2d1a6a36a43078da0822b34bc074cd290c1234ca068cd970c1a368a057c60b0c1e366a04dc2a305420dfa04ac0ef0981020e2848dfb099a122c770408196de020c082810b171d001e29d850900160204003824a810314ec005809504da02aa03cc079061901a60ae81370291003e005800f18d501760388e54801f003c02e804b0ca5003e02e8081001e026c034804b096d026e04d896300964624010409b8096008484686970956259a034c09b00d2012c01080af06b6462448740af8e2a46244fa409b834e239a034c04b004201a484686970381003e040805d00960084007895f01363b44485409b882a46244ff40818102017402580210c62496c820879a81030174025802105e6003c040835b01360d6c00780af01a2059c78c40d1895624da057c00b23b5026e02580210c6223b478587991cfa03444c5865b035e3e847e380ae81030174025802106ca012c00784150b9a190408a886880c7135c514405d80ba194c6fd883f06be0d64040800f039e01f202ec08100c6026c074807d06b607a4010805d03620dc202ec35b0016017448941e9a1f6070648983b305e906c609e92530c52132a074c6970016093a04dc08100c6003c416882f013628140d8816703823ad40108e61134a0b9455f83df01d107060bb836483630b34485409b801e018c0408697078626940d188af013605dc0b483651d6a00846e283ff0a7614240b489c30dc227fc36f925d1d2a280204dc90b06b62afc26c89f08103026c329883f06be02041ac800f0e0a06c416181c0839f14ec25983c30d2e000c347869103a609e495e81fb0a71070617d800b1cd6239469e83c3221d06c629d850911da18cc28381670362262c0e489ef129e17dc31285fd130d06c6476853b0d2e000c347828b03a5026e031800f12be069c473809b0786259c1d989eb209a073c3df8cb3174a008204dc8e70a0e026c4a441a786b625747358949078606c44b3411584260942031c2e50382018a074c66903fa001c00585090a76092a031c00f00c6034403e835b01d204540058abf07e200841d190fb05d90456007806301a201f41ad80e907be14743f087e3110a141c76884cb1e2a0084314879924a637dc0ab8fef0cd222aa074c87b0a0e234c32d85bb1e2a3a043cc87311cfa22847d18fbb0bee189446740d180161a5c72f406385ca018c1ad800f01a20454074835b030207d428381e901370ec40d39013013618a4318813d24a600820c0c00b1a390346031835b001e0f7c34b80d103020d6c34f81f5076627ac0b3904d0f7e087479b41f585ba21ca0c0c89911ee0604283849d240d0346476888f1316)))) (q (q (q (ReplayFast.packedGroup 6 0xd0e0058cd68097002c0254341801630d219fc00b199500660058018867b002c69f43378016357a19ac00b162d0cce005838c8663002c5bb432f80163452195c00b1aed0ca60058b0e864f002c68d43258016321a190c00b19c90c7e0058cc0863b002c689431b80162f3218cc00b17350c5e0058bfc8627002c621430d80162d2a184c00b17790c0e0058b668603002c60442ff80162e2a17ac00b070d0bae0058bec8557002c68342a180162dc214fc00b1a8d09f60058bfe84f7002c6bc4267801635aa131c00b035a0f141c641bb86ce06ea098c00b0261098606f8362848b002c63f422993fa004c4af421f8016360210ac00b19fd003e007801d06cd081e80e802e83eb14541558f7a839f002c8608d15042a33420d9c00b043d066e00a8960831b098c12d4189a05e06e20bec01311323a9413f86651cea3a9420d827e82b3002c6b84153801632020a6c00b04cd041e0058c8881ef143485281ce819731c40ac8b48818300ac06040c79a261c3c68c40bd817a2df46c2842d1b1102f605e8b7b085e361a05ec42b017902ce11c827c8163086467440a9a34a314a02fc29d0195010602081a5033501060be8950802b02e4458400386760d8419d86410992000c259800b008202c405980a90076476400a80c7003208a42d78363029a100c00f80f700be0b141e381b32105031e17580c7003902ce025808104c20bd2058c33b217d010619d90bf0676000c32084c90966041c00a80b104c201042d7820702860d8c0c4814d09f2100c00f81b308421bb2058c33b0c82132400580b101660d841b1801d02a60912059c143040e03342598003002a0d841b1818d031205343fb81f5036603dc059853881630cec00186410992041c00580b106c20bac13d820281630cec001800b002a190425984c90c3a080c150829f05460cc434a836309e605340a98407003e02c46f6424780021ac2078c48f131d00c614c88a300a22244786828f250200c4739862f1ea21ed43d8874f0601014629d928b0c5d00c609e88910532228c786828f0622068c940848b1ce601441b082130c663d443da87b10dae1d3c38980f115860c7c46a803122a6091c233405180160c4402890bf1a95001e00391b3003d0a461488299860618bc17f88db0532161446640858a22021214cc891060618bc17f88db05323e9c147430386060bfc46d43038cfa489a17fc17f0093002c024417f919a224476487b50f621b5c3a782ff051e43ec3178dfb02fe0c0217fcec90f621db438987b50e9e197c17f862f1bf60c0409e8155118618cc18e88c28603122c92991290c520ffc86c846702be116c25088d685ff224427f8ee3231226cc09e815f1186457c1f241b78a760b8c1818a490602377c6ce88c3092e06dc4df859705fe29320dbc0b9036e141409e874708d10c1e2549280860714ec8a98301a47e036437c8ca085ff005420142fb878a42ba17bc00b1a950b962f285d900310a3e147800b05ca003a147c28f10f90bd600e85988043008452f4029801600a2179c02f253a1182178c021127a004c47a42ed85122492173c1550ef50b96817861d240a2f3a171c28912f10b860108a4a85a70a2403e8978816702cc8538018859b419c3ce86668513004c14482cd08ea067a166c3cf1d4a0a1400982cd0a3a2602166c3cf1d4a0a140b68013002a0f2c7ba81f90a564644823897e83f703340fd42c3807a0b0a070c0df01c107fe5d481fe85870c4418342af8016154a101d02304050a6671a83a322a90a4612b83ed112109c653480131329043e017898880d703f4087801300d5082e188807c821f082c138410d80a60032084c29102122e140878be882130424381410387ea315c5f78105169903fe07f8b4d02060a6459f40ff81fe043214dc1b1071d0a662c5862c812f109404b429799b210b45af4111834e1a52083c4c50c81040e0848103166903fe08380fe821b2e34088810c818303045d54293811a4402148cc57173e04045f7428f802621ca145c22503090a26912894c850b25dc0098a3c81ff162c5c680ff177d04560e981d0815f02bc08a4265866e0c8c38d41658f7e1c640b24025a0920092122c245004907f60fe8024801f003c012417382e600920fdc1fb0049011e13280468507099432e427d84ca440a13dc2650d4109e6257802484ef1254012420184ca080213ac2650ba509ce935802484df4a7c012426d8aaa0092135c587004907060e0802484d3099488b426384ca447a130c26520e9097e1328dfe84bb0a14012425b84f6009212cc289004909461418024849f09f4012424b84e6009211ec277004908ae13a8024844b0974012420784b600920fbc1f70049033e13280ce84070a6c01241ff852200920ccc2f10049030e0618024818b031401240e38e9611ba055c0e3015600920b2c3ad06a504fe6598de6810b05b41ae8085033201e40a5806f022f232400f40f3886a068c0b285070a7e0edc23b8db113ca3ee436d851b0cc619843cc813f09c6194432a857f022d001e00380f283fb001c13541fb800e11620fcc0070cd107d600386ca83db001c1c841eb800e15c20f4c0070b45079e003822a83a7001c65d41cf800e11ea0e6c0070405072600382608383001c8bb41b1800e384a0d4c00713d1069e0038e9e833b001c3374185800e15f200fc007003d) (ReplayFast.packedGroup 6 0x5b40f980de804b06b400983c51d4a0a3c34d8899008e018401240478a1214ec02381b8852316c4114853b0ce60a2e0099225110d0a162878022838b0714009895482fb1b3479f8151003d037e06f817c84ff037c169404181be0102001c0df000503c606f80f084f7037c176403181be00c20bfc0df02fd09c606f829884df037c14841b781be06da12bc0df05c508b606f828482e7037c0b9416181be0582114c0df04fd082e06f8256837b037c0de41fb81be0cb20f5c0df09dd07a606f917a83cf037c1b041dd81be228a0eac0df1161072e06f8a5c838b037c4ea41bb81be260a0d7c0df109506ae06f892e834b037c426419b81be22420c1c0df11dd059606f836882bf037c461415d81be27220abc0df06cd053e06f83cc827f037c4bc413b81be298209cc0df2416002410292a9064604ec0b940ed8eee092400a408b8116008a071c4530045035e06f898700262972047c08f0045018617c80e280b3037c07680590046140c2dc880d079607644c7849300c205b47ba84030a5646442308ec302723e02030c0df01da01640ec898f0796008c47780d7053203ac0eb81d500c213dc7f540d781be03b402c88ef03b2263c06b802280b30164011813f0c8600ba09fc1b9205e2afc29d8509079604fc06681e881db008c281805901da44fc32a40ed8b72008a02cc0df00460164024827f01da053c7cf892e829f037c0a781d914b9053e06f80230b72127c0b6884d0a060f2c2018f750a5646440de8a5f0c9a407409cc7a1027a37840c186cc81db037c02480130046016413f83cb03b23e7c4768f750a560c1a02ccdd700461fdc06f81390b7203b452e8983109a24bc41c80590c2a27f428481ea827303b400989870832140c2dc84930caa1e846f0878d03e2019c0fd82d70c01036604081ff0b2a17aa041c01d0029008e011922501be072c0418023002626640ec80d88107037c0418023244a072c11680d88107008c00989850752037c01180130cfa1a648aa8abf132d008e06f802311aa06240a789d3131a020c52d81ad1d4a050c49c838905f629b41058fa7148e29ac2848f99140e147c135408381be263401182ef11a9008e06f814f13a626346eb80ed14b6020c0d28023066a1dba011c0df029e274c6eb8a5b01d61a641e587f703ae008c1b181391c86291a0a7c0df131a038441088d48047037c01189d31272263442c814f1bae03ac0768a5b0a2a020c0d290fb14d614ec2848711035629b420181eb02ae06ea0a7c0df0046274c49c80df131a04fc7688a6a827f037c6fd869903b212a2011c0df127226340d18ce714d604fc314802324a504fe06f898d1272339c53585090a761b843b140e39cee059c0b240d981be020c06c81cb0026265c07189990bfa06ba071c0df0026411c4c283890286375c16a815e81b3037c284853b0026204c0e58abf073203643db872f0372241c81790ab23ba101486f889301d60334145835681b3004c29d84b3070e3b244c2408381be09c2035c6e10e95005606f806b0cfa1a6406f80d90a1e01ac09f8013010622c400a849d136a10dc50440d981be173409f801324ce09ec06f806b0cfa1a6204cc401081a324a041c13f00d6020c06f80131416196c89182b8810737ec06f806b027e004c25384a5140e27ec504406b81be04fc0098083140e499c2e6849904ce037c035813f0026283404192670b9a026429d84b3094a07745048387045206941b7876e8133037c04c8a0680d7037c09f80130106281c0358099a312282a035c0df027e004c00a806b01be14ec09f80130106281c04c80d90371026624c82e70da60ffc86c80e280d7037c09f80131162020c2e6926700d60264198408381be04fc009814f13e63d443da81b90e9e1d9485f8f21141614ec94180150105053e06f813f0026053c29d8ddf104222c20a7c0df027e004c505814f01be04fc009912302ba08a441d8385027a066c7a681dc82bb037c09f8013141a3c6c4d381dd116206247a48a0904de454a0a7ced1121904fe06f8961027e1a644b38e770cb60eb43e29155029e1cbc4b289630a763ab435f83d6827f037c4b0815d1292071411483a5208e04fc1e5829e838b037c0ae894912c23c6c0d6838907920d9c6eb86bf1e2d057606f922512c104fe06f89650a7625840ae836706c21f0c17381550c522afc94092250d32252478d81e70d9a08a435f8447074a04fa0d3d1dd238e164429d81a707d5048e2a6812307363edc0e291c7071e0ddc317439b8a86151428f853707d50e6606f869886ef0b7c03b4321839e0c841118376872f295c11782c885b30b64108416f82de383a02ec5bd00b9031e14681b88017002c06340a9801602a217dc00b05f50b9600582e48537002c14d4277801609da1cac00b1ad9009600580248727002c60d41fd801607f2161c00b05850e46005859e871f002c1dd438380160e0a1c6c00b1ae502ae00580aa8103002c040437b80160dea1c4c00b0ef1073600581cc870f002c5e242038016080a0ffc00b03fd0e06005906086ff002c610437d80162eca1bbc00b196d0dd60058b0c86e7002c6784371801633421b7c00b16150d960058bd286bf002c6b7435b8016359a1acc00b17950d4e0058d6886a3002c688434f801631f21a6c00b1af50d2e0058d7e8693002c6ba434780162f421a2c00b1909)) (q (ReplayFast.packedGroup 6 0x41bc218813d0c520e3a069d2811bf63fc42938021029a051c06b848507310266045806701a604740778dfb039610cc010407580ea01fc05b81a502da03ac04c41a5a44a02f20d1c0170116065a0ccc16d02eb0f2c07581d6825f074c00f80d11ff5008e0118edd027503f607e8488812303f404840fb81fa03ea012c12f004904b60968024811b0234012408b81160092066c0cd004905ce25280248237046c012411d823a0092092c1250049047e08f80248243048401240ef81de0092075c0eb004905c60cc80248233046401240e781ce0092061c0c300490316062802480eb01d4012407f80fe0092063c1a30101017e14e805e8153031c054415d8b1e0f520adc42508250536212840e829310942e6402388ae008a09fc44f004504ee2288022826f11140114133888e008a046c08d004504a62e08022824711040114115889a008a083c449004503fe225802281c3110c011407b80f6008a043c0870045034620f8022819306ac00988ec817b0a040ae404d809a04ea05dc1af0026201205bc0b7034901a61219202805f01a401740478b76011a051c013045a3c340d5409b8026077204ac023094e0092044c0890049011e023801480d314ec00986d30c6606da030c0ff02520092006c081001a049a02cc4530046016403081d516d50186214842f16d1016622980231a4e2db42158d22807712840114009844a002201acbad170e036c5d3401b96a641f462e40178a26008a008c05b110606ca004c1ff05ca00d401d800900220d5c00d84a7002d006e1728011059200d42b58573003207fc01d8563003608cc8808293072e008c6fd863d017616e40688060803700d4008812c802f008c3e680e12312063a008c1ff006a03ac077811b0ae6158c6fd863d01c2063c0e28631091e327a004c03500320b942bb81ff001200448f7902f0381004600b801105ca0e640a440178ad6385400c4011806a0b940ff811b0592048400c80090aee40bc0e0820d002a129c01185cb0b7a0e6400d4009803215dc00880090972005c0d88e0903fe004400b827506d615ac17285d100b20b2410882130a760e640ff80191f6e05d202cc1ff0032176c00b8011001215dc0d88333006a295c15e80ed0136006200bc01903fe15dc01a8009002e0b9402c852b00d202540a781610596046c29d8fb7017a026e1cc908d23bd0256004801102e2032202cc4b90032176c2ee80592102053a02cc1ff006a0b94165811b03d500ee00c8059097204d401d8e0880d315dc52b82cb022a053a01dc5770ae600640ff8059012a00d4008803b0bb604dc14d813305ca158c1cc853b0c7a026c13f80690146032607580988147053c0b082c70596363444181de812b01640ff80190bb604d425c813d006a17741728563016a14e404a80a3059641ec52b811b01d6085c29d802301c20b340c740a3806a006402c81350972176c2ee8539027a0f2c29d80e11f02063a04ac4c71f6d01662bb82e5003207fc01d8035012a0b240a681c1220e08340f98014806b07fc00c85db02463edc17280a300b215342bb8399020e032403780dd218a00d2091c50903f900d600c81ff05ca028c02c8573073215342ed8263061e00d2083c01903fe0b9405180590ae60e642a685db04c60c3c01d803f006b00d4894815b04fd01662a685730bb6098c1878577205e158c0f683570796016452b8cef156201bc83d850f0d9a44a410b81a7024605cc1618615027e07a4726827a814707fc29080190bb617741728563020e0b2c0518a5719de2ac407d912924a2008c0df869120f613cc8028481024607768c48614837f008c00c856b07321c320bac18106a608541a1825320d5041e0ff854d0ae605d418783c70732041a0bac01903fe082429085770ae6176c0df814f07320a6c55f803b236e05d20dfc01903fe0f1c0ad8abf073637ea0adc1ff0a4215342b980190ad60b948db81bf02ea00ec0ee815b06ba4422104c54d0ae600941858209217e0e02104c82104ad07f629d83ea83e715ac70a805a80372e0c00d8ce083bb00ec2bb80a3012a36b205ec0bd01c50756690842d1a4d00be318802e839f1154011415982b2183410f410b82160c620d6c30d02a610b41a7415f8606057c19740578672015a0d1c04b046a0bda095c2030b220122084c12b02120092093c1270345017e02f82b303471aec012419b8b3a086484d40c7818e05320bfc2a1067e0884155415f885a0d4208bc1cf06420dca06fc3410446054a04cc515022d01e66fd8ff480c3008c144809905c101460ab81f704c1012610191e303fd00c620e8022804b0184012826f00920a3c018815f033605fc0288ed1031219ac317850907d609e2030c025009207540ab85bb18e2479c6394049804a00c40af826f04e207740b4819b034614440308189009207542dd83c7028609b413982f90a921b4c245925b0f321e846fb87170f1a070c1aa80d304120b1416782d11d150186012817e80930094018815f04de14440bf8de30cd606241ae8fdf00f20f1c0fe4025809208a4912904704160094317404980920a3c03080131d52226414886d08093004c752820b02d201248bf889880c31e9439783d307b201841d5820a80c3004c16b81430f3639941c4929711310126024828a808f16cc2dc84790045009600987cb0a76009411485b1051e) (ReplayFast.packedGroup 6 0xde1868023000a0474164402f801e0c3401181ff042602a40a4808b00a1008e011830d000a0c4c10d80768047008c00283928053029c87a4023833e003c6e78269006e084c0c6858f02ba00a40178023024603fc0848053021a02b413280510272022c29a876b01f5008e01b80230316015404b402f84d2064c02840238b1e169c2e44005801e08cc0178213000a0acc011803d033d0016017800f0426049c0c6819f007a0012017c077001e00bc00c82131c5100be16e800f04260acc2d49101005e052404a402f820604b2007c07701be067c1098039005e003c1468595008202a415980b3024d0106109824f0009003e01780390c560afc15a800e805f00bc03b403980ee067c1098323007a010401b820123ca00e201ec323008e376a01cc19f0646084c01c80810286018a01cc213033e0c8c03b803d040a158401c8047008301041138294808f15942b082d88083311410d8b4e807301dc1099101005f0c4c10e815280470af40074005801e0af4175800f057e02a403b8023061a049c082822704420314096802f189e30bc0028c4a805f02840cf8153068a0d0487b85a90716163c90586930dfa172439a8382804708cc0a982bf0c160d12007c37b05ea000a002c5a90b1e482c2c181570b92068a001c0230006003c0268005005e122c04a803b01ae3e4422d81130d8a06ec3a480b908d500be011828500060102011c00f1f3a0012007c00f004602f2007c003009a003c0878005005e06ec3e080bb01e5008e0338189007200bc0dd80cd000a003c0878145016e008c02e80eb002a031406185150fe604ba017c03900060014017801500e20a1404a80418732153a017c003009a00e4002800f021e14040338189016e05c402081790d0202f402e80eb018a030c28a812d005e04ba020c003001e043c77c804c8073003c08780670006013429f800500da0a1401c823f037500e6256800502ce3f8423886c30d520ffc0da87a5082e3d4c2d981ce805f05cc40180d6804302546fd400f8006013400285970732035c3c1807500da00ea003c00903ee4832001c00f0a1214ec00380050a0e05dc6fd848b012a05cc2dc80d708b6455c20c8d930bee0ffc89484cd027a000c01080bd244a06ec07280a302f603342678639002a02ac004812103910086075817507963aea007c10f0c620014087800f23120a146da80210f36145c3d640218c6212b46da8e310fce1e64033842707fe06d420b813a801f001c8c48094800f0014003800f1da2043a007c007001e14ec284802107fe076406b800500d63742010c0050a1214ec89484cd027a18a482a400f800a001c05e80211bf63e7c00740218026001408781bd0eb9003e002803b1e3e035a003c1bb034a06ec16f81d901ae00140bb80070a76043c24882d50042315c0078c6e8043150c0b14007800a3e7c14280050a0e1fd41ec86310e561b8408740058192001c0268021000a00bc06b804f05d24a02017c0c9000e013400280390042011c03f807d037602e40178fd103b21b7405e804102d202140e1803109d901f603f80c9008e001401c802105be18648c087930a061cbc0189175090e03e405e40058192001405e807d01ae00ec02380858192140c01c8021117a06ec05c802f1fa23d5203fc0070c0a013203ec0c900420014027c0bd01aa3d240dd82df0c3d00160648007009a02dc288816d009e0504201901f0a8600148c8808702fa19048d38324809f032401081d901f9001e00380c9004200e4122803b01ae013c08981ba809f03240038039048a00ec06b807f017a05b433e80b70a22407c02783a303f20014043817d00f9013e06480210172001c01c82450076035c22d804f12dd01fe064802102d241b40e381ba8073032424e8020800f0324010800700fe37ec08784010936324401c814c80ff001c064867d0042053c0b0849f066d001e00389fb01ad001e064867d016e008404481bb012605b480f80f901ba14540e885430a6a021400a82dd017e01fc0879191000d021606480b7010a01f2049c0c90376008471b80bc811319f41d68089029e024a044c0c900420b7c05b816d203e03e406e851503a2150c29a807f000e46440878401069e00e601c80430d9901fe06492a5055a01da03ac1730b2e035a02ec0eb024d008e0c480cd00420324075812d0916017404a40218046122c04a817301ae116c20c85030b7227ec02691891b260ffc0cc80bd244a008429d913505ce009685f81b8804701fc00a8075004606249128171017a03ac09640239bf601fc00a851100ea02dc0dd8021031246240b88025025a031406180e71ce6008c00f822d0296139a03fc07500fe02546fd85110b7602240099225131202f43638f80811306ec01081bd040e1da409e83ff09ce04ea03fc5bf0932140c10991890f1608b4798879b23021d2473282db05e606ec0aa9129005e42b203ac067011601d4116807f091605cc06b841903e21d0c39e407f80ea08b40448015011601fc6fd814d0132008431b84010c820d6a04cc013131218dc8d7407580ea022c288809901a613d40c58187055e03bc9408dfb00f2149c0108483028e072a077c0d30316022c04480150b7e01d40b981cb01ea03ba069c0750132022c04480150b7e144403f80d302e6048409281cb01de14ec5a88057015503be03380210322))) (q (q (ReplayFast.packedGroup 6 0xd7437f8050800b004400a800502620ce42cc878522521902008c1570c5200542dd8023000a079c19d833906ea1444802816f00520042002c629002a008c00281568047005416e8022800b157c0458005025604942df8dfb238e0e32002c11f0009008e00a85bb0c9e127479c400fa05e0332000d02f004e16040078223000200ac305825100460d1c18d802106b2076c3738e0d01b60ad41be402b813a01b2000c00f0c1600b4019811d17e600b4019811d001e009c1118581205e094417f802b00da000415a819b062d00ce817800f004e088c12885ef047a16cc021402d80460912013c023048a003c30585ef187a177c03885ef186e0ad4007902f04a217bc0138c2d005a2e42013c5ef004e04745f34027801e182c81785ef047a009c01a802100660a5a01ac00f0c1617bc0118034804f003c30585ef0046009c01ac03b19b5009e007860b205e09442f7823d0b66008401f8045056a2d5c0138b3d16b62ccc5aa802d805a095403140278b66009c01a8b8717ee0db45fc403580e61aac3568e0d0d66018c01a40458c1633645af8bfb176200b411380732476018a01fd02f0bde08f407682c11879003e81785ef047a0c7c817823d001e09445cb400fa05e08f42d9800f007e016401d800c807f003c2c085ef205e08f42d98021007d010e00a805f049100fe02d830302be0d44123806c801f1604817823d007e0274007806d0622084c2df808b02ca0aaa01fd02f047a008c13e811d0639008e3078023037240bc11e85df00e20d4201dd02f047a010a019c5b3002500c6304834d0546008c307848b01d2349415d80310406166c022825f00c21274208808c806300fc05380ce8047183c24585b307fe10a40718031004600cc2328283178500ce2d983ff091610a407186f700621824151846517bd008e018860908ca00cc115824b17be2ebc1548bb5043212740114033893a00c4307842908ca2f0c12d8cc5091603a42d983ff01c6023400a82b5016100c681782510c1e08f42328308803f00c40194003809e127400180150b76054a001c19f02ae000c8f38caa80070524908819f002a16ec1cc91e7048a001491292030076000c00f86cd02a2079a001c18905be071404f845b0c32000c01c8789046e012c3a480b50e65013e0c4801d06ed010e12882bb00c100ce142813e8007155c001402983120332006c00d019a12740108244801b008401980af0052003401e40338066084c010802902924414019800d020e06ca019c02100520034004803306f2005402a80570086013c094405780420e640ac818080ab00840054033806600840148057205a00340768f7d00420034101805503fd015e0108dfa80ab094415b806080670084014800d001201540198021001a0054032805704a202bc118829e80af37ec02b4065801a00840ff82b300c208bc14f4055856217ac00c403383ca0084014800d00120e8c0198015041e010c032819d04ed00ce019820f002900ce1d181e5004200a40068009030a010c00a820d02c2050c17a819d060a00cc0ff404383520442014c5930b1a02ba010c029001a010c01081370266084c0ab80ca805301540108095010600a202ac00d0042038404a8055003a00540108095026e04cc070800d00aa096409882a7072101562c98049007e3edc87a80a50a76147a021c19f00ea005424583ff008618a492d879b0e9239947e74043804204cc02186cd00ea00541ff92530b7601bc91287e7031d010e0108075002a02541ff80430bc616ec3f3807700d21f0c8ce806f00aa00a4912801f031d01de18881e680eb008404a800d003a002401480718b2617aa02bc0191f6e07fa014c00d0406006401f80288043003401081b90b26013e208803f0091008600e804e803718ac0908013856a03b2006c057001a09840cf400b83c2002c307860d0691003602b80690f0a01142cd8ff50822023c29d8071046a18cc00692810042006c408802e801b015c3c28071046a3fd429d859b008a1044047801303c6178c808819701ee42fc006407180ae1e142cd8045082201c42f180690c6631da038c08f0329015e0fb80151fea14ec03c805708fe4802037c61500ce1da2007c00f221901b600780c080d7003c0784069801e095a033c00f03dd019600781fa80c7003c70b405d801e266a02ac00f1035014e007899e80a3003c0c14017a05e0e52006d009032e05ac0064013802e14340ad400f849a14ec284800f002601440db8f5103721ed428f90bf0dae0682028c24d0a76142400781b9217e147c92981352175013e00a85bf0292054a026c49d0489003e410800e808f0f1c001400f808e025404d8189019a003c29d8509031207dc00482fd0371011e6fd824c80830234007403d801217aa00fc1f502da407c0fc801f00de0a9403d80d100c900e60a18002806f09ac0014011802205fa019c03f039900be03b810b0619008e0b88014801f0054002c077001e001410d8312801f008c0178019061a003c10985592406326c21d8ca6805f003c1098149005e00cc186800f05ba048410990e9007a00e2019c213005e0c34019800f0b122ad4628806918ae00dc08a85c70b4a169c01e856d0316024201ec08b02ad00de017800f0b120c341098023000a127c2e48119087100be03b800f04260b7401790e905ba00dc01cc75118e9) (ReplayFast.packedGroup 4 0x240d6401f8022005c0018009012a007a003d02f002e0024003848b0932007e001804101c5007624c801f00d5005e00b90df0b26006e00980050031005e009902f000a003400c4009a05e1cb400b91c523a2002200cd13500cd005e39685df23ce08ec12081fe8027004c00b80150032162411d8241009100660028ca3002e0054817801d0036004c01081ff000a006462e82bb060204041b24021802e00540098239005d006e00b801500260014195902f02e2000406c85d900330c9c305834a802f084c8f380050b760caa009c2870eaa471400280130932005c05a8499204a40bc1288021226a1854001817302360174800845b0f4e17dc2da80530596197c0234017800a0d7a009c013050e1e6c8e8902f04a2471400280090bd6164c89a8017012a000c8228614802f038c52b801724b6005200bc213011a08bc24e8cf519ba3404605840b1b21004e8e891c5205e00243964011a05e001e2c9803c800b001400881b9205e42fc003872c8023001412091e7037100160128011000a0ce40c481710026164401e4013802e004419c8005031205c400c801b06720014008818902e202bc00c8629002616e4327879b1cca3a1401b4013811a004a00bc011000a009419c812b02e240bc1c680c7006216e404a80168023001401280030c52)) (q (ReplayFast.packedGroup 3 0x17dc0068007000217dc0048013215640bc001800f02e20ca41b7837100160014034837f062a47ac19e4005800a0d743189135012a05cc178863f00b9003e00780150012477408b910100b5003e00780038006006a003c0010012004c00285bb0b72001c00c8015011a025407140078bee001a000c001205e164c86f800c800f40bc00640018026001400c800f001240bc00382510092164c00f804d00020074008849901c6023400a82db17821194691401d803a099a00fc0050026001c81782510092164c00f80198006006200fc48b205e0004008c6110f1239947648038800f07fc00b80070022007c12280030242) (ReplayFast.packedGroup 1 0x19f0372005c000902f04ba0024009863300d207dc00a85bb05b60cba000d02f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26101 : (runProg 6 (evenMask 217) (s26101,get4 s26101 0) p26101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h38 h56 h60 h62 h64 h78 h80 h87 h91 h102 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s26101 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4138 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z930,Z5366,Z930,Z930⟩,⟨(R u38 Z1742 38),Z7112,(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2830⟩,⟨⟨Z179,Z4744,Z179,Z179⟩,⟨Z1130,Z5974,Z1130,Z1130⟩,⟨(R Z2043 u111 111),(R (R (R Z7365 u16 16) u30 30) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z356,Z4928,Z356,Z356⟩,⟨Z1279,(R (R Z6554 u28 28) u54 54),Z1279,Z1279⟩,⟨(R u43 Z2246 43),Z7621,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3524⟩,⟨⟨(R Z589 u28 28),(R Z5126 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1503,(R Z6874 u54 54),Z1503,Z1503⟩,⟨(R u49 Z2526 49),(R (R Z7795 u30 30) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3771⟩⟩,⟨⟨⟨Z35,(R Z4188 u78 78),Z35,Z35⟩,⟨Z1001,Z5437,Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R Z7260 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u1 Z206 1),Z4773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1177 87),Z6178,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u112 Z2080 112),(R (R (R Z7388 u16 16) u54 54) u80 80),(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3324⟩,⟨⟨Z392,Z4965,Z392,Z392⟩,⟨Z1334,Z6618,Z1334,Z1334⟩,⟨(R u45 Z2310 45),Z7667,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3591⟩,⟨⟨Z618,Z5193,Z618,Z618⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z6927 u16 16) u80 80),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2591 49),(R Z7841 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1033,Z5601,Z1033,Z1033⟩,⟨Z1873,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1873,Z1873⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z268,Z4812,Z268,Z268⟩,⟨(R u87 Z1193 87),(R (R Z6262 u16 16) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2177 u46 46),(R Z7425 u30 30),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3397⟩,⟨⟨Z470,Z5022,Z470,Z470⟩,⟨Z1352,(R Z6747 u64 64),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7701 u30 30) u54 54),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3656⟩,⟨⟨Z724,Z5238,Z724,Z724⟩,⟨(R u87 Z1607 87),Z6977,(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2664,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4568,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),Z5716,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1939 u102 102),(R (R (R Z7343 u16 16) u28 28) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u87 Z329 87),Z4888,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1222 u23 23),(R Z6366 u30 30),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2223 43),(R Z7482 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3464⟩,⟨⟨(R Z511 u78 78),(R Z5078 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1461 u91 91) u124 124),Z6794,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z7772 u30 30) u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5292,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1660,(R Z7032 u54 54),Z1660,Z1660⟩,(R u113 Z2718 113),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4148 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5375,Z936,Z936⟩,⟨Z1771,(R Z7143 u30 30),Z1771,Z1771⟩,(R u56 Z2846 56)⟩,⟨⟨Z184,(R Z4752 u78 78),Z184,Z184⟩,⟨Z1137,(R Z6066 u30 30),Z1137,Z1137⟩,⟨(R Z2048 u111 111),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3241⟩,⟨⟨Z363,Z4939,Z363,Z363⟩,⟨(R Z1302 u91 91),(R Z6574 u30 30),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7647 u28 28),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3546⟩,⟨⟨Z594,(R Z5142 u78 78),Z594,Z594⟩,⟨Z1514,Z6889,Z1514,Z1514⟩,⟨(R u113 Z2549 113),Z7803,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4249,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,Z5464,Z1017,Z1017⟩,⟨Z1849,(R Z7288 u54 54),Z1849,Z1849⟩,Z2946⟩,⟨⟨(R u65 Z227 65),Z4778,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1181 87),Z6202,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R (R Z7393 u16 16) u54 54) u80 80),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3339⟩,⟨⟨Z402,Z4984,Z402,Z402⟩,⟨Z1338,Z6682,Z1338,Z1338⟩,⟨(R u109 Z2316 109),(R Z7674 u54 54),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3615⟩,⟨⟨(R u109 Z657 109),Z5199,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,(R Z6937 u30 30),Z1576,Z1576⟩,⟨(R u113 Z2605 113),(R Z7847 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4468,Z88,Z88⟩,⟨Z1038,Z5610,Z1038,Z1038⟩,⟨Z1879,(R (R Z7320 u16 16) u80 80),Z1879,Z1879⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4832,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1197 87),(R (R Z6282 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2200,Z7442,Z2200,Z2200⟩,Z3436⟩,⟨⟨Z478,(R Z5057 u78 78),Z478,Z478⟩,⟨Z1356,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1356,Z1356⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z7734 u28 28) u30 30),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3672⟩,⟨⟨(R Z749 u16 16),Z5258,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,(R (R Z6997 u28 28) u54 54),Z1614,Z1614⟩,(R Z2677 u120 120),Z3976⟩⟩,⟨⟨⟨Z149,Z4652,Z149,Z149⟩,⟨Z1098,Z5754,Z1098,Z1098⟩,⟨(R (R u38 Z1965 38) u46 46),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,(R u109 Z3145 109)⟩,⟨⟨Z333,(R Z4906 u78 78),Z333,Z333⟩,⟨(R u87 Z1232 87),Z6382,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2229 107),(R Z7508 u54 54),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3489⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5089 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1465 u124 124),Z6822,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2510 113),(R (R Z7781 u30 30) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1669,(R (R Z7056 u16 16) u80 80),Z1669,Z1669⟩,(R u113 Z2726 113),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u91 91),Z5384,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1780 u102 102),(R (R Z7182 u16 16) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩,⟨⟨Z188,(R Z4758 u78 78),Z188,Z188⟩,⟨Z1142,Z6126,Z1142,Z1142⟩,⟨(R u38 Z2053 38),(R (R Z7377 u16 16) u80 80),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R Z3261 u111 111)⟩,⟨⟨Z372,Z4946,Z372,Z372⟩,⟨Z1307,(R (R Z6586 u30 30) u54 54),Z1307,Z1307⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7653 u30 30),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3559⟩,⟨⟨Z607,(R Z5151 u78 78),Z607,Z607⟩,⟨Z1518,(R (R Z6917 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u113 Z2553 113),Z7821,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4274,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5474,Z1024,Z1024⟩,⟨Z1858,(R (R Z7295 u16 16) u80 80),Z1858,Z1858⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u65 Z237 65),Z4789,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1185 87),(R (R Z6237 u16 16) u80 80),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3357⟩,⟨⟨(R u1 Z414 1),Z5003,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R (R Z6715 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u109 Z2324 109),(R Z7681 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3620⟩,⟨⟨(R u109 Z664 109),Z5211,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u27 Z1584 27),Z6943,(R u27 Z1584 27),(R u27 Z1584 27)⟩,Z2626,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1063 u23 23),Z5619,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1885,Z1885⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4853,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1201,(R Z6314 u30 30),Z1201,Z1201⟩,⟨Z2204,(R Z7456 u30 30),Z2204,Z2204⟩,Z3452⟩,⟨⟨Z499,(R Z5063 u78 78),Z499,Z499⟩,⟨(R u27 Z1371 27),(R (R (R Z6775 u16 16) u54 54) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u49 Z2490 49),(R Z7746 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3679⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5267,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z7006 u30 30),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,Z2681,Z3992⟩⟩,⟨⟨⟨Z161,Z4692,Z161,Z161⟩,⟨(R (R Z1121 u30 30) u54 54),Z5778,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z2017,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2017,Z2017⟩,(R Z3153 u126 126)⟩,⟨⟨(R u87 Z340 87),(R Z4912 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1239,(R Z6458 u30 30),Z1239,Z1239⟩,⟨(R u107 Z2234 107),(R Z7534 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3498⟩,⟨⟨(R u107 Z551 107),(R Z5095 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1484,(R (R Z6839 u28 28) u30 30),Z1484,Z1484⟩,⟨(R u113 Z2514 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩,⟨⟨Z905,Z5341,Z905,Z905⟩,⟨(R Z1675 u80 80),(R (R (R Z7064 u16 16) u54 54) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4165 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5407,Z993,Z993⟩,⟨(R u43 Z1789 43),(R Z7193 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩,⟨⟨Z192,(R Z4767 u78 78),Z192,Z192⟩,⟨Z1146,Z6158,Z1146,Z1146⟩,⟨(R u56 (R u38 Z2061 38) 56),(R (R Z7383 u16 16) u80 80),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z380,Z4956,Z380,Z380⟩,⟨Z1327,(R (R Z6598 u30 30) u64 64),Z1327,Z1327⟩,⟨(R u45 Z2306 45),(R Z7657 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3575⟩,⟨⟨(R Z614 u80 80),(R Z5164 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1556,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1556,Z1556⟩,⟨(R u113 Z2557 113),(R Z7836 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z5493,Z1029,Z1029⟩,⟨Z1863,(R (R Z7302 u16 16) u80 80),Z1863,Z1863⟩,Z2982⟩,⟨⟨(R u38 Z262 38),Z4803,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u87 Z1189 87),(R (R Z6250 u16 16) u80 80),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7406,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3382⟩,⟨⟨(R u65 Z446 65),Z5012,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R Z6730 u64 64),Z1348,Z1348⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7688 u28 28) u30 30),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3649⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5216,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u87 Z1600 87),(R Z6967 u54 54),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u60 (R u56 Z2645 56) 60),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4554,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1070 87),Z5642,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1889,(R (R Z7338 u16 16) u80 80),Z1889,Z1889⟩,Z3105⟩,⟨⟨Z318,Z4862,Z318,Z318⟩,⟨(R u56 Z1217 56),Z6338,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2211 43),Z7471,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3458⟩,⟨⟨(R Z506 u78 78),(R Z5072 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1450,(R Z6784 u30 30),Z1450,Z1450⟩,⟨(R u49 Z2495 49),(R (R Z7763 u28 28) u54 54),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3684⟩,⟨⟨(R Z776 u111 111),Z5276,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z7021 u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2708 113),Z4012⟩⟩,⟨⟨⟨Z175,Z4738,Z175,Z175⟩,⟨Z1126,Z5899,Z1126,Z1126⟩,⟨Z2022,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2022,Z2022⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u54 54) 62)⟩,⟨⟨(R u87 Z346 87),Z4922,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1254,Z6526,Z1254,Z1254⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7574 u54 54),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3517⟩,⟨⟨Z567,(R Z5117 u78 78),Z567,Z567⟩,⟨Z1494,(R Z6854 u30 30),Z1494,Z1494⟩,⟨(R u113 Z2518 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3741⟩,⟨⟨Z922,Z5346,Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7075,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2790 56),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5367,Z932,Z932⟩,⟨(R u38 Z1743 38),(R Z7117 u64 64),(R u38 Z1743 38),(R u38 Z1743 38)⟩,(R u87 Z2831 87)⟩,⟨⟨Z180,Z4745,Z180,Z180⟩,⟨Z1131,(R Z5990 u28 28),Z1131,Z1131⟩,⟨(R Z2044 u111 111),(R (R (R (R Z7366 u16 16) u30 30) u54 54) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z357,Z4931,Z357,Z357⟩,⟨Z1286,(R Z6558 u28 28),Z1286,Z1286⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7639 u54 54),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3525⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5138 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1506,(R Z6877 u64 64),Z1506,Z1506⟩,⟨(R u49 Z2530 49),(R (R Z7796 u30 30) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,Z5442,Z1002,Z1002⟩,⟨Z1833,(R Z7263 u30 30),Z1833,Z1833⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z221 65),Z4774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1178 87),Z6190,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2082,(R (R Z7390 u16 16) u80 80),Z2082,Z2082⟩,Z3325⟩,⟨⟨Z395,Z4980,Z395,Z395⟩,⟨Z1335,Z6622,Z1335,Z1335⟩,⟨(R u45 Z2311 45),Z7668,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3596⟩,⟨⟨(R u45 Z622 45),Z5195,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,(R (R (R Z6928 u16 16) u54 54) u80 80),Z1572,Z1572⟩,⟨(R u113 Z2602 113),(R Z7843 u54 54),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,Z5602,Z1035,Z1035⟩,⟨Z1874,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1874,Z1874⟩,(R Z2996 u124 124)⟩,⟨⟨Z276,Z4828,Z276,Z276⟩,⟨(R u87 Z1194 87),(R (R Z6273 u16 16) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2178 u46 46),Z7429,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3432⟩,⟨⟨Z471,Z5023,Z471,Z471⟩,⟨Z1353,(R (R Z6764 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u112 Z2475 112),(R Z7703 u30 30),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3658⟩,⟨⟨(R Z746 u16 16),Z5240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,(R Z6978 u54 54),Z1608,Z1608⟩,Z2670,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4586,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,Z5719,Z1093,Z1093⟩,⟨(R u38 Z1950 38),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u45 Z3119 45)⟩,⟨⟨Z330,Z4893,Z330,Z330⟩,⟨(R u87 Z1228 87),Z6370,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7502 u28 28),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3465⟩,⟨⟨Z512,(R Z5079 u78 78),Z512,Z512⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z6797 u30 30),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u113 Z2507 113),(R Z7774 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3712⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5302,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1662,(R (R Z7033 u54 54) u64 64),Z1662,Z1662⟩,(R u113 Z2719 113),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4149 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u23 23),Z5376,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,Z7161,Z1772,Z1772⟩,(R u56 Z2847 56)⟩,⟨⟨Z185,(R Z4753 u78 78),Z185,Z185⟩,⟨Z1139,(R Z6086 u54 54),Z1139,Z1139⟩,⟨Z2049,(R (R Z7371 u16 16) u80 80),Z2049,Z2049⟩,Z3244⟩,⟨⟨Z365,Z4941,Z365,Z365⟩,⟨(R Z1304 u91 91),(R Z6581 u30 30),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2270 107),(R (R Z7648 u28 28) u54 54),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3553⟩,⟨⟨Z599,(R Z5147 u78 78),Z599,Z599⟩,⟨Z1515,(R Z6892 u30 30),Z1515,Z1515⟩,⟨(R u113 Z2550 113),(R Z7808 u54 54),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z5466,Z1019,Z1019⟩,⟨Z1850,(R Z7292 u64 64),Z1850,Z1850⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u65 Z231 65),Z4783,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1182 87),Z6222,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2102,(R (R (R (R Z7394 u16 16) u54 54) u64 64) u80 80),Z2102,Z2102⟩,Z3351⟩,⟨⟨(R Z403 u80 80),Z4985,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1339,(R (R Z6698 u54 54) u64 64),Z1339,Z1339⟩,⟨(R u109 Z2317 109),Z7676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3616⟩,⟨⟨(R u109 Z659 109),Z5202,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1578 27),Z6939,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2614 113),(R (R Z7851 u54 54) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4513,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1040,Z5611,Z1040,Z1040⟩,⟨Z1882,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1882,Z1882⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R Z296 u102 102),Z4837,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1198 87),Z6294,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2201,(R (R Z7444 u28 28) u30 30),Z2201,Z2201⟩,Z3437⟩,⟨⟨Z488,(R Z5058 u78 78),Z488,Z488⟩,⟨Z1357,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1357,Z1357⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R (R Z7737 u28 28) u30 30) u54 54),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3674⟩,⟨⟨Z750,Z5259,Z750,Z750⟩,⟨(R u87 Z1618 87),(R Z7002 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R Z2678 u124 124),(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z158,Z4672,Z158,Z158⟩,⟨Z1101,Z5755,Z1101,Z1101⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u87 Z334 87),(R Z4908 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1233 87),(R Z6386 u54 54),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2230 107),Z7520,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3491⟩,⟨⟨(R u107 Z542 107),(R Z5091 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z6823,Z1466,Z1466⟩,⟨(R u113 Z2511 113),(R Z7782 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩,⟨⟨Z883,Z5320,Z883,Z883⟩,⟨(R Z1672 u80 80),(R (R (R Z7058 u16 16) u28 28) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4154 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5389,Z989,Z989⟩,⟨Z1781,(R (R (R Z7184 u16 16) u54 54) u80 80),Z1781,Z1781⟩,(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩,⟨⟨Z189,(R Z4759 u78 78),Z189,Z189⟩,⟨Z1143,(R Z6130 u28 28),Z1143,Z1143⟩,⟨(R u56 Z2055 56),(R (R Z7378 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z3262 u111 111)⟩,⟨⟨(R Z377 u16 16),Z4951,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,(R Z6590 u30 30),Z1315,Z1315⟩,⟨(R u107 Z2277 107),(R Z7654 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3566⟩,⟨⟨Z611,(R Z5156 u78 78),Z611,Z611⟩,⟨Z1546,(R (R Z6918 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u113 Z2554 113),(R Z7823 u54 54),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4288,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5475,Z1025,Z1025⟩,⟨Z1859,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1859,Z1859⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u65 Z239 65),Z4793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),(R (R Z6242 u16 16) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7399,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3373⟩,⟨⟨(R u65 Z434 65),Z5005,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z6716,Z1345,Z1345⟩,⟨(R u109 Z2325 109),(R Z7682 u54 54),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3632⟩,⟨⟨(R Z665 u78 78),Z5212,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1585 27),(R Z6950 u30 30),(R u27 Z1585 27),(R u27 Z1585 27)⟩,Z2628,Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4530,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1064 u23 23),Z5624,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1886,(R (R (R Z7334 u16 16) u30 30) u80 80),Z1886,Z1886⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨Z300,Z4858,Z300,Z300⟩,⟨(R u56 Z1214 56),Z6318,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2205,(R (R Z7457 u30 30) u54 54),Z2205,Z2205⟩,Z3454⟩,⟨⟨Z500,(R Z5064 u78 78),Z500,Z500⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R Z6777 u16 16) u80 80),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u49 Z2491 49),(R (R Z7755 u28 28) u54 54),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3680⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5268,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z7007 u30 30),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2694 49),Z3998⟩⟩,⟨⟨⟨Z164,(R Z4733 u78 78),Z164,Z164⟩,⟨Z1122,Z5796,Z1122,Z1122⟩,⟨Z2018,(R (R (R (R Z7358 u16 16) u28 28) u54 54) u80 80),Z2018,Z2018⟩,(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u87 Z342 87),(R Z4914 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1241,(R Z6494 u28 28),Z1241,Z1241⟩,⟨(R u107 Z2238 107),(R Z7537 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3500⟩,⟨⟨(R u107 Z556 107),(R Z5096 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1489 u30 30),(R Z6843 u28 28),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2515 113),(R (R Z7787 u30 30) u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩,⟨⟨Z906,Z5342,Z906,Z906⟩,⟨(R Z1676 u80 80),(R (R Z7065 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R (R Z2785 u102 102) u126 126),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z5432,Z995,Z995⟩,⟨Z1807,(R Z7239 u30 30),Z1807,Z1807⟩,(R u49 Z2902 49)⟩,⟨⟨Z193,Z4768,Z193,Z193⟩,⟨Z1147,Z6162,Z1147,Z1147⟩,⟨(R u38 Z2062 38),(R (R (R Z7384 u16 16) u54 54) u80 80),(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z3317⟩,⟨⟨Z383,Z4957,Z383,Z383⟩,⟨(R (R Z1329 u28 28) u30 30),Z6610,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u45 Z2307 45),(R Z7658 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3578⟩,⟨⟨Z615,(R Z5172 u78 78),Z615,Z615⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R Z6923 u16 16) u30 30) u80 80),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u113 Z2558 113),(R Z7837 u54 54),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z5498,Z1030,Z1030⟩,⟨Z1864,(R (R (R Z7303 u16 16) u54 54) u80 80),Z1864,Z1864⟩,Z2992⟩,⟨⟨(R u38 Z263 38),Z4804,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u87 Z1190 87),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2155,(R Z7414 u30 30),Z2155,Z2155⟩,Z3385⟩,⟨⟨Z455,Z5014,Z455,Z455⟩,⟨Z1349,(R (R Z6732 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7695 u28 28),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3652⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5221,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1601,(R Z6972 u28 28),Z1601,Z1601⟩,(R u60 (R u56 Z2646 56) 60),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4556,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1071 87),Z5708,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z7339 u16 16) u54 54) u80 80),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R Z321 u23 23),Z4867,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u56 Z1219 56),Z6342,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2212 43),Z7476,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3460⟩,⟨⟨(R Z507 u78 78),(R Z5073 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1451,Z6786,Z1451,Z1451⟩,⟨(R u49 Z2499 49),(R (R Z7764 u28 28) u54 54),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5278,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1652,(R Z7023 u54 54),Z1652,Z1652⟩,(R u113 Z2712 113),Z4024⟩⟩,⟨⟨⟨Z176,Z4740,Z176,Z176⟩,⟨Z1127,Z5923,Z1127,Z1127⟩,⟨Z2025,(R (R (R Z7362 u16 16) u30 30) u80 80),Z2025,Z2025⟩,(R (R u62 (R (R (R Z3184 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z348,Z4924,Z348,Z348⟩,⟨(R u27 Z1255 27),(R (R Z6534 u28 28) u30 30),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2242,(R (R Z7593 u28 28) u54 54),Z2242,Z2242⟩,Z3519⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5118 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1497,Z6856,Z1497,Z1497⟩,⟨(R u113 Z2519 113),(R (R Z7791 u30 30) u54 54),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩,⟨⟨Z924,Z5351,Z924,Z924⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7079,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u56 Z2793 56),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4145 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z5372,Z933,Z933⟩,⟨(R u38 Z1744 38),(R (R Z7128 u28 28) u30 30),(R u38 Z1744 38),(R u38 Z1744 38)⟩,(R u87 Z2833 87)⟩,⟨⟨Z181,Z4750,Z181,Z181⟩,⟨Z1134,(R Z5994 u30 30),Z1134,Z1134⟩,⟨(R Z2046 u111 111),(R (R (R Z7367 u16 16) u30 30) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z3237 u59 59)⟩,⟨⟨Z359,Z4936,Z359,Z359⟩,⟨Z1299,(R Z6562 u28 28),Z1299,Z1299⟩,⟨(R u43 Z2251 43),Z7641,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3528⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5139 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1507,(R (R Z6885 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u49 Z2531 49),Z7797,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4230,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5455,Z1005,Z1005⟩,⟨Z1837,(R (R Z7264 u30 30) u64 64),Z1837,Z1837⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z225 65),Z4775,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1179 87),(R Z6194 u28 28),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u112 Z2084 112),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3328⟩,⟨⟨Z398,Z4981,Z398,Z398⟩,⟨Z1336,(R Z6673 u54 54),Z1336,Z1336⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7669 u54 54),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3613⟩,⟨⟨(R u45 Z628 45),Z5197,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u27 Z1573 27),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2603 113),(R Z7844 u54 54),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4448,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,Z5607,Z1036,Z1036⟩,⟨Z1875,(R (R Z7315 u16 16) u80 80),Z1875,Z1875⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z285,Z4829,Z285,Z285⟩,⟨(R u87 Z1195 87),(R (R Z6274 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2197,(R Z7430 u54 54),Z2197,Z2197⟩,Z3433⟩,⟨⟨Z472,Z5028,Z472,Z472⟩,⟨Z1354,(R (R Z6765 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u112 Z2478 112),(R (R Z7704 u30 30) u64 64),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3660⟩,⟨⟨(R Z747 u16 16),Z5241,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),(R Z6981 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2675 u120 120) u124 124),Z3886⟩⟩,⟨⟨⟨Z139,Z4600,Z139,Z139⟩,⟨Z1095,Z5732,Z1095,Z1095⟩,⟨(R u38 Z1956 38),(R (R (R Z7349 u16 16) u54 54) u80 80),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u45 Z3121 45)⟩,⟨⟨Z331,(R Z4904 u78 78),Z331,Z331⟩,⟨(R u87 Z1229 87),Z6374,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2226 107),(R Z7503 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3467⟩,⟨⟨(R u43 Z519 43),(R Z5082 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1463 u91 91) u124 124),Z6801,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5316,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1664,(R Z7036 u64 64),Z1664,Z1664⟩,(R u113 Z2720 113),(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z968 87),Z5381,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1778 u102 102),(R (R (R Z7178 u16 16) u28 28) u80 80),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u56 Z2850 56)⟩,⟨⟨Z186,(R Z4755 u78 78),Z186,Z186⟩,⟨Z1140,Z6102,Z1140,Z1140⟩,⟨(R u38 Z2050 38),(R (R Z7372 u16 16) u80 80),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z3246⟩,⟨⟨Z366,Z4942,Z366,Z366⟩,⟨Z1305,(R Z6582 u30 30),Z1305,Z1305⟩,⟨(R u107 Z2272 107),(R Z7650 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3555⟩,⟨⟨Z605,(R Z5148 u78 78),Z605,Z605⟩,⟨Z1516,Z6895,Z1516,Z1516⟩,⟨(R u113 Z2551 113),(R Z7816 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4270,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1020,Z5467,Z1020,Z1020⟩,⟨Z1853,(R (R Z7293 u16 16) u80 80),Z1853,Z1853⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z232 65),Z4784,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1183 87),Z6226,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7395 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3352⟩,⟨⟨(R Z404 u80 80),Z4990,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1340,Z6702,Z1340,Z1340⟩,⟨(R u109 Z2322 109),(R Z7677 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3617⟩,⟨⟨(R u109 Z660 109),Z5207,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u27 Z1579 27),Z6941,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2616 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4514,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1041,Z5616,Z1041,Z1041⟩,⟨Z1883,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1883,Z1883⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4849,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1199 87),Z6306,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2202,(R Z7448 u28 28),Z2202,Z2202⟩,Z3439⟩,⟨⟨Z489,(R Z5060 u78 78),Z489,Z489⟩,⟨Z1358,(R (R Z6773 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (R Z7739 u28 28) u30 30),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3675⟩,⟨⟨Z762,Z5261,Z762,Z762⟩,⟨(R Z1621 u91 91),(R Z7003 u30 30),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R (R Z2679 u120 120) u124 124),(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z159,Z4689,Z159,Z159⟩,⟨Z1107,Z5760,Z1107,Z1107⟩,⟨(R (R (R u38 Z1968 38) u46 46) u54 54),(R (R (R Z7354 u16 16) u28 28) u80 80),(R (R (R u38 Z1968 38) u46 46) u54 54),(R (R (R u38 Z1968 38) u46 46) u54 54)⟩,(R u109 Z3150 109)⟩,⟨⟨Z335,(R Z4910 u78 78),Z335,Z335⟩,⟨(R u87 Z1235 87),Z6394,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2232 107),(R (R Z7522 u28 28) u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3495⟩,⟨⟨(R u107 Z545 107),(R Z5092 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,Z6824,Z1477,Z1477⟩,⟨(R u113 Z2512 113),(R (R Z7783 u30 30) u54 54),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩,⟨⟨Z894,Z5321,Z894,Z894⟩,⟨Z1673,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1673,Z1673⟩,(R (R Z2782 u120 120) u126 126),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z5397,Z990,Z990⟩,⟨(R Z1782 u102 102),(R (R Z7186 u16 16) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩,⟨⟨Z190,(R Z4761 u78 78),Z190,Z190⟩,⟨Z1144,(R Z6134 u30 30),Z1144,Z1144⟩,⟨Z2056,(R (R (R Z7379 u16 16) u54 54) u80 80),Z2056,Z2056⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z378 u16 16),Z4953,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1316,(R Z6594 u30 30),Z1316,Z1316⟩,⟨(R u45 Z2303 45),(R Z7655 u30 30),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3569⟩,⟨⟨(R Z612 u80 80),(R Z5158 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1547,(R (R Z6919 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u113 Z2555 113),(R Z7826 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1026,Z5480,Z1026,Z1026⟩,⟨Z1861,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1861,Z1861⟩,(R u60 Z2962 60)⟩,⟨⟨Z247,Z4800,Z247,Z247⟩,⟨(R u87 Z1187 87),(R (R Z6246 u16 16) u80 80),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7401 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3375⟩,⟨⟨(R u65 Z437 65),Z5006,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1346,Z6719,Z1346,Z1346⟩,⟨(R u109 Z2326 109),(R Z7686 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3635⟩,⟨⟨Z676,Z5213,Z676,Z676⟩,⟨Z1588,(R Z6955 u54 54),Z1588,Z1588⟩,(R u60 (R u56 Z2633 56) 60),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4532,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1065 u23 23),Z5632,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R (R Z7335 u16 16) u80 80),Z1887,Z1887⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z309,Z4859,Z309,Z309⟩,⟨Z1215,Z6330,Z1215,Z1215⟩,⟨Z2206,(R Z7459 u30 30),Z2206,Z2206⟩,Z3455⟩,⟨⟨Z501,(R Z5066 u78 78),Z501,Z501⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z6779,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u49 Z2492 49),(R (R Z7759 u28 28) u54 54),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3682⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5270,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7008 u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2699 49),Z4006⟩⟩,⟨⟨⟨Z172,Z4734,Z172,Z172⟩,⟨Z1124,Z5806,Z1124,Z1124⟩,⟨Z2020,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2020,Z2020⟩,(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z4915 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1244,(R Z6498 u30 30),Z1244,Z1244⟩,⟨(R u107 Z2239 107),Z7555,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3501⟩,⟨⟨(R Z559 u91 91),(R Z5101 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1490 u30 30),(R (R Z6844 u28 28) u54 54),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2516 113),(R Z7788 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3737⟩,⟨⟨Z908,Z5343,Z908,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7066 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4167 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z5433,Z996,Z996⟩,⟨(R u107 Z1815 107),(R (R Z7248 u28 28) u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2916 u59 59)⟩,⟨⟨(R u1 Z195 1),Z4769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1175 87),(R Z6166 u64 64),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u56 (R u38 Z2065 38) 56),(R (R Z7385 u16 16) u80 80),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,Z3321⟩,⟨⟨Z386,Z4959,Z386,Z386⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6613 u54 54),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2308 45),(R (R Z7659 u30 30) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3579⟩,⟨⟨(R Z616 u80 80),(R Z5177 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z6925 u16 16) u80 80),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2579 49),(R Z7838 u54 54),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4430,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z5598,Z1031,Z1031⟩,⟨Z1867,(R (R Z7304 u16 16) u80 80),Z1867,Z1867⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u38 Z265 38),Z4806,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u87 Z1191 87),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,(R Z7419 u54 54),Z2175,Z2175⟩,Z3394⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1350,Z6733,Z1350,Z1350⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7697 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3653⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z5236,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1602,(R Z6973 u30 30),Z1602,Z1602⟩,(R u56 Z2647 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1072 87),Z5710,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z7341 u16 16) u80 80),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R Z323 u23 23),Z4870,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u56 Z1220 56),Z6358,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2214 43),Z7477,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3462⟩,⟨⟨(R Z508 u78 78),(R Z5075 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1453,Z6788,Z1453,Z1453⟩,⟨(R u49 Z2500 49),(R (R Z7768 u28 28) u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5279,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1655,(R Z7026 u64 64),Z1655,Z1655⟩,(R u113 Z2713 113),Z4025⟩⟩,⟨⟨⟨Z177,Z4741,Z177,Z177⟩,⟨Z1128,Z5943,Z1128,Z1128⟩,⟨Z2032,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2032,Z2032⟩,Z3211⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨(R u27 Z1257 27),(R Z6538 u28 28),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u43 Z2244 43),(R (R Z7601 u30 30) u54 54),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3521⟩,⟨⟨(R Z587 u16 16),(R Z5120 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1500,Z6857,Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R (R Z7792 u30 30) u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨Z926,Z5363,Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7086 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 Z2795 56),(R Z4126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4146 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5373,Z934,Z934⟩,⟨Z1755,(R (R Z7133 u28 28) u54 54),Z1755,Z1755⟩,(R Z2834 u120 120)⟩,⟨⟨Z182,(R Z4751 u78 78),Z182,Z182⟩,⟨Z1136,(R Z6014 u54 54),Z1136,Z1136⟩,⟨(R Z2047 u111 111),(R (R (R Z7368 u16 16) u30 30) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3238⟩,⟨⟨Z360,Z4937,Z360,Z360⟩,⟨(R Z1301 u91 91),(R Z6570 u30 30),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7643 u28 28) u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3531⟩,⟨⟨Z593,(R Z5141 u78 78),Z593,Z593⟩,⟨Z1513,Z6886,Z1513,Z1513⟩,⟨(R u49 Z2532 49),Z7798,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,Z5458,Z1008,Z1008⟩,⟨Z1841,(R Z7271 u64 64),Z1841,Z1841⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z226 65),Z4777,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1180 87),(R Z6198 u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u112 Z2093 112),(R (R (R Z7392 u16 16) u54 54) u80 80),(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3337⟩,⟨⟨(R Z400 u80 80),Z4982,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1337,Z6678,Z1337,Z1337⟩,⟨(R u109 Z2315 109),Z7673,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨(R u45 Z634 45),Z5198,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,Z6932,Z1575,Z1575⟩,⟨(R u113 Z2604 113),(R (R Z7845 u54 54) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3866⟩⟩,⟨⟨⟨Z87,Z4466,Z87,Z87⟩,⟨Z1037,Z5608,Z1037,Z1037⟩,⟨Z1876,(R (R (R Z7316 u16 16) u54 54) u80 80),Z1876,Z1876⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z294 u78 78),Z4831,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1196 87),(R (R (R Z6278 u16 16) u54 54) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2199,(R Z7435 u30 30),Z2199,Z2199⟩,Z3434⟩,⟨⟨Z475,Z5046,Z475,Z475⟩,⟨Z1355,(R (R Z6767 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R Z7733 u28 28) u30 30),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3671⟩,⟨⟨(R Z748 u16 16),Z5246,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),(R (R Z6992 u28 28) u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R (R Z2676 u120 120) u124 124),Z3974⟩⟩,⟨⟨⟨Z141,Z4620,Z141,Z141⟩,⟨Z1096,Z5742,Z1096,Z1096⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R Z7351 u16 16) u80 80),(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u87 Z332 87),(R Z4905 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1230 87),Z6378,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2228 107),Z7507,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3488⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5087 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6820 u30 30),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2509 113),(R Z7780 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5317,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1666,(R (R Z7053 u16 16) u80 80),Z1666,Z1666⟩,(R u113 Z2725 113),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4151 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z969 87),Z5383,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1779 u102 102),(R (R (R Z7179 u16 16) u30 30) u80 80),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u56 Z2859 56)⟩,⟨⟨Z187,(R Z4757 u78 78),Z187,Z187⟩,⟨Z1141,Z6110,Z1141,Z1141⟩,⟨(R u56 (R u38 Z2052 38) 56),(R (R (R Z7373 u16 16) u54 54) u80 80),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,(R Z3260 u111 111)⟩,⟨⟨Z369,Z4943,Z369,Z369⟩,⟨(R Z1306 u91 91),(R Z6583 u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7652 u30 30),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3557⟩,⟨⟨Z606,(R Z5150 u78 78),Z606,Z606⟩,⟨Z1517,(R Z6900 u64 64),Z1517,Z1517⟩,⟨(R u113 Z2552 113),(R Z7817 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5472,Z1023,Z1023⟩,⟨Z1856,(R (R Z7294 u16 16) u80 80),Z1856,Z1856⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R u65 Z233 65),Z4788,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1184 87),(R (R Z6234 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3353⟩,⟨⟨(R Z405 u80 80),Z5002,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,Z6713,Z1343,Z1343⟩,⟨(R u109 Z2323 109),(R Z7678 u54 54),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3619⟩,⟨⟨(R u109 Z663 109),Z5209,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,(R Z6942 u54 54),Z1582,Z1582⟩,(R u113 Z2617 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4516,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z5618,Z1042,Z1042⟩,⟨Z1884,(R (R Z7327 u16 16) u80 80),Z1884,Z1884⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4852,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1200 87),(R Z6310 u28 28),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2203,(R (R Z7449 u28 28) u54 54),Z2203,Z2203⟩,Z3451⟩,⟨⟨Z495,(R Z5062 u78 78),Z495,Z495⟩,⟨Z1359,(R (R Z6774 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (R Z7744 u28 28) u54 54),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3677⟩,⟨⟨Z764,Z5262,Z764,Z764⟩,⟨Z1625,(R (R Z7005 u30 30) u54 54),Z1625,Z1625⟩,(R (R Z2680 u120 120) u124 124),Z3990⟩⟩,⟨⟨⟨Z160,Z4691,Z160,Z160⟩,⟨(R (R Z1119 u30 30) u54 54),Z5768,(R (R Z1119 u30 30) u54 54),(R (R Z1119 u30 30) u54 54)⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u87 Z336 87),(R Z4911 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1238,(R Z6398 u64 64),Z1238,Z1238⟩,⟨(R u107 Z2233 107),(R Z7526 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3496⟩,⟨⟨(R u107 Z547 107),(R Z5093 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1483,(R Z6828 u64 64),Z1483,Z1483⟩,⟨(R u113 Z2513 113),(R Z7785 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3722⟩,⟨⟨Z904,Z5326,Z904,Z904⟩,⟨(R Z1674 u80 80),(R (R Z7062 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R (R Z2783 u102 102) u120 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4164 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z5402,Z992,Z992⟩,⟨Z1784,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1784,Z1784⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z191,(R Z4762 u78 78),Z191,Z191⟩,⟨Z1145,Z6138,Z1145,Z1145⟩,⟨(R u56 Z2059 56),(R (R Z7381 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u112 Z3300 112)⟩,⟨⟨(R Z379 u16 16),Z4955,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1317,(R (R Z6597 u30 30) u64 64),Z1317,Z1317⟩,⟨(R u45 Z2304 45),(R (R Z7656 u30 30) u54 54),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3572⟩,⟨⟨(R Z613 u80 80),(R Z5159 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1550,(R (R Z6920 u16 16) u80 80),Z1550,Z1550⟩,⟨(R u113 Z2556 113),(R Z7833 u54 54),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5488,Z1028,Z1028⟩,⟨Z1862,(R (R Z7300 u16 16) u80 80),Z1862,Z1862⟩,(R u62 Z2965 62)⟩,⟨⟨Z261,Z4802,Z261,Z261⟩,⟨(R u87 Z1188 87),(R (R Z6249 u16 16) u80 80),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7402 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3378⟩,⟨⟨(R u65 Z440 65),Z5011,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z6724,Z1347,Z1347⟩,⟨(R u109 Z2327 109),(R Z7687 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3641⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5215,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u27 Z1591 27),(R Z6962 u30 30),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u60 (R u56 Z2639 56) 60),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4552,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1067,Z5637,Z1067,Z1067⟩,⟨Z1888,(R (R Z7337 u16 16) u80 80),Z1888,Z1888⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z315,Z4861,Z315,Z315⟩,⟨(R u56 Z1216 56),(R Z6334 u54 54),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2210 43),(R (R Z7460 u30 30) u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3456⟩,⟨⟨Z505,(R Z5067 u78 78),Z505,Z505⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z6781,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u49 Z2493 49),(R Z7761 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3683⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5271,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7012 u54 54),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2700 49),Z4010⟩⟩,⟨⟨⟨Z173,Z4736,Z173,Z173⟩,⟨Z1125,Z5842,Z1125,Z1125⟩,⟨Z2021,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2021,Z2021⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u87 Z345 87),(R Z4920 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1253 u120 120),Z6522,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2240 107),(R Z7569 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3506⟩,⟨⟨Z565,(R Z5116 u78 78),Z565,Z565⟩,⟨(R Z1491 u30 30),(R Z6851 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2517 113),(R Z7789 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩,⟨⟨Z920,Z5345,Z920,Z920⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7068,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2787,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4168 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z5436,Z999,Z999⟩,⟨(R u107 Z1819 107),(R Z7255 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z200 1),Z4771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1176 87),Z6174,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u56 Z2068 56),(R (R Z7386 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3322⟩,⟨⟨Z391,Z4960,Z391,Z391⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z6614 u54 54),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2309 45),(R Z7663 u54 54),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3589⟩,⟨⟨(R Z617 u80 80),(R Z5182 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z6926 u16 16) u80 80),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2588 49),(R (R Z7839 u54 54) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z5599,Z1032,Z1032⟩,⟨Z1870,(R (R Z7305 u16 16) u80 80),Z1870,Z1870⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u38 Z267 38),Z4807,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u87 Z1192 87),(R (R Z6261 u16 16) u80 80),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2176 u46 46),(R Z7424 u28 28),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3395⟩,⟨⟨Z460,Z5020,Z460,Z460⟩,⟨Z1351,Z6736,Z1351,Z1351⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7700 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3654⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z5237,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u87 Z1606 87),Z6976,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u60 Z2648 60),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z5711,Z1076,Z1076⟩,⟨(R u109 Z1931 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z328,Z4883,Z328,Z328⟩,⟨(R u56 Z1221 56),(R Z6362 u28 28),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2216 43),(R Z7479 u54 54),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3463⟩,⟨⟨(R Z510 u78 78),(R Z5077 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1456,Z6790,Z1456,Z1456⟩,⟨(R u49 Z2505 49),(R Z7770 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5284,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,(R Z7031 u54 54),Z1658,Z1658⟩,(R u113 Z2714 113),Z4027⟩⟩,⟨⟨⟨Z178,Z4742,Z178,Z178⟩,⟨Z1129,Z5957,Z1129,Z1129⟩,⟨Z2038,(R (R (R Z7364 u16 16) u30 30) u80 80),Z2038,Z2038⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z354,Z4927,Z354,Z354⟩,⟨(R u27 Z1258 27),(R Z6550 u28 28),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7604 u30 30) u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3522⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5121 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1501,Z6858,Z1501,Z1501⟩,⟨(R u49 Z2524 49),(R Z7794 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩,⟨⟨Z927,Z5364,Z927,Z927⟩,⟨Z1731,(R Z7109 u30 30),Z1731,Z1731⟩,(R u87 Z2828 87),(R Z4130 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26101 ok26101)
