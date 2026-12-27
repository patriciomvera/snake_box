import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 140750106263600) (lf 57349)) (node (lf 8560118009301034107016) (lf 7527091320773662916632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 1008906378532044854) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282128667113555558440) (lf 7010528438015769264142) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900803497552822404) (lf 1080971123154092056) (lf 1071984267280367720) (lf 900803497552822404)) (node (lf 91882494649641645491191848) (lf 918821190502826014) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843418185) (lf 8855365002464456196160) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 101166076067876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 123158389325870) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558569) (lf 1008898681950552104) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 14161412144) (lf 2023647) (lf 2023647)) (node (lf 17248886969) (lf 129755123646526) (lf 17248886969) (lf 17248886969))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 8855301941074556616748) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 140753059438696) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 6789194543922755797030) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3375473) (lf 8781713125362212110384) (lf 1335443)) (node (lf 103915460059301) (lf 7822284261949826400280) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 8855355989767643299894) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 97866467393556) (lf 7449960491) (lf 7449960491))) (node (node (lf 1417349) (lf 1008913529518686238) (lf 9003083079038570184784) (lf 1417349)) (node (lf 1089971177395601554) (lf 918821190502924318) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 8265096218100487585864) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 130853024677926) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028832560971784) (lf 100066497904694) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495894168) (lf 7600923341861002149928) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368537) (lf 15839518828) (lf 14564368537) (lf 14564368537)) (node (lf 208915397509228) (lf 17181802604) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 100616656707719) (lf 131954482593904) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 954857687458938924) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 17180983304) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 1062952877293404198) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 9002866889763781591090) (lf 13221666949)) (node (lf 26941189349391) (lf 927825094578389016) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832738501) (lf 918844280247222330) (lf 14832738501) (lf 14832738501)) (node (lf 7315693645) (lf 8707601874500905631764) (lf 7315693645) (lf 7315693645))) (node (node (lf 113260302033030) (lf 927848736896958504) (lf 113260302033030) (lf 113260302033030)) (node (lf 34638441930803) (lf 8855337962174994251806) (lf 34638441930803) (lf 34638441930803)) (node (lf 48933972254741) (lf 8855392031758801862734) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 107763951239216) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302683) (lf 131948912001059) (lf 1302683) (lf 1302683)) (node (lf 69823350956087) (lf 954855488435683368) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 140752454975524) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 7010555471708161441828) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999399) (lf 6715371531134182948888) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 123151745237038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 7674638242969750470664) (lf 7047258149) (lf 7047258149)) (node (lf 3424585) (lf 846777896424374314) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 83567380381720) (lf 1153055657374416952) (lf 13356032135)) (node (lf 35737416622125) (lf 8264898036627138740254) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 1080987063388209210) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 1153019371074240532) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 774711498777133096) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 140752454746120) (lf 680007) (lf 680007)) (node (lf 8523800631) (lf 107764488110136) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12886466742) (lf 7527091331768779194412) (lf 12886466742) (lf 12886466742)) (node (lf 761941) (lf 1004407182856798264) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 855787294299766820) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824393) (lf 7822194189957278826520) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 112158642372654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 1153049057083326472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424597) (lf 846774598292095024) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 8707718983484380266544) (lf 1106053)) (node (lf 94569476931722) (lf 819738703521300504) (lf 94569476931722) (lf 94569476931722)) (node (lf 7969930299079227113608) (lf 7527136373262611120182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 855787292823371790) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294652502148) (lf 89620801241118) (lf 140753461805166) (lf 900812294652502148)) (node (lf 132504104607913) (lf 86869874688030) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965261) (lf 954868682575216704) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 114360215797796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 100066497347638) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 7084369471799921393704) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 14161477688) (lf 2023575) (lf 2023575)) (node (lf 1153056760913526968) (lf 114362363281476) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 125905692598437) (lf 1008919579315667022) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 7822320301741961707564) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348688) (lf 81372987424776) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522863) (lf 1153018272770555942) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1153055656837546032) (lf 2483101701)) (node (lf 103915728511141) (lf 7527172385566955733016) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 8855392018564662329398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 107762072190996) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 107212987940894) (lf 1153052362329145452) (lf 1171471)) (node (lf 3825623061) (lf 1080950779504181278) (lf 3825623061) (lf 3825623061)) (node (lf 1080978823360118984) (lf 1080973870188331080) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347177) (lf 97867943788586) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 109962102112314) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909034) (lf 864783495888109608) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777865) (lf 1004393987374891044) (lf 1777865) (lf 1777865)) (node (lf 208914994790492) (lf 846768000416923684) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1035920284480454790) (lf 6715326495137909162008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55530505183301) (lf 100059450884142) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 846766899026231304) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 8560226090190170095654) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1153055656971763762) (lf 1543577607)) (node (lf 61026184060967) (lf 8855446045267516456984) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1080973869248479290) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 6789167512429386874900) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5436219407) (lf 107213659029544) (lf 5436219407) (lf 5436219407)) (node (lf 93694038668630720082395158) (lf 8265060166213724373022) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 8855446078252865290324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 130853695766576) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 10939777082) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 819749693805674540) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056415) (lf 1004417077522071594) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 6789203550022498926628) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 7527028270378879615000) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 918839882200645678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 846777894142672904) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 855787294702420010) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899151881) (lf 89620398686232) (lf 1071961177536184382) (lf 4899151881)) (node (lf 62125695688745) (lf 774706001218994206) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7600959383852160712768) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 1153022669609173012) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268876947) (lf 107214597963822) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 7600833269868454576168) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 1004417075643023374) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 130854232637496) (lf 16577880247) (lf 16577880247))) (node (node (lf 999886538786652302) (lf 954873085252239432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819284126) (lf 8855256905078282829868) (lf 12819284126) (lf 12819284126)) (node (lf 1843421) (lf 116011228954686) (lf 1843421) (lf 1843421)) (node (lf 3440927) (lf 1071960076413943844) (lf 3440927) (lf 3440927))) (node (node (lf 97318121808009) (lf 819738698689396760) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 113258154016814) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 93468018163726) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 846777896827027504) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 8560226095687728234544) (lf 1597573)) (node (lf 128654337392778) (lf 927825091356999704) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262142083443753096) (lf 8855301946572114755638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 8781505941087655018510) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1400971) (lf 89620801339422) (lf 8707800055974254477374) (lf 1400971)) (node (lf 131954281685164) (lf 7527091324072197799966) (lf 131954281685164) (lf 131954281685164)) (node (lf 7584096337) (lf 7600977402648716738632) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 134151425392676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 900827140072210486) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 8855256902879259574312) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 14161526846) (lf 5973385289) (lf 5973385289)) (node (lf 1153055660596461752) (lf 130855843250256) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602264933595545776) (lf 7600977387255553949740) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976714764496) (lf 96766150443016) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522869) (lf 8560118003799113007142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122437) (lf 3219847) (lf 9002839868166017318962) (lf 1122437)) (node (lf 15906250925) (lf 900803496814116888) (lf 15906250925) (lf 15906250925)) (node (lf 12249124504285601153092) (lf 1080963974583681078) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846250155) (lf 134150351650836) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 819747502097350696) (lf 5301985295) (lf 5301985295)) (node (lf 7852154901) (lf 7600923336363444011038) (lf 7852154901) (lf 7852154901)) (node (lf 696403) (lf 927853681880711244) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 127554758180906) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972878684850667668) (lf 113254932701242) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12886450348) (lf 900812292907139112) (lf 12886450348) (lf 12886450348)) (node (lf 1007709) (lf 116011094540324) (lf 1007709) (lf 1007709)) (node (lf 14093884494345342271550) (lf 6494019616045590200356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663461) (lf 7526983234382605828120) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 1008906378532012078) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 6789149491433807593480) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 6789194546121779052586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 107214597963811) (lf 1071960077756121144) (lf 9597689991)) (node (lf 61026049810471) (lf 756691601904173086) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 1080976068271767610) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 6789194534027151147028) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 149538950479886) (lf 94568939208748) (lf 149538950479886) (lf 149538950479886)) (node (lf 93696104730988573316399126) (lf 8265096195010743402526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 14161084424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958549) (lf 12617924658) (lf 958549) (lf 958549))) (node (node (lf 1548437) (lf 918839888039215168) (lf 1548437) (lf 1548437)) (node (lf 69823216705583) (lf 927836086473179180) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728667) (lf 122608164405296) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 9002812838871671652388) (lf 3457297) (lf 3457297))) (node (node (lf 31339370061833) (lf 8855193843688383250456) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503843527) (lf 1080969471201902638) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 882808890184990728) (lf 15638241477) (lf 15638241477)) (node (lf 3359055) (lf 1071960076816597034) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92919001325703) (lf 900827138058944536) (lf 1044942878306795588) (lf 92919001325703)) (node (lf 3288703017) (lf 7822194193255813709854) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 900825487046672448) (lf 5436465229) (lf 5436465229)) (node (lf 131957436268774) (lf 1153025968144105492) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108257235077) (lf 107215269134382) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 774711503340535848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 1004417076045676564) (lf 1777875) (lf 1777875)) (node (lf 17249001705) (lf 13154877508) (lf 17249001705) (lf 17249001705))) (node (node (lf 8191210140077751713934) (lf 1080973869248479299) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 1008900880973905964) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826911) (lf 140751649882174) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 8560226089090658467876) (lf 3178789) (lf 3178789))) (node (node (lf 128104447385737) (lf 918817891967942680) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1080987063388209198) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 104463134605326) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 1153022671488221232) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 8707908134668730171440) (lf 1597575)) (node (lf 59926403964965) (lf 83571339903000) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 8855337975369133785142) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 90169885884436) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476885643) (lf 918841536971112478) (lf 8781695128555888640080) (lf 11476885643)) (node (lf 3959873587) (lf 8855256897381701435422) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 7822347338732888768584) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 101166210285606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573011789929414664) (lf 1008906383028650038) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288604825) (lf 954855485616898088) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 14966980688) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 134155988795496) (lf 8523833403) (lf 8523833403))) (node (node (lf 88858040197222780681601030) (lf 116561319805012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 114358336749576) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 855787294433984550) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3441021) (lf 1062952878098710578) (lf 1220741)) (node (lf 15906349229) (lf 8855355973274968883224) (lf 15906349229) (lf 15906349229)) (node (lf 15906480331) (lf 954868679756480570) (lf 15906480331) (lf 15906480331)) (node (lf 62129722662989) (lf 6567779561946705330196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 86871016292486) (lf 864783498371137576) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852040213) (lf 864777998329970718) (lf 7852040213) (lf 7852040213)) (node (lf 1728707) (lf 8855446073854818779212) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 97868346441776) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 123151745237027) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 918826691416653864) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 1044951123033391140) (lf 614427) (lf 614427)) (node (lf 17248821441) (lf 9002776810074652622884) (lf 17248821441) (lf 17248821441))) (node (node (lf 31339370061863) (lf 8855148807692109463576) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 109955995090990) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 846770197561163784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 6789203553321033809962) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 711652308504789016) (lf 8707800052675719594040) (lf 10134610055)) (node (lf 61026049777679) (lf 7379454321087469649950) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 113258154016826) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 6789203541226405904404) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 927848737165393964) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 1008893186406088734) (lf 135802102669491) (lf 135802102669491)) (node (lf 729171) (lf 1004399483054063624) (lf 729171) (lf 729171)) (node (lf 2023543) (lf 134152364916786) (lf 2023543) (lf 2023543))) (node (node (lf 120958896783508) (lf 954870336271843392) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216672799) (lf 94566456082476) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1044957720908464176) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 8560118002699601379364) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824421) (lf 774702702684110872) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 109959619084334) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 140750105935880) (lf 15906676901) (lf 15906676901)) (node (lf 3490127) (lf 9003074050948594499626) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110511187370117) (lf 954870333587488792) (lf 1062963873886077008) (lf 110511187370117)) (node (lf 4362477609) (lf 819741997224280094) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192783) (lf 8855355995265201438784) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877774) (lf 91270471270436) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080579607) (lf 116561319460910) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 900812289283047464) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 11006631972) (lf 1728711) (lf 1728711)) (node (lf 17248985273) (lf 15973449838) (lf 17248985273) (lf 17248985273))) (node (node (lf 1351843) (lf 927853686511222860) (lf 1351843) (lf 1351843)) (node (lf 175926222979120) (lf 7527136367765052981292) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 1071979320820219984) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 1153055656032239652) (lf 3211559) (lf 3211559))) (node (node (lf 8560118009301034123428) (lf 1080947480969199640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 900819985864540214) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 846766899428884494) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 1044938479454978096) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 7231979457584931782704) (lf 90117)) (node (lf 32438747504683) (lf 7822239225953552613400) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 1080963973643714614) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960348811304) (lf 846773496498749454) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 900812293645844612) (lf 89620399243288) (lf 140753059151976) (lf 900812293645844612)) (node (lf 106114751766697) (lf 954849988058660894) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448841) (lf 927847084810944576) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 12617809956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893319) (lf 131954482479150) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 1080956277062221864) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 14966718512) (lf 1826967) (lf 1826967)) (node (lf 17248755897) (lf 130854635290686) (lf 17248755897) (lf 17248755897))) (node (node (lf 3020234789) (lf 1080976073842098252) (lf 3020234789) (lf 3020234789)) (node (lf 141300197744825) (lf 864785694911365164) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 1071986467847127148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 846773498109362214) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3408241) (lf 9003074054247129382960) (lf 1597587)) (node (lf 11611234469) (lf 8265006119719660945432) (lf 11611234469) (lf 11611234469)) (node (lf 59928551710789) (lf 918834387998048310) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 101165002326036) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679493) (lf 1080953531370700830) (lf 8781713156148537688168) (lf 1679493)) (node (lf 133052920774802) (lf 927828389891883038) (lf 133052920774802) (lf 133052920774802)) (node (lf 132506252353741) (lf 954873080621727816) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363537) (lf 134151559610406) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122774184073) (lf 107214598553654) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115755) (lf 7822284270745919422504) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 16376389748) (lf 15101272265) (lf 15101272265)) (node (lf 208915397509212) (lf 17181868148) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 127005875298439) (lf 6198817661073102192664) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 8855446056262632734764) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1071960076548161574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 1153025970157371442) (lf 13221798021)) (node (lf 61026184060971) (lf 8265096191712208519192) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480325) (lf 927851479636181050) (lf 15906480325) (lf 15906480325)) (node (lf 7315693613) (lf 9002749779680795328532) (lf 7315693613) (lf 7315693613))) (node (node (lf 927828394254614662) (lf 1008898686447255592) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772796967) (lf 900806795349000222) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8855446074954330406990) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 114361021104176) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269907) (lf 131952334995514) (lf 1269907) (lf 1269907)) (node (lf 35738356146207) (lf 8855446054063609479208) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 1004399485067329574) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 8560081973902582349860) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 756688304174596120) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 131948912001070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 8560081958509419560968) (lf 7852630117) (lf 7852630117)) (node (lf 3457353) (lf 8707691958588081111082) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7305658333200028598407) (lf 107212584632344) (lf 882809993186279486) (lf 7305658333200028598407)) (node (lf 3288719405) (lf 756691607272882206) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 123153758814266) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324271) (lf 846777894947979284) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 94568939765804) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7084324435803647606824) (lf 135802102669479) (lf 135802102669479)) (node (lf 974931) (lf 14966439950) (lf 974931) (lf 974931)) (node (lf 2023667) (lf 114361557975096) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777367054) (lf 105564056043584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565935550622) (lf 7600878308063751618604) (lf 105565935550622) (lf 105565935550622)) (node (lf 761933) (lf 1004417078461595704) (lf 761933) (lf 761933)) (node (lf 3522841) (lf 936852087592583204) (lf 3522841) (lf 3522841))) (node (node (lf 101716168335497) (lf 8264916047727113371672) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 954876376337989678) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1153052355618258952) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 7010564485504485965872) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 8781505959779352690736) (lf 1138821)) (node (lf 128654404575394) (lf 864774695634288664) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560226109437932765320) (lf 7600923349557583544374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 1062952875682791438) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 107212987285534) (lf 140753864458356) (lf 2885804043)) (node (lf 105564995944616) (lf 819741997492781086) (lf 105564995944616) (lf 105564995944616)) (node (lf 62128917192777) (lf 8855446067257749012544) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 127554355527716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 107214597996598) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 7527091329569755938856) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 14966784056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153056760913395896) (lf 134153572876356) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 774711505958748292) (lf 1080977173353726030) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197728433) (lf 8265042159511796252716) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457315920) (lf 90169080578056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 846774597621006374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 846777896961245234) (lf 4630585349)) (node (lf 11879686309) (lf 7600959361861928157208) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458500) (lf 954863185017077814) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846282987) (lf 114359142055956) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301723147) (lf 774711505823563816) (lf 1153055660864077932) (lf 5301723147)) (node (lf 7852204083) (lf 86869874786334) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898670284) (lf 7822347340931912024140) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057856689) (lf 101166478721066) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428007061) (lf 109964249595962) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957909018) (lf 7527172394363048755240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564270233) (lf 950356289404665892) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529118) (lf 7674593222366639472676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 711652307900809240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 864791188308672558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 1153035864956862502) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 855787295641944120) (lf 2617319431)) (node (lf 61026184060943) (lf 1008889887871205400) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 109959619084346) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 8707628896098669903892) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436219401) (lf 107213926809644) (lf 5436219401) (lf 5436219401)) (node (lf 93696104730989123407855654) (lf 8855355976573503766558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 1008922873220038740) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 134152230699056) (lf 2007157) (lf 2007157))) (node (node (lf 1269909) (lf 13087260730) (lf 1269909) (lf 1269909)) (node (lf 34638576148511) (lf 94561892679724) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 950360688256548912) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 846774597486788644) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 7600815246673852039192) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 927847081589604398) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 8560117987306438590472) (lf 6778560549) (lf 6778560549)) (node (lf 3440973) (lf 936852087995236394) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899282953) (lf 107212584730648) (lf 1098982775300456510) (lf 4899282953)) (node (lf 4362477615) (lf 7084324430306089467934) (lf 4362477615) (lf 4362477615)) (node (lf 44535523156041) (lf 7822320312737077985344) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 855787293226024980) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408787) (lf 10939220014) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 7822194198753371848744) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 1004392886789505044) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 1008916278633300040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 819749698637578284) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 129756533588076) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 1098981674178215972) (lf 3473695) (lf 3473695))) (node (node (lf 128104984289445) (lf 83566776401944) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 1008922871206674478) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 96766553096206) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 7674674293757002055728) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 8707800048277673082928) (lf 1138823)) (node (lf 1417261) (lf 954846689523875864) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 864791192469504054) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 8707800029585975410702) (lf 16175145161) (lf 16175145161))) (node (node (lf 1663115) (lf 107212987383838) (lf 1153055657777070142) (lf 1663115)) (node (lf 131954281685160) (lf 7600878300367170224158) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858317001) (lf 8265060189303468556360) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488242360368) (lf 17181212708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301641) (lf 918841538581725238) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 819747499614322728) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385241) (lf 14966833214) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 17181573200) (lf 2056315) (lf 2056315))) (node (node (lf 1026915284114751620) (lf 1080980469741125716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151800) (lf 8265060173910305767468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 101164197019656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 8707691956389057855526) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 1153022671622438962) (lf 10000343173)) (node (lf 12684992677) (lf 7600977376260437671960) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285802504260) (lf 900825483422728250) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 17181081620) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863667727) (lf 878301994170105896) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825508373) (lf 7822284265248361283614) (lf 3825508373) (lf 3825508373)) (node (lf 942163) (lf 8265096220299510841420) (lf 942163) (lf 942163)) (node (lf 141303419314385) (lf 129753781469226) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7969822186296669536392) (lf 113262784528442) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 7600977385056530694184) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 122608164306980) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 6567806592340562624548) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174565) (lf 7600770210677578252312) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 1080963973643681838) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 846767998537875464) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 846773498377797674) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 123158389325859) (lf 1098981675520393272) (lf 10134560903)) (node (lf 34637770743823) (lf 6715371534432717832222) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 112158642372666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218401956012) (lf 8707655917696434176020) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1225023082331226120) (lf 107213926907948) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015777091763) (lf 8855392005370522796062) (lf 105015777091763) (lf 105015777091763)) (node (lf 8117540287063797563540) (lf 950349690455752712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 104465550524466) (lf 16443662549) (lf 16443662549))) (node (node (lf 1810581) (lf 918841539252813888) (lf 1810581) (lf 1810581)) (node (lf 69823216705567) (lf 954857684640055340) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 950367285326413872) (lf 1663131) (lf 1663131)) (node (lf 3490065) (lf 1153019372147982372) (lf 3490065) (lf 3490065))) (node (node (lf 57728186064937) (lf 756688308737998872) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 105561572507694) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 936852085713534984) (lf 15638241445) (lf 15638241445)) (node (lf 3408207) (lf 140750106214442) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110511187370119) (lf 918823944382414872) (lf 1071964476071067716) (lf 110511187370119)) (node (lf 4362477613) (lf 8264916051025648255006) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 7600977398250670227520) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 9002893894868871446548) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408773) (lf 109964249595950) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 819747494782418984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 1099000914557960212) (lf 1777863) (lf 1777863)) (node (lf 17249001657) (lf 13960183888) (lf 17249001657) (lf 17249001657))) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 1080958476085575724) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 140752455188542) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 1153049058962374692) (lf 3195173) (lf 3195173))) (node (node (lf 101716705222793) (lf 927825091356901400) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 123153758814254) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 114358739402766) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 855787295105073200) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 8781695110963702595632) (lf 1204363)) (node (lf 59926672416805) (lf 7379562404179991855128) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 7600977392753112088630) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 91269397528596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 927848736225869854) (lf 1153049061915164752) (lf 13624500363)) (node (lf 63225610002451) (lf 819742002056183838) (lf 63225610002451) (lf 63225610002451)) (node (lf 132505178595529) (lf 8265069196502723313736) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 12617826342) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988180) (lf 1008913531129298998) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526441) (lf 1008898681950650408) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 15570985064) (lf 15101272277) (lf 15101272277)) (node (lf 16846307562) (lf 17181769832) (lf 16846307562) (lf 16846307562))) (node (node (lf 88859811120685952419553314) (lf 1080987068958376032) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 8855364991469339918380) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 882808892198256678) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3473789) (lf 1071960077353467954) (lf 1351813)) (node (lf 8707709976289488486564) (lf 918817895323631640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 1008911876090232890) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 6789140490831622602772) (lf 7584194637) (lf 7584194637))) (node (node (lf 927828394254614662) (lf 878307491728326696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1387139474911428628) (lf 7527172388865490616350) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1990867) (lf 1008918475173527628) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 101166881374256) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080595987) (lf 123156241842234) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 8265069178910537269288) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 1044957720103157796) (lf 1007643) (lf 1007643)) (node (lf 141303419248833) (lf 6567833613938326896676) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 26940786663433) (lf 711652312464211992) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 112155286781998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 6789194527430081380360) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 846774597889441834) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 878288798956634136) (lf 8707908139066776682552) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 7527028273677414498334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1008922871206674490) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 846774596413046804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 954857689941966892) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1080950780444147742) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 1044951121154342920) (lf 729159) (lf 729159)) (node (lf 8523800691) (lf 17181327410) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 819749694074175532) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 1062965522348212272) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 8707691955289546227748) (lf 3408153) (lf 3408153))) (node (node (lf 101716168335525) (lf 7084324427007554584600) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 927853678659469358) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1153029265873731592) (lf 16443547845) (lf 16443547845)) (node (lf 3539279) (lf 1153051258388316202) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110512261111941) (lf 1008895936929988632) (lf 1071971073140834384) (lf 110512261111941)) (node (lf 62126769446953) (lf 86865311285278) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223439) (lf 918839885556187200) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 93469494558756) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 123151745138723) (lf 3691192343) (lf 3691192343)) (node (lf 4362543159) (lf 918826688060964904) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 14966620196) (lf 2023635) (lf 2023635)) (node (lf 16443580601) (lf 16376103028) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368227) (lf 954875282128011340) (lf 1368227) (lf 1368227)) (node (lf 106115691421881) (lf 7600923344060025405484) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843423) (lf 1062977069569114216) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 6567806593440074252326) (lf 3227943) (lf 3227943))) (node (node (lf 8560081976655523119240) (lf 83571339804696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 918834384642457654) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 846767998940528654) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 1062952877964492848) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 7674701315354766327856) (lf 90119)) (node (lf 25841543503883) (lf 8264961083723387158552) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107132035209) (lf 100064014319670) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960214593576) (lf 1153018271159943182) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454317793297612932) (lf 107212585287704) (lf 1071986466303623276) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 1008893184392413214) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 8265096213702441074752) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 104464611000356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282175639) (lf 10939777070) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 92367432826920) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 14966734898) (lf 2023623) (lf 2023623)) (node (lf 15638143161) (lf 134153170223166) (lf 15638143161) (lf 15638143161))) (node (node (lf 88255274378863047984037892) (lf 112163273293900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 7527172396562072010796) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 140753327874156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 8560081975002093977638) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 1153051258790969392) (lf 7158066364012550996100)) (node (lf 12684992683) (lf 8855301930079440338968) (lf 12684992683) (lf 12684992683)) (node (lf 59928820162629) (lf 8855364996966898057270) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 12617678868) (lf 16846266603) (lf 16846266603))) (node (node (lf 1679533) (lf 1080971123556745246) (lf 1153051262549065832) (lf 1679533)) (node (lf 1089971177395601554) (lf 954849988058759198) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353737) (lf 8855446071655795523656) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 17181229094) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715094462613) (lf 105564055535674) (lf 101715094462613) (lf 101715094462613)) (node (lf 32439015923739) (lf 8265006128515753967656) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843417) (lf 2097363) (lf 1843417) (lf 1843417)) (node (lf 208915397443676) (lf 6494001601647080685604) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 819747502366670982) (lf 6346391613663047041048) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 1008900882987483180) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 6493992579054663139336) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 140750106181670) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3408255) (lf 8781587025672157134898) (lf 1105927)) (node (lf 34637904994343) (lf 8855392002071987912728) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906611405) (lf 954873077803057210) (lf 15906611405) (lf 15906611405)) (node (lf 7315497005) (lf 1153011674492731412) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288457225) (lf 1008913530189774888) (lf 3288457225) (lf 3288457225)) (node (lf 34638441930775) (lf 7600977379558972555294) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632900) (lf 1008919574685155406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 127555160834096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 131948912074810) (lf 1269899) (lf 1269899)) (node (lf 69823350956079) (lf 1008898683964227624) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 1044957720237375526) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 9002803831672416895012) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061861) (lf 7084306412609045069848) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 8456192046) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9002803816279254106120) (lf 7315693637) (lf 7315693637)) (node (lf 3539273) (lf 9002839863767970807850) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1122313) (lf 819744752580083736) (lf 1044939579771912254) (lf 1122313)) (node (lf 35737416622121) (lf 774706000413687838) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297806) (lf 131949851967546) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 7674674278363839266836) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46730922074131) (lf 107213927465004) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841255) (lf 7379472340983537303592) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 950356287928270862) (lf 679959) (lf 679959)) (node (lf 2023655) (lf 127555697705016) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572064459407374) (lf 107215269642304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886466718) (lf 7822239236948668891180) (lf 12886466718) (lf 12886466718)) (node (lf 15101305045) (lf 1071979319209607224) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 1044938478649671716) (lf 3359007) (lf 3359007))) (node (node (lf 128104447402121) (lf 8855211858086892765208) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 1008919572671741998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 8707664940288851722288) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 7674728336952530599984) (lf 1204357)) (node (lf 1053936882281627786) (lf 900803493190123544) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 7822284278442500816950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 1071960074937548814) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171595) (lf 819744752982736926) (lf 7674728344649111994430) (lf 1171595)) (node (lf 1080969475564863656) (lf 7084369466302363254814) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510223433) (lf 1008911878103760960) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 129753378816036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282224791) (lf 864791194952532022) (lf 12282224791) (lf 12282224791)) (node (lf 35737953443865) (lf 7822239234749645635624) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 1728700) (lf 1777753) (lf 1777753)) (node (lf 1108019664322756792) (lf 17181474884) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1026915284316102818) (lf 113262784921678) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197695665) (lf 8855337969871575646252) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 91268592222216) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 7010564480006927826982) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 7010591508201761865778) (lf 4630683653)) (node (lf 12685025453) (lf 7822320290746845429784) (lf 12685025453) (lf 12685025453)) (node (lf 12249124497688531386436) (lf 8855446061760190873654) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 127553281785876) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 878296496611885096) (lf 3154370575) (lf 3154370575)) (node (lf 3422855189) (lf 7379562407478526738462) (lf 3422855189) (lf 3422855189)) (node (lf 1080987069898670280) (lf 8265069198701746569292) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347153) (lf 12617859114) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 828746454143238280) (lf 112163272884282) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751532957843482) (lf 7822320299542938452008) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777817) (lf 1004399484933111844) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902398014) (lf 8560036937906308562980) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1035927981061849222) (lf 7084261376612771282968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 918834384642424878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 1153049059096592422) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 936852088934760504) (lf 4764803079)) (node (lf 34637770743847) (lf 1080947481909264408) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 954875276826345530) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 9002776801278559600660) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149536802717704) (lf 819749701120606252) (lf 149536802717704) (lf 149536802717704)) (node (lf 93696104730989123407855638) (lf 918821193858514974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 1080980467258097748) (lf 119311307415701) (lf 119311307415701)) (node (lf 958579) (lf 17181311024) (lf 958579) (lf 958579))) (node (node (lf 12684845205) (lf 900825489529700416) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 864785690750468140) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 1004403883784994864) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 7674647265562168016932) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 7822176175558769311768) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 954868679756480558) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1153022668803866632) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 1044938479052324906) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926082057) (lf 864780748853870616) (lf 140750240579646) (lf 40134926082057)) (node (lf 62126769446959) (lf 7379472335485979164702) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 8265042170506912530496) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 1098981673104474132) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 13086703662) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 8264916056523206393896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 1004403881905946644) (lf 974871) (lf 974871)) (node (lf 17249001717) (lf 17181376568) (lf 17249001717) (lf 17249001717))) (node (node (lf 999903581552459918) (lf 1008916280780783688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356228145) (lf 864785690750566444) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 130856045215854) (lf 1810645) (lf 1810645)) (node (lf 3490079) (lf 140750106165284) (lf 3490079) (lf 3490079))) (node (node (lf 101716168319113) (lf 864774695634190360) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1080980466318344238) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 101164599672846) (lf 16577798375) (lf 16577798375)) (node (lf 3473751) (lf 8560118009296671146032) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 8781587024572645507120) (lf 1204359)) (node (lf 26941055131685) (lf 1008889885857628184) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 7527172402059630149686) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 8781587005880947834894) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 9002947964452679057476) (lf 11476787339)) (node (lf 1080969475564863656) (lf 7822239229252087496734) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573325) (lf 8855355999663247949896) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 93469628776486) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 864783491727310888) (lf 12416639145) (lf 12416639145)) (node (lf 6510288969) (lf 14161576004) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 129757942218856) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 918828890439909420) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 12617580552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408183) (lf 9002839861568947552294) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 855787295239290930) (lf 11074084997)) (node (lf 130304812884133) (lf 7822338305145354944536) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 918839882200645690) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 6272631656766815633428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955787) (lf 92369915953192) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204069) (lf 8265006123018195828766) (lf 7852204069) (lf 7852204069)) (node (lf 679955) (lf 8855392030659290234956) (lf 679955) (lf 679955)) (node (lf 141303419314353) (lf 134151828045866) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850667656) (lf 116559171977274) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244535) (lf 8265060171711282511912) (lf 35738356244535) (lf 35738356244535)) (node (lf 778267) (lf 950363985986175012) (lf 778267) (lf 778267)) (node (lf 17248952545) (lf 6789167521225479897124) (lf 17248952545) (lf 17248952545))) (node (node (lf 22542605918217) (lf 7822131139562495524888) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 100064014286894) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 9002803834970951778346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 711652306357305368) (lf 140750106329144) (lf 11208302727)) (node (lf 61026049810447) (lf 756691602709479454) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 954876376337989690) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1067481769849749676) (lf 9002803822876323872788) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 149538950479880) (lf 864785697394393132) (lf 149538950479880) (lf 149538950479880)) (node (lf 101717107957927) (lf 954849990877544478) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1004392885984198664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 107764085456946) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832607381) (lf 927848738507571264) (lf 14832607381) (lf 14832607381)) (node (lf 34638307647519) (lf 1008900880973807660) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 1004410480854859824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522833) (lf 846777896021721124) (lf 3522833) (lf 3522833))) (node (node (lf 57727649128457) (lf 774702701878804504) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 927851479636181038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1044938476770623496) (lf 16443613413) (lf 16443613413)) (node (lf 3440975) (lf 8781532978078582079530) (lf 3440975) (lf 3440975)))) (node (node (node (lf 110512261111943) (lf 918841536568459288) (lf 140750643232836) (lf 110512261111943)) (node (lf 62126769446957) (lf 8855211861385427648542) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 7822338327135587500096) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436268750) (lf 1153051256911921172) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 954846693886673028) (lf 112163272884270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 92362869424168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 11006533668) (lf 2023641) (lf 2023641)) (node (lf 16577798329) (lf 15570796648) (lf 16577798329) (lf 16577798329))) (node (node (lf 319523) (lf 109962102554696) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 94566456180780) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 1062965524495695952) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245))) (node (node (lf 128105521225897) (lf 954846689523777560) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013061) (lf 131949851967534) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 130851414065166) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 882808892869345328) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 9003056039848619868208) (lf 1335435)) (node (lf 97318390292645) (lf 7527136356769936703512) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 7822338321638029361206) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 93468420816916) (lf 7449976939) (lf 7449976939))) (node (node (lf 1417355) (lf 954852741804097566) (lf 8781713142954398154832) (lf 1417355)) (node (lf 100067571941522) (lf 864777994169171998) (lf 100067571941522) (lf 100067571941522)) (node (lf 132506252353743) (lf 8855365006862502707272) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 104464745218086) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252196339615170568) (lf 1080963977066709046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526425) (lf 92367432925224) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 15571083368) (lf 14564368585) (lf 14564368585)) (node (lf 8255348845) (lf 130857722298476) (lf 8255348845) (lf 8255348845))) (node (node (lf 88859811084653856798556166) (lf 123156242088032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 936852087726800934) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3506557) (lf 1098981675117740082) (lf 1613957)) (node (lf 26941189349415) (lf 8265069170114444247064) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432133) (lf 1080969471201902650) (lf 14027432133) (lf 14027432133)) (node (lf 7584194605) (lf 846766899831537684) (lf 7584194605) (lf 7584194605))) (node (node (lf 113259295359110) (lf 900827139132686376) (lf 113259295359110) (lf 113259295359110)) (node (lf 1387172460663029780) (lf 7600959365160463040542) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1728659) (lf 1080976069211586636) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 12617908272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595979) (lf 123151745310778) (lf 2080595979) (lf 2080595979)) (node (lf 35738356211759) (lf 8265096200508301541416) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608356753915930) (lf 1099000915631702052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303352131776) (lf 6789194542823244169252) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 57727649128487) (lf 6346436649659320827928) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 113254932627502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 846773496096096264) (lf 7852597349) (lf 7852597349)) (node (lf 3375433) (lf 7010564482205951082538) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 756694357796782104) (lf 1153049060304551992) (lf 13355835527)) (node (lf 1450033) (lf 7600815249972386922526) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1080980466318344250) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 7674647256766074994708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 954870334929666092) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 774711497971826728) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 1044957718224109576) (lf 974937) (lf 974937)) (node (lf 7986896951) (lf 12617973816) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691372703) (lf 7084369473998944649260) (lf 106115691372703) (lf 106115691372703)) (node (lf 794717) (lf 950363986925699122) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 9002839860469435924516) (lf 3424537) (lf 3424537))) (node (node (lf 92919941079177) (lf 7379472332187444281368) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 954875276826345518) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 1153055656434892842) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 1098992670905106512) (lf 110512261243017)) (node (lf 7583703081) (lf 864777994169073694) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 7822347334334842257472) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 96768029491236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 123156241842222) (lf 3691241495) (lf 3691241495)) (node (lf 3825655849) (lf 927833887449923624) (lf 3825655849) (lf 3825655849)) (node (lf 1728663) (lf 14161362986) (lf 1728663) (lf 1728663)) (node (lf 16443449529) (lf 2097340) (lf 16443449529) (lf 16443449529))) (node (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 106115691421873) (lf 7822284272944942678060) (lf 106115691421873) (lf 106115691421873)) (node (lf 1827023) (lf 1071984268823871592) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 846770199574429734) (lf 3326247) (lf 3326247))) (node (node (lf 8560118005452542083208) (lf 819738698957897752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 927841584031416374) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040680) (lf 7010510423617259749390) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440993) (lf 1071960077219250224) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 8560145030894435418160) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 8855256894083166552088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 7379562420672666271798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145191) (lf 7010591488410552565774) (lf 16175145191) (lf 16175145191))) (node (node (lf 900812294652502150) (lf 878294296917508126) (lf 140753327587436) (lf 900812294652502150)) (node (lf 132504104607917) (lf 1080950779504082974) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223437) (lf 8855392024062220468288) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 107763145932836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 13087260718) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 819747495050919976) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 12348710968) (lf 1630359) (lf 1630359)) (node (lf 1153056760913527000) (lf 17181425726) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 95119098552453) (lf 954876383787122766) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557171377) (lf 7600959372857044434988) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348696) (lf 78074452492296) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457327) (lf 9002803832771928522790) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1153052358302613552) (lf 1409359877)) (node (lf 15906218155) (lf 864774699795087384) (lf 15906218155) (lf 15906218155)) (node (lf 59929625468997) (lf 8265096208204882935862) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 104463537258516) (lf 15906726091) (lf 15906726091))) (node (node (lf 112161729888388) (lf 89620801896478) (lf 1153052362060709992) (lf 112161729888388)) (node (lf 3825623077) (lf 1008893184392511518) (lf 3825623077) (lf 3825623077)) (node (lf 1008921229322191048) (lf 1008916276150272072) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507191877809) (lf 96768432144426) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462601) (lf 107215269134394) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834533905444192282) (lf 8855301938875533361192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272217) (lf 2097375) (lf 15101272217) (lf 15101272217)) (node (lf 1711434936395595868) (lf 6789149506826970382372) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1035927981128999074) (lf 711652307095502872) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 1080958477025542188) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 1153025969352065062) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1153051258925187122) (lf 1006706695)) (node (lf 26941189316623) (lf 954846692342661144) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1008916274136809530) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 6494019607249497178132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435940873) (lf 92369916510248) (lf 5435940873) (lf 5435940873)) (node (lf 34638307680295) (lf 7822338308443889827870) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 1080977168723214414) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 129754184122416) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 131954482479162) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1080956278002286632) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 122608164356138) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1153018272636338212) (lf 3514795) (lf 3514795))) (node (node (lf 26940786647049) (lf 7379454317788934766616) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 900825483422728238) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 1153018270757289992) (lf 7315693605) (lf 7315693605)) (node (lf 3375437) (lf 1153022671085568042) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751668233) (lf 878301993096364056) (lf 1062953978281427006) (lf 2751668233)) (node (lf 3288719401) (lf 6715389548831227346974) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 7527172407557188288576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834702) (lf 9002839851673342902292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704458261) (lf 100066497314862) (lf 5704458261) (lf 5704458261)) (node (lf 135802505322675) (lf 7527046293573482151976) (lf 135802505322675) (lf 135802505322675)) (node (lf 778263) (lf 1004407180038225934) (lf 778263) (lf 778263)) (node (lf 2023607) (lf 129754720993336) (lf 2023607) (lf 2023607))) (node (node (lf 105014031999119) (lf 927851487487967304) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565935550622) (lf 8264961094718503436332) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305037) (lf 1099000916973879352) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 1062952877159186468) (lf 3408159) (lf 3408159))) (node (node (lf 101716705222821) (lf 774702707247513624) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485861384) (lf 1080977167783411758) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986864231) (lf 91268994875406) (lf 7986864231) (lf 7986864231)) (node (lf 3539285) (lf 1153019372953288752) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 8560172052492199690288) (lf 1335429)) (node (lf 1053936882281627786) (lf 918817891968040984) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 8265006136212335362102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 140750105985038) (lf 16175145189) (lf 16175145189))) (node (node (lf 1269899) (lf 878301993499017246) (lf 1153029269497610302) (lf 1269899)) (node (lf 131953275011240) (lf 7379517371482252951582) (lf 131953275011240) (lf 131953275011240)) (node (lf 7583965257) (lf 1080969472141819968) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 130852890460196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 8264961092519480180776) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 1827004) (lf 6510288981) (lf 6510288981)) (node (lf 1153056760108089528) (lf 129756331606096) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8412490009117514285188) (lf 1008922875703066708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305118384) (lf 900814491930394668) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9445746397716005191888) (lf 93467615510536) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506485) (lf 846777896155938854) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7674674294856513683506) (lf 4630814725)) (node (lf 130304812916909) (lf 8265042148516679974936) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285802504266) (lf 1008906380545622070) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943787) (lf 129752305074196) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301854223) (lf 92369915854888) (lf 5301854223) (lf 5301854223)) (node (lf 7852154917) (lf 7527136360068471586846) (lf 7852154917) (lf 7852154917)) (node (lf 1080987069898653896) (lf 8855365009061525962828) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347121) (lf 107763548586026) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 972861642219094152) (lf 113254932627491) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 8265042157312772997160) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 1004403882979688484) (lf 761931) (lf 761931)) (node (lf 14093884496544365527102) (lf 1153012775078117412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 954863182198259758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 6494001586253917896712) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 6567833617236861780010) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 13086605347) (lf 1044938479991849016) (lf 2617368583)) (node (lf 25841409253391) (lf 6346436652957855711262) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 1008918473160097850) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 1153014973027663892) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 149538950201352) (lf 878301994438541356) (lf 149538950201352) (lf 149538950201352)) (node (lf 93696104730989123407757334) (lf 927828393113272350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1080987064327864416) (lf 134704470204565) (lf 134704470204565)) (node (lf 958565) (lf 101167015591986) (lf 958565) (lf 958565))) (node (node (lf 1548443) (lf 900827140743299136) (lf 1548443) (lf 1548443)) (node (lf 34638576082975) (lf 918828887084220460) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056403) (lf 116011094638640) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 8707664933691781955620) (lf 3375377) (lf 3375377))) (node (node (lf 57727112224777) (lf 8264898033328603856920) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 1008911876090232878) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 855787292420718600) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 1062952877561839658) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869319544422404) (lf 878307490654584856) (lf 936856487249707076) (lf 79791760605869319544422404)) (node (lf 7583703087) (lf 7527046288075924013086) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 8855337980866691924032) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 140750106034196) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295441557) (lf 105564055535662) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 8855211866882985787432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 950363984912433172) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896633) (lf 12752224318) (lf 16577896633) (lf 16577896633))) (node (node (lf 999903581552427150) (lf 1080973869248479267) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047669808) (lf 954857684640153644) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810637) (lf 1098994320306765886) (lf 1810637) (lf 1810637)) (node (lf 3522847) (lf 1153025969217847332) (lf 3522847) (lf 3522847))) (node (node (lf 128105521160357) (lf 900803493190025240) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 116556688949294) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 12617629710) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 8707691961886615994416) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1153035865627951152) (lf 1335431)) (node (lf 59926672416811) (lf 1080947480969297944) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 8265042165009354391606) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 1153049057485979662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 918844283602698312) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 96768163708966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639129) (lf 918826688061063208) (lf 12416639129) (lf 12416639129)) (node (lf 6510288921) (lf 14161674320) (lf 6510288921) (lf 6510288921)) (node (lf 1007675) (lf 130857453863016) (lf 1007675) (lf 1007675))) (node (node (lf 30239724216359) (lf 116559172321364) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620096901296) (lf 7822347323339725979692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564909264) (lf 107761266884616) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424567) (lf 1153022670817132582) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 936852088532107314) (lf 13221568645)) (node (lf 15906218149) (lf 8265060162915189489688) (lf 15906218149) (lf 15906218149)) (node (lf 13758980293) (lf 927847081589604410) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 6493992585651732906004) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 107213658472488) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204053) (lf 8855301933377975222302) (lf 7852204053) (lf 7852204053)) (node (lf 1745107) (lf 954875279644983372) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 17181261866) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850651272) (lf 116561319460922) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244527) (lf 8855355982071061905448) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007691) (lf 1004417077119418404) (lf 1007691) (lf 1007691)) (node (lf 17248952513) (lf 846770199440212004) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112241189) (lf 8264852997332330070040) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 105557411708974) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1153012773199069192) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 1153018273038991402) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 734173610880778264) (lf 8560226100085774745656) (lf 13355786375)) (node (lf 34637770711055) (lf 7084306415907579953182) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 1008919572671742010) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994217999302828) (lf 1153018271562596372) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 82814444134824463330082835) (lf 878307491996762156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 8855446048566051340318) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 950356287525617672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 129754318340146) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1810621) (lf 954868685058244672) (lf 1810621) (lf 1810621)) (node (lf 69823216672815) (lf 1080958476085477420) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 1044951123838697520) (lf 1810525) (lf 1810525)) (node (lf 3358995) (lf 7674674287159932289060) (lf 3358995) (lf 3358995))) (node (node (lf 57728185999369) (lf 6715389545532692463640) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1008916274136809518) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1071960074534895624) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 8781587021274110623786) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001325701) (lf 927848735823216664) (lf 1044949475376562256) (lf 92919001325701)) (node (lf 7583703085) (lf 774706005782396958) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 8265060184905422045248) (lf 5436465225) (lf 5436465225)) (node (lf 131957436235982) (lf 1153055654958497812) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1237015) (lf 116559171977262) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 864783491727212584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 14161313828) (lf 1777815) (lf 1777815)) (node (lf 17248985321) (lf 15839232108) (lf 17248985321) (lf 17248985321))) (node (node (lf 352291) (lf 109964250038344) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 7379562415175108132908) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 1062972121565462608) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 1153051257985663012) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160329) (lf 1008889885857529880) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 864791188308705334) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 17181032462) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 936852088397889584) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1153049059767681072) (lf 1597579)) (node (lf 11879686315) (lf 7600923333064909127704) (lf 11879686315) (lf 11879686315)) (node (lf 8634004080183119200394) (lf 8265060179407863906358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 96766955749396) (lf 7315742763) (lf 7315742763))) (node (node (lf 1679499) (lf 954870333990141982) (lf 9003074071839315427408) (lf 1679499)) (node (lf 133053122240674) (lf 900806791725006878) (lf 133053122240674) (lf 133053122240674)) (node (lf 123709085556937) (lf 927851482857455688) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 127554489745446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560988168) (lf 1080971125167358006) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 7527136365566029725736) (lf 12416524441) (lf 12416524441)) (node (lf 1777877) (lf 15839420524) (lf 1777877) (lf 1777877)) (node (lf 1711434936395595868) (lf 134156257230956) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88859811120682653817520134) (lf 123158389571680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8855392013067104190508) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 1044938478783889446) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 140750106279986) (lf 11074183301)) (node (lf 34637904994347) (lf 8855364980474223640600) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906513101) (lf 105561572507706) (lf 15906513101) (lf 15906513101)) (node (lf 62129722466349) (lf 7674584206371291693076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113260302033034) (lf 918826693899681832) (lf 113260302033034) (lf 113260302033034)) (node (lf 1499191) (lf 8265042151815214858270) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8265096221399022469198) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 104465416306736) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3959676955) (lf 123158389325882) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 8855392010868080934952) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 140751649669156) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 846773497975144484) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 756688303369289752) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 116553870164014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 7231916385199915925512) (lf 7047258181) (lf 7047258181)) (node (lf 3408201) (lf 8707664936990316838954) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 83565971005464) (lf 1153051259327840312) (lf 11208417415)) (node (lf 26941189365801) (lf 7822176178857304195102) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405532684431) (lf 116556688949306) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 9002812830075578630164) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013756563) (lf 1008900885470511148) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 6715389554328785485864) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 140751649439752) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 104465953177656) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399830) (lf 1080969474624847936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565935550622) (lf 7379517379178834346028) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820749) (lf 1004407182454145074) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 1153022670682914852) (lf 3473689) (lf 3473689))) (node (node (lf 101716705222823) (lf 7527046284777389129752) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874249) (lf 1008918473160097838) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 6789203556619568693296) (lf 3391829) (lf 3391829)))) (node (node (node (lf 756688309476966532) (lf 1080953530968047640) (lf 140751448539216) (lf 756688309476966532)) (node (lf 7583834161) (lf 900806791724908574) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 8265069192104676802624) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 97867541135396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 123151745310766) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 954855485616799784) (lf 3825655833) (lf 3825655833)) (node (lf 1827015) (lf 14966669354) (lf 1827015) (lf 1827015)) (node (lf 17248887001) (lf 127556100358206) (lf 17248887001) (lf 17248887001))) (node (node (lf 1466531) (lf 1008918477656555596) (lf 1466531) (lf 1466531)) (node (lf 141300197744829) (lf 8265006130714777223212) (lf 141300197744829) (lf 141300197744829)) (node (lf 1826975) (lf 140753059340392) (lf 1826975) (lf 1826975)) (node (lf 3162411) (lf 6567833615037838524454) (lf 3162411) (lf 3162411))) (node (node (lf 8560118009301034123400) (lf 7084369463003828371480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 954863182198292534) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 846770197963816974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473761) (lf 1098981674983522352) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a2b8c6cb22fa15fc2bd85710afa293c5768af115d2157438a8723106a20dc4228ae106a61cbc3328adca383145c2c351bf8e5a46f642088430f4a0dca8bed17d066146ee5778ae3068e15e48dcc72f0cba2b728dbc27f1d7d46d61a38579230f15748b49189106a137441b87fb0b0d45f68c38a4f0af245f4575851f0d96467c5708aed0e2e04fc2ae8af106a61c8c41a8833106e210c3b387fb108a1fbc397872d0cb213b426e84e302ca160c29e80a9089611a4209846515d146c609f87170af203f414c834b06561e7441b876702bd461e8be8aeb0da6147c36588ab23620404083810d137a0a8456f82ff235e2b8c8cf8ae115da0a648c38af1069a410c1c4902ca3671b841a09188a36345f4575851f0d9642e48c38aed233e0cc28c3c3330ae615748d78ae306ba2b8456f8af10e2e1b848c351af86d60cc28d6c6e1231146ae07680e90049457e2b0857b0ad214942c8859315e2457c1998341068e2b7c527810d2171457e5789169107a200c3f28835106e21142bb84b12312457c26e8ae9098a126424a8ae5074e2b9a8d4c57b234f15a42c9517da2fa0cc28d2c3cb081d468e86a8722a34320dc41a518d8a2612c42ac918ca33b15e419c813f02bd45f68be8ae10e2e158425886cb233a143429691a0a2fb2b8438b856109621b2c2bf857b149e2bb48be850f234346844de519d8ac22b8425886cb233e2bb4287919d149e45f44de918d81ce46328ced19f15da143c38b85610962468c4de831d020204c4071919ca347143c38b856109624686073919ca33f15a439c8592a33b13248cdc7e5100620f439151998e46465e86a90baa32b0a6419551938a5a464618e917e8fc320b43f0518f8962143c8c6c4c92317181485d51898aee1c548c3d1690e5a461641a88371089460e264811b0fbf1f7c41b875aa303057c276872ca2ff040409850d5a1aa20d28bec31d0a5a1b2c5708af10e2e143c258855d0af20d4c3918835107a20dc40188450fca1cb426486e101c62b7c8bdc105026145e625b86d521c216e28bbc2fb06e545d63658722a2e7200c3b6517185323b3a8b7c37322db1d948b5c8430f4945a638a8722a2cf2b745718083051609ac1f98d010a15195e2bd8656a2cb147c3854185805e06128b1c51d0ada134a8b0c56b0762134a8afc73515de2bc432d87150e5d457604890fea26f05ec2fb9136a29b05ec8ae82e30a1617dc8a6515d82f6069c872c6e521c943e62d785b321f11d864018760841f18a40488227041d026604c8554a2b716bc328515987160cc2881c17f2205455e31082550116081a8aac0590a1517ae2f58670a2a7022c1278206a2a31b9c8a7c5290c321c328a6c0610351452e0bf86c505411ede3fb87b6a2931ddc3b85147887211142aa5145886e15528a1c21f012208228a0c381052544fe10f820ea27b0f3c012513b8736130c1d642a582fe005415251398a3a142a89bc061035543962fb850a8e23010487247098e1213d438851358c4619423c1c5d3222d1d063c1874121f51cfe39f8006a26718c42aa43c3873e110c1e145c98736172426183ae8ec7047c3a4c7490ec506460bc8190902b166c40a882f100d06462e98190a2631764897c179032144b61cf83c2a25717ac30d512982f200ec119818aa24f016c0d45125834a069c00985a7042120662ee818d82f206323a2c74510311dde41787768ef705e402185df03211d063a0877aa247193c890c6250c4e15520aac1550aa9447e140878b8eee20bc3c541a38b7200940d185b9004a1bac88ec10f05e91e063bc88310f01446e314820ca2331abc328419382f2002c0c9511782f2064a87ec17921f944561cf80430bbe0efa889c39f0086177c1e0511182f2174c0c6477f905e1dfa887c015079e03d4295840ea21b1474885c56d09a944260bc818aa20f05e402185df031d4416319809b041d440e06d91018d8a0a8a87fc62f041943f614e829f001a16840c946578aca146c2c846538ca6167c32b50fb82ee013c127819ca1ef1d3c060c8430ec902fe05f80130181324687b8c91192a11c464e4c91891211f464850f982860a8a87bc48f090611dc65750f5809617940ce47c390521f0a879c6b9052543c613f826b13f143be1378263170143b62bd84b70a36142a875c1bd036236aa874c57b0a4a1cd42c94d558af6125420b846287f705040b443eb87f60fac2854d539aaa354c28550e78c62083282dd0e70d1e1a3482d50e79fda1a247f74411a1c219ba205c41109e6102a872c39f099e176c1e150e382f2177c0c950db815a436a870c62d0c56155286fc41b0aaa18ac23350dd8a5604ca86dc9a7016226ca86cc143028a009286bc52b026918163fd8603906e1f7a2ccc6050b32180a86ac8370ff5434e31d8c2c8857105421550d1883a119a867ce8703ce3b023ecc17902f607f23a3c7470fb1139e27684e70e5943362be83cb082e124c23150cb882e111a864c6c9054519de6d78dbb0382370a33ac6770b4e19d2863c317218b14b409a50c38e5a04de3b68803109504b609b84f7025943062f186210cd542fe17d833505320b3208ec0fb01ce047285ec07d08190af614c82bca17715cc28785590b0d42e60a0816aa16f03f40af50b58ae6124428b858aa167156c2b984872163145c2c1408f811e024c2aa50af81b60a82856c1730309) (ReplayFast.packedGroup 6 0xbba861d0c302bd46e607781050a4204c28b7c63b1e01459e0af915fa2da0dda886d16b06e9442e25b910c859b0b3419587950f3b20dc3ce4af189620e9c2624aef8062029a3c9c8430f252bb62b691c295d7210c3f484ee95cb12dc8854ae38a7645f256fc57b094a148c2c747af8f621eba56ec8490faf20a43eb4a4f80d2047a2b8c57906b246e222fc72d239e161a0c5c45f15da467c5718525031615c45278adf0dce1c348f6873515de15a42bd8591052a09fc75d8d01243e1b9c08290c722f6142c20280ed00ae020a527caf108be2bb48cf8ae323da1c548e5884110861e941a0873523b51db613f837488bf2bc48f6845f0e6e2bbc38a85710aba47dc3fc884310821db45278add137b15dc1ad91e090030adc08c476d8ae2117c2ae91f70ff2210c4208af10e2a471c56f87658282457a2c1c5150916160a22fcae315e215dc22f8a4f068e20044de80f90eda147c57590bb0ff2210c3b28163015a2b723b6c45f149e20044de91ed15c62bc41a3876d15be1b9c2c0818b0ae21c3439e86b30c262b94043848d15c301a46cc48ab811e0092400c45f149e2b8c57883470eda2b7c0c5917b01c603bc57586078ab21b448c7445f95c645bc56e9167137a117c2948ae50516021c13580691b21117e578857f22de0434570871921722b7419983fb0dce2b8c0c585770ae222ac386845f0c0e449c2ae82f323ee0a5c3fc88011086200c3cd88410f5a4854194445f95ba2b8c5788aef051a19741368d011d92142c22f8674a2cf15fc08683fb0dce062c2b8852d218e45ec386803300a2459a8b7cae322de2b7a8f6c18b0ae23c8c8f68adf0dce1c2c28f86d115d547b69108a4f23da467c576921115e148868f6818b0282457c56f9221137a0bfc7765221a3da05048af8adf031615c4455852d02021c2c09886e301de2b848578aeb05321b4482451a78af614948d351eda3da2b8a90fc30913794876373870aa4371c548be521980d204628e3c5770dc2471a8dcc715237242da90bc515091a16128f7c7a50f5a210c4018765100247bc0af52158e5e090c1ba51c1a38203e4402815f0edf1ec43b752139dba3bec15a8e8283172bc42bb857103160c4456f86e1233e2bb438a855d23ee1fe44218841238f471c396521186b21db2907c2cd0f2f20b43cb520d823648163fe9201905a1d72573c6e50dc616e23b6caf10aee15c4573917d1082212c42188030ff21db48fb8533216d47a62b49202a3771c6490091b9826e45f28b7caf10ae21c542ae91cb239e47da456d16f02bd143641b88350e49062e57182f915e214345278347031622b4576873515de1c5413f83770f4a210c42091ba915b2bc41a382f90aee22b44de80f90a2e0dcc8dbc7a50f5a210c40187651002057c299858695cf2bc42bb85710a7614c485b919723ed22b6578834705f20c5c8f48ade83172b8c2868a4f15e20d1c78388ad0ae23c8c45582d31db60ac41578e331d2600fc0c548ad86422b8c57882f9062e2b7c38a91bc8a1b2b8c17c8af10afe14344568ae715da1cd457791b92172043456f8341052a46da8dccaf10e2a1cd45778577066609fc1bb87a5108621048dc450d8afe0be4578857709ee143428f852521722bac57683330ab2475c2c351bd868246f28b5d16b10812b9e2bf8ae3241a26f457390b9021a0c82573c51705f22bc42b8833315c21c641b987a50f521eb4421882d100621043ae880109ce046c8fb92050ab62b9a906cae30afe0be4080831721722b7c19991e986e62bc42b887a50f5a210c40188411002472c29891f6915b15fc45691a715d922b60a08ae305f22bc4906833315c21c649078adf021a47a43738d250afe15c4383850b0bde184c456520f95e246f68de91caa41b15fc90690b8915b2b94692857f115a05a4285805d07aa11642468f12a41b3c1c086834115bd481607180e72409465e8cb8764a417116c33952098b9a186a8eac76d23aa0dd2903c2551ff9481657584b70ad613528c6c6d12319480e25b84d489a30ec426851f78ae642ec2c38aeb0a1a145c25b856d23ed480607e919ca3ff1eb48b98160a3fb18ec39451fb896e13428fcc803100147a61b591e8a3ef26f407784d4a3d30cc48f451f581b60a728f6c36b051647b476651f3821602261e7850a810f021c0048088a3b7476c1ba51f186060dda8f7c4df0b0d47b61358adca3d70a6481f51e995de2b8c56e828d04da40022b8c57115e1479e38b8722a3cb0a6481a51e38a5a04c28f0c65d0e5d477e17f82cca30315dc8c0519790861fe28afc57f06ba04340b5457195c215c457585610d961c648af8722a303161c3fc88430eca21048c0515f8d9615c4575915f15c6467c8cb8aeca2f714b48bd515f8ac245a441a88370ff6457c85d8aec8ae32b842b886cb0ada477c571833b230e2bb48748aef052a09fc75e51878aee461a8efcae10ada147c25b87190aee15c436588ab115a467c576855d0e4620d441b87fb238226f48e180ef063a05140a1813109a604b40818037004947762b48158a3b709fc57751838a2612c48c151d9a176475e1b9880123ab200c3d651d38a52184c387519f8af614948cf51d18e2a42ec8be91cf8ff247364218840a39715dc37083410e5947260718158a38f0d5c56e51c5872a1be41c751c381de05628bec5770dc20d643964ae98a66)) (q (ReplayFast.packedGroup 6 0x43be0848024a1d71f443e350e38da645e286fc5752505210e2ae9198906f15cc8db48318ae647ba417c009221d0b3e37082ce905b15648c748298afa437a40fc03b21c50476289811c903715cc90b41858b96061240bc17d2249204e0be913e901705d48a94809845e4562403c1bb21d5200e13590ee8f63070c87a41618af205820ccc1750331162e2b9858a833b05d40ce419b82ea066a103c177040d0eae1cd83aa875b0e6c1d643af87360eba227c575089d132625884c8898b12c426244cb8962132a2c4c5730b111cb62bb872c82cb15e40b2415d8af205720b1c57902c51cbe2bb872e8e5715dc39547338aee1cca22ac57508a9114e2ba8452889b15d422644518aea11423d0c7b10f411e463d887908fdb200c3f6475390061d4a3f7c8310fdd1ed641887b48ee720c43b947f79062205a3e6c8290f991d4641487508eaf20b43ab47bb906e1eea3e4c8370f911e3641b878c8fd7210c3f540d79086035a3cdc8430f351e8e3d1881e8feb1e8c40947b98f461ee21e4c7f707911d2e3fb874a8b3720bc2cd473f905e1cfa3f9c82f1035166e403859a8fe3202c2cd47ef9012166a29ec7f30a791fb63fa853c8fd71fbc29e47bb8fe214f2277c7ed09dd1d5e3f584ee87931eec1e440d78eae035a8e1c719027e470a0cfc175033d160e2b98582a4af03f40afc57902bd48ee28b85858ae61612918c20b0b5e08248fac01b0545134628e856b09a145ee0a09163820205aa398c5770e614576296923aa2af0c5c8bd515182fe47d2893c4b722c5172601685c8a23705dc8ab5105862a4542880c17b224d439e0be915c87f715fc1fd50d182fe4402864c17d21cd431e2be90d0a15f05fc86443bb873e0eea1e0c39f0781038625e80e0831f05e40c741ab82f606aa0d6c17b035908260be82088b2b15ec2ca45938af6164a2c8c57b0b21163e2bd858e835305ec0d441a782f6069a0d2c17b0349135e25b84d689a712dc269441f8746107a1dec39f07790efe1cf83be88c715f423145978af6165a1eac3a107a908460be8210841705f4105420d82fa0832232c57d08c911862be846088cf15f423342a382fe0a8a150c17f05410a760bf829c853f05fc14f4d4b82fe42ba41ac105218d05be2bf816e82d315fc0b4416b8afe05aa0b6c57f02d91d762919264841f05f4107475582fa44122c3c025235603fc09744d589aa15a4874818b1702276c13e8067052a161c0438d908b0f062c5c0827d052a1494932925689ab13544ed818b0616161a0b8c57f02e1161e4ed818b00ce2dfc28b85731a96161c6e680870a52184c38786e716ba03ec918811e8b0f2dfc4ed818b00ce145c2b98b830aba161c3fd87fd100a20dc41687b1106a1d743aa811f01ee13b407c80fb08be29ac5ae83330afe05040b880a922362ddc246925b01a5446e3738b8316fe15746a6c52924e1352e4ed818b00ce145c5c08295216a09f424887fd1a9a446c7f58dbb1a9620b429483f10eba047c07b80fb0a161b9c5ae52318eba20b43fe855d0b0d47ce19990b98afe42e28b0d25f0235210631d8ee68f830e9c1f144d596fe48c42ae82f913b6145c2b9818b0b0e1ff441687c10eba0c84373884116fa12dc2b684d516ee01b408b811f01c613ac26983a5091a0f8a26ac56d096e2dfc4ed85170aba15cc2c387fd105a1d7491882f90316019c08b811f01c603dc07c84d522c2458c53586f916f20ed42bf91f3090e142c03f83e91bbd4a0e0ae8539089d4a0620a84288fd31fe442187e9096213bc3708b82a4ff005407a527d96ba49ee07d90b18a2e15cc08f9205216149e628b8763217548c628f8b7d13b60be442047638ec62012420c5170ae642ec07387f90ffa210c41688410eba046c2768b8324622db293bc03100fd49d623484a1093610ac5bc52318e3248c2939c57d0796142a938c7150e7a1c8c30986cb0e1949be386926d8bf20f9a935c2b705723d528bad1750e1949a638a8b82a4cf1e743b343f387e6142a932c57b0ace127c2c852638af6196432d8b7b0796126423085430b2149862bd85290e6a12942cb525f81f62d723e7c8030f9d49763f2883ca4b7099c5a65259820a04ca92bcb790ca618ec76352558ae6161a215c42b16f5494e2bc80f902bd49462398742a49f480408f524da2d60dc2925c7a506e9492641687c0a48f481408b524589ba46fa921c8430aee210439652419086210491e523f85323f8291ec7190aee0d34370872ca303460426f84dd218548ee37383170e1d48e632f8b4ca46f099c0cb8e96a46b1f443de44c78962131a919c415085d48c63968351169948be03580d4a2cf15e48b34743878e0f92003c0070fee1d0a8e0c579238143fe0be90fea45b03e408d522b83623aea914c067023d42de2bc8359216d489e0eb8dac8fcb200c3f252258f621d523e8c8430fa1446e0c580871b76019c03589dc824305f488d41178242137c08b42cf86ae0b3a911d1cd1041488608d921fa4021ea2268c4b709a1485625b9160a42320148ffc7af06f1209e4148826a3ef13dc284870a8cef3e140eb86768f131ec43c442cf832e0b3a8f6c8490f0f20a43c348ad8af222b28f0c33901f245b61b9916d2339476e2bc826b015a47fc1ba51c7a3421e9a8e1c353218715dc86151bf8aee46fa22fc5730aba1c5422f42ef8cb63be2176c2ed0a12) (q (ReplayFast.packedGroup 6 0x2d7407e87e8a4af0d2c09f9256a59f2df45bf8b810922156428785850ff6201430191a1244a47f49678b790c761b44934d2690e3d4b3e248842b0a56235446b92bd00ca01f40c5827d01a94af609780a3013e4a8e0818586a513196c93ec45308a213ac93ac53902b949b61e584aaa4c747343e8925f8e2a196c39584e908a548e695e90dca3fb038c97c518f80aa07e28b0c0a92472114a21bc4b70aaa134c01e843725c1341e1a9925296db134c4edc03d077d1f562628577a4ba1c7a26ad2dd109110ae4ed842b08d21354289851716fa195c5bf44d589aa2e042bb8b7f0bef15a4874457788d21574246848708f62ddc5bc8b7b0796105c5c184610e2a196492a8b4d0ff24734397835116d913562348491091e2dfc9888b768857276c21584db09ba144c28c851716fa2ddc5bf875d0cae49845bc849917022dec5c184150cb61c542268add0e5510ae8c78b7d0ada15dc21584d521d22dfa26ac55d0b0a1ff490087fb234213544ed86150a3e49f49648b5d0dce1c34365926c8857463c5be89db00d22ddc2bb926116fe15742c287fb0ffa48043e4851d09aa185c032856d25f617dc07180f322c2445c10087d516f210ac35c92e7099e1c223eac4a124bd17de4ed806916ee49845bf855d0a3a135430b9215224e2de41d29275085515de8c78b7d0ada276c8fe8d070aba158c5bf8b790a36195c3ae849516ee4b3c5bd80e301d60f1c3ea8a6b087a47ec5bb8b7b078e15b428d859313b61be43768b830aee17dc5ae4d07a31e2df48fe92890a36195c98292cf01e6038c2b6859324c62e044ed8d0716f2194c951863b0102015c96b8f1e9a0f463c5be856d2512146c2c98b8323fa195c98292cf01d6038c5bb89db092a2dec1e3930723f61be4376857716ba1f5453585f7821a0fec87690d100ba0f542fb82f28fab03e4057811924021f522bbc57701f64b2417f86e10eb2341c5755307a31e2df4944843d0cad4b3e2b684d3087a4b3a982d18f16fa15b4944851b0b26195c93191fd1702276c3ae8b790ca64a8c31d83f107f23c7c89380e325af1bb45c190ed0e2a03dc38f81190e9220fa944d26316fe16143fd91a124db49a43915263a3fa463c5be856d0d964a245bb851f240647ec07180f3074a498c32b8b830e2a49b4535843d254612a4040810b24df02dc1fd526d89aa276c07c92d702322d743af83150dce1f0c937526396fe161493e87fd2616492493651fda31e2df49318b7f0aba47f2950c08d014d498e5c089db00d22ddc3ae8b790c76194c32b84990a3a2e0c9319306a3fb276c0348b772512463c5bf85850ffa48043fd91a113b601a45bb806516fa135430c856d25f62e048fe80e301e6458488b8291040147f628e921523fa2de2944d18f16fa2e0436584d116f2194c31d83311ded463e4ed8561231e4c1407386d126064a243f192a10ea24ba2982c56113b601a45bb926126094c462b492c18a461642944d2890991463e8c789db17061c549888a6b0282039c98187dd0fce47343a48119258213b40b583330e594c4e08683faa623463c4ed80f9261f039c9449302a61b49241f15305a60a2dfa967d2cf25454c2e39e8708a61314dc38f518fa31e2dfc2b489db00d22ddc3ae86530a46164424c8b7b17021d745bc863b1706196c983c6751e39463e2b0918ea60b16143fd860326054af629485070a12103495e870ca607158407392f8a6030e9497fc0e309a54bf6275811ea5f7147436a83b323f5463e2c587fb0c06463c97cc6d109914a5609f9294a5ef014404052f5815e437a979c7d70ed5022602c8088a5e3039c8c152ef887e029a976c65d0e5d4bae38a872aa5cf135430c916125ce1032974c0a9019d4b9e282870e8fbf1f7c08b52e58a6e1caa971c53b0e594b8604780a6a16f03048e68ae395c642da2c7c51b0b1d4b7e2dc841b0cda11823fbc6470fee203a96ec7d708a14b6e056835b02c604dc39652d98066020296bd17d25921d2442652d5a4721f4422952d3812a43fa3eac7690faa437a95dc359257645f2968c4eb07c54b3e01880a700260202966c65f1c2b02c470a52cb813e0092964c0fb05fe047a215c4d500ca496c20783a5079610aa949c3c507964a4a95ec6cb257949f626a89db05f20c5493e52c7878e113a962c5fd0fde203a949d29316f54b0e01b83bca58303dc086811f05fe2d7295fc5d50ca14af61d284c48b2f149439a8596a1df043c87752bb90964ae68b981628c0b181426252b7a39e495295ac6030ff64952959c3a7098e10a4958c7cd0fc54abe2298add0e5d4ab626386030ff616123a3c74710554aae0838024a5531c5439652a78c761a42952c5170b154a8e5bc8b810ca618ec6ce52a181ee03e41fd8a6aa53f176c1df529d8d9618dc393529b882e118294cc525252f15a42c852958e320d2c8615293882a113a948c539089d4a3e2e090aca51b161430284c88fe3041c0704007800e1fc2945c5d1077d4a263ef8118a23b068488e5287823e48043fe858aa50b1fe42c55283882a113293dc5f90401458626a89db05f20c548b0527180820efa932c65d06ae1cc292fc3b124b7186420552178e2a26f28f7c429236f14dc39251998dce1c328c7c0e713b545e61e58406a2b30c1493d515388c62dea89fc033006e134a892c10f221f015c28550f58de6142a2c7c5650b1d) (ReplayFast.packedGroup 6 0x4cca9abd3571da1165624e8594a6af0abc7415355807203d23c7c7e50f1d4d4e2518594a6a30f2c24d840ea69f12442c4534d867e03f49a5c83706e54d2603e8313020a435a893c3b501e6449a3a2c7450c8d4d1e18886e725294d1692187f8a687019c08b5341a4021ff485d533f8a52184c203533381f61b44999533d8016020290ec31124394cee8d08722a67309bc32e8692a66f09bc06953358c7610ba999c2ff23054cc638c83510e594cbe5ae813f06a61c643b387690f3a4804996c119023e0aa4195532b85fe046a92bd25716e94ca685b87f8a64f125c2325325806e44b2991c3a30aa94b56402922501a54ace5c08b5aa52b1cdc8e9515386b6454a93cc5590b0949d609b8730a4d309bc8fec0ad01a5460636891e6a2c30d44976515986aa454e05681629a0f0d3c0b04ae3908e2b8a5c1c9d9170304fc1a9871923012df62ec8b7b8076445a5bcc0af24ea11425bbc0af019d2db6057815c96bb04fc6834b4d80ce49e2535c06722b1200e3dc877489971854384442b8bae0efa1dcc42b099603bc1dc47eb829202d40b447cd8cb61c548e692630e5e02a4199816e877310ac1dc84cb0f9a159429384d32406176c2c9865716da0fe43f1c6f902591f3621583b9099615942938657087a134a265c42b0772149c26591a88eaf03f494a44cb88561fac535810116fa1d5c5bc855f0772149c2b483fb0b2202a42348b5d01c61b443e684cb074e2ddc930849917022dec5c1863b22a51f365be842b0772149c3ab85690b221b442348b790abe1f8c3f087cd104e20e45a6880316ee0e9c98487351701200e21583b90a4e15a42c8846924c212645c0880316f618ec32f869096bb04bc46ac03125411fae3ab8b7916fa1fac071855f08560ee429385690b221b4423488d516f6126424e8b771702144431d84c925661f8429b88390e3d235621583b90a4e15a42c886d10abe2d7426584c9074e136c46a8b76a2a71c5493188330e3d2d7620a842b0772149c2b4859108d21f743e88b5d0c762e042528b7721d702bc9634b5d8fc220e493447eb96fa1d5c5bc855f08560ee429385690b221fac26d851116ee126446a8b7a8fd710ac1dc85270ad216442348b7d0da21d5c5bc855f0fd62dec24c849d16ee2e041d3863b11af131495884328fd70ee42b48b7d0eae2de42af84150fd5235620a8469077212945c080af0c76113c875842e8fd710ac1dc85270b2211a4874915717022d745c1863b243610bc3e7884a8fd31c5c3f5475787721d745bb8b7d0a2215843ab80e30fd229ac36884c90fba1f44215810107721d745bb85270ace164424a8b7b078e128c5c0846922c20fea3f4c75716fa0ee421585270ace164424a8b7b015e15843ae8b77078e128c5c0851108d247f496a87dc8eaf2df41dc875d16ee10ac29385670b2212545bd83c70aea1444258809f0eae29ac08083fb025e014405e47578856455c5ae8b8301fa486c3708757108d1e868a9815c886f0cac3d0883e877310ac3f488d511ae0ee421b852101de15b498d84d32406176c18f812d026201dc07f92cb077d2dfe8fc9254877310ac3f4852101de15b421b83b9025a04c489f882f8206020a1dcc4370fd210ac2b6852101de480c25b83b92646049c04180570dde1be4693850a877315b490184d30bb60ee45b644378fd210ac2b6852101de480c36584d316fe157446a88d7242a0ed45bc9325025a04c4032807307f20fb4281810121b210dc53584870e261c8c4179225107d4c963f4842b0a4203bc90a8b790ada134c1da8b7f11aa235c991807307f20fb409390d9090e029c049808d02d2118c5358b7b015e37ca991c7e90856148407788d511ae04bc08190d906622bb2990c505081d4c7e0828134a63b0f2c230531b80e2040c09753198a6e10ba984c63b261210a298bd1f90b114be6038810325f14c5601e83bca62314240985307878e4a0a95ec52d0c2a0c7c38747e996fe4af43f452ad8ab2143c23f83a725594ad695a84c8a57b2df485d87fb0c062df42ac850f23f91fa63f48b7716fe2df42ac850f257a2de423f83a70b0a1fec3019306a57b1fa45bb8b7f091a1fa495e8b7ea5cf15bc86c8158a57b2df428785590b0a1fec301842b22ae2d7497392bca5eb0f1c97a50cb892e432a985c06505f204b295eca6b0856040429688d511ae47f41fd92bd0262014418f80a301054c1e36884c4a60b13cc2838132a5f71b8495452f98a5a0c7c09952dd8bbe44b2967c10107f520be05380cf0126023441747e991aa235c2158b7f259e1fa40398b7d0ab2143c96e91fd2356180c3fd8b7f0ab2143c04f8b79090e161296ecb7f259e1fa45be92dd16f2121c032842b22ae2d742ac850f0b0a201491292e714d6040497483faa5cf47445c152dd91aa235c215807900e643642b7833102b14b5e2848134a5271f5c3ff5239820204d28a9c4eb089d20be05791528fd32df42ac850f105e2de43f491fd0c061fec91c84690b0948e65bc842b0a562df42ac850f0c26103c1e58b7b08da16123f4c42b0a5615642878573025e0404535923908d21fa42c25239885614ac09785070c26103a417c42b11aa235c250852b257a184c07480ed105e4b2a3f4c7fb0c061fe43e8842b0a56184c3f4849b16f602bc3689293098a0e9420647e98ff6180c215852b0c2648e42078317078a)))) (q (q (ReplayFast.packedGroup 6 0x368e2ac9344900f368ca2888071e5a071c6da5461873e0e84295840ca8bf04fca2ec35328b71cb4a2cc4ed02bd515e03390b0a8ab0a241cb54538906235a7e1cfef1f86086c7d84fef842a08647f750bd8a560e7c1d0861721793dee2908f7aa8a3368c6e18f43036a3e1299fc39f07424cfaa27c1eb2221513628f944b8ada134aa24c51f09a5511e29684b907421b9c082850aa88b0c748f154439c420abc70c5441a07641441538f68a87f445c141912ea87b254c1d38958a87726144bb83a71331204e04888128aef15842bb84c8a54f12249535439893645e2a1bc56509a50ca626783c0864f0ca429d83268e5309dca1b47218e4214c439454378c7a1a429f3c56927cd4fee298853b238135463b7884d0e5d351e1ac835316b534ce6a88d331a8d0f0e01e85d707854fde2d8820c99b315fc9fb93fb19b24de41a78c0499b315fc9fd937927ee2a6a3d8c34f14ed05d60ba87b099ab335466c5435a75a17f2a19c17d041a16c40124d33842a34caa17d42f19f550c60488208a85f340c10a8cfea85b33ec690821b1a0550ae2f881a6833345240cc5429827e494a6acc6150e7934ee2e981f1006a063a66ec7f31019335666a8cdd038e34ea66ac1c919a934b650989ab23a2286266ccd2d19b2073c6ac5427815e338aa12c0550355508e30f8206a84315fca03942106b60d4454e54218afe2ae41a78c3e99ab075466a541f8bea069aa0cc05b0349501ea039418a83b0d6c61f4be78afa15fc54380af17cd506e0578bcaa83315fca0c8bc5068e29eaa0cc57f06720cec54453fb8afe4fdc54493fb1769505e22590c09a8b01540d44d4380aa0692694c0550be206a257ecafd1a8634a40e48d449a8706f40d88d3a95fb34b46ac81b71a85297657e857d0afe02c40568a5c8eaf1b843ab54158a2a31aaa09c55d170150461a3834106762a2aa07c1a9003216e2a06c57f176e29f41a98bd2a8170d9417853f980964fe2a04c5f50351501e2bf834506860cdc55554058096067aa01c57d0afe02faa00c68527ff178c2ff53fd80aa00929fdc34b1789294657a8b0506a629429fcc5e903394fde2bf937aa7c719ec9f153f58d4619d29f9c47b090e2cca9f8c5890b1614bc26d844e96ef01945bb52798a1e49e257ec57d0afe29440578afca7df17fc9f6c7f50ef94fae33d8674a7d317d488053e78a4e164a9f2c2b31ed50b961a8835b14d10b2e172829e85930b2c27682c8a41707240e78dbaa05f08547abc02921593d3631185f50d36482a732c3f922293976332872e9c7f38fc7328f57055a40ba71fce3f1cba0acc7a64e3f854e0aa471f53e38c46193a9f0ce331d260acc77653df8cb2119a949c3ff0ba200dc1e04b7788e22dda46bc51111ad458628a84730b09416628a858aa0af1c648b0444d88f2196c7f5872b09ba13a42c2929308993fae424884b0fae47e422684db0b093ef628a848b26893ebe04882109eff41647f5868b20ad3c5e78e8ec90d163c5a7bdc0ef09a53d4641387fe848b05f40bd817f1ea23ef47bd82451f5d36be12688ea9b4736bc0e481bd03aa368a6d7cf7f039e06dc6d74f7f9efe36929eecfcd1eca08547fc53db9b363a7c0da8e8aa51b266c4b68475131140c6287928c9eeb48944024f458076442272bcfe71fe20aac15482a72052395c9bf8f469e733ce47ba82171e893f961578e769fc70c8c75b4fbf854e3a4a7c6c2191c5d3dfe0e18f249e9f3b7c1538e849e7707a48844f339e663cec7f282151e9d3cee10b82191e753cce7df8faf04363cca7a8cf51047e09347bf4f519fc608f47c64e5983060bf47a44e399cb2397c7a882b71c71397e15a82b31cbd39668188e5905723d229ecc5d903194f5e2b2851b0b254f56243849114714f4e22893d18a5e16129e7c55b0b094f362ad84850b094f2e05b80b500494f260628df6a78f20442ff53c582f605e40fd53c3807e010c26946738b5616c433953c18ada47ea994d32924a94efe2b68158a6a314749a853bd8a6e11329ddc50708cd485628e9214a77314742074ea1848e3a829dbc039007a134a9dac56d21724e740a084f7021605b4269808d007a00929b3c03b26cd4ece04680bca66b122499a53b184ee3b1a9b9c48d26e54ebe28b9254a75b1fd43ba53ab828215bc0ac53a98e324d129d3c4f70a0e10329d2c5c1215a45240ce53a39da238941568e82a7431b8422f539fa4ce0caa95ac55925691fc60a387f0a73b041c85c539b828205629ccc45b09554e5e20a8450a307039c8c152ab82164aaa9a9c56726a54e5631d93938e2e1c92999c0e726654e460a1841f0aa94e3e14c834b20694e360a18158a71701a46ca48d78abe0e9c46b47ed8fda20f28c1c5612305466e8cd84c8a713144c2b086d126064e1e3f0883923cd4e1632287248f1f1e3c15e5383842a086c7e7538184323fea93fc00924fd4dfe01f937d8bba445a9bdd37b26fa0d6c1a88a8aa6fb29e41a98ba8a6f74de41a6835914f54de61aa834906ae2aaa9bbc00b003603d29a0d34102354dd60548164a6e701a485853718a6249522f7c40107de142a2f6c5ef0bda142a9b7c55909914db62879368a6d74d5c77d53698dc24d169a28584a6cf176411b9116a41b4834859536581f6046a9b1ceef26c30e0c77e535f874e131a9aed25d22d14d6e3638d4aa6b31b146a553338ac2) (ReplayFast.packedGroup 6 0x56ae2b091e6ab531c5ca528722a90309fc0579480a3fb09ac8fe55a7892a1642ad2c1ed22514c3698687fcaa83449caa09354ab47029419855a18aba495298cc64526324e12acfc0f902b947be2b191ee9077209c41d559d9d9a36840e38e92ab373dec7ec80ef006e04b2accc75101a155de20a9576ab2f14e4064842eab2b09fc5f8557f815e1054abf54df8446537aac9c26b04f22c02ac8c21325c1563e89f8132ab1b471c1b850dd820a01f418990dcab17016c0fd53858ac64e12ac4c56323cd561e2b19168ab0b0d8cac1d0431ce20ab47b749f3815a02bc4f95581882a02bcabb557f82c64bccabb5579868e55e29cac27f272955f613f8378aaf709ac0684579815e10542b18579027e0ce438b816129421d9c27287baaaf30d0c4fd557788e2113a875c483082a43aa6bacd750aa90b5e16b850aa3d3146c8f455758a460f2c24c8408a27b0e8489e557384e62d62ab8d20106665592ab7c48301a955b63a780d2aad712241378746aad3146c9db951eaacf0a4476355658f520ddaab1c75101a5558604e90eea94315e420a80af08e252840ae84e10f761d9aaafc34f17a555761d2955b8d9651a2aacc35b176d555e073919aaaab08547b655538e2a1c5c61f55518ac65322aa7d54f17e209ec580554f84ca09b45a1554d8f4e14ec2865549868e5522aa5d2f3272d457e135915eaa930d0c5f9554786b62f3a29ec7d70a795516aa28c3b068e318aaa2c33906a63232aa1c03b29b155068779518aa7f3d5481582ad1cc510de21b91e6aa7b1534233553ba1ca06aaa86c59d2a1942662da85b107464262a9cc3a3083a46aaa32c5ab074216c41d19464aa6f0024053553588ce1a8c2315533811a54c2a6bd4d7185d54c602880b8aa5f0bd417686e905450c660778f7b063204b403e80371fb14b7602192dcaa5b0ef41dd9115006e1744100552b80d23682a94c03f225d549e04680b8aa4b167c2d0871aaa47036c15152db81f24b6aa90c1a5034e017c872551f8a3647a494f9436aa3b0fe489f83beaa37052c2aa409b81360842a8cc3cf227110ce1978652885b10b42978432aa2f545c1a9834b185d545e631835918014a2e1fb928aaa2b520c20f55138bae189c327551193de520c4f9550f865e194c78f550d8b4e193aa85c62904214f266d093c91d99542639d8287072d541e361871aaa0b0f3c03a840caa071054a80c0af089d53fe028807ea9fb291c1d38a30a9f71c5c38a8b1ca9f316a40d454bb83f252ec10054f7843e537aa7ac0f916d953ce38b871518c953c61378bb0a9df09bc4fb54ed8e2e1c5463154eb8462194aa74c5a10b5e193a3f4c5790fd1539e20a846d0cca3fac39854e58cca02c49cb54e381820592a70c5d9222d537e04880a6a9bb191439054db8b3a44baa6cc5dd225d4f1e9e3835306b62f029e3d3c718c5535e1aa8bf295c71da457154d58ada1552a69c57d079644e29e3c34f17e50e761ce93c6a9a315b426b54cf86d20e3a8c7d18f040153361a79428a99743548f354c98e2e4e128c7d18f0101531e0568bc4a98b191421754c381f64832a60c6651fd5503e0a090b902da0234a07526d881a49b420554bf8e2a4d12a5ec031071e0bd40f080550105181623f83a70c0a1612a5dc055035952e624393cea96f1b2ca42c521290952d6101832ca96748b490293aea96314ec0b054af81f2470aa08c33f06723012a06d411281a2aaaa56c13f23b552ae1b891c70e411d1e32f94a70e8e1a42a54c4890cbe529c3a392a6a94f197c9cb53958ac64e54a52d1c706e9528e29184992349457e056834322be058a40ec27904e6062a3f7c7ef1039528620a80af02ba4bcc227539184e60de2411c821104647343e4872d263314c498c535581d603cc0124d838c761c826bdd35502b1356e6ad8d7b0d0a360a7e7d0671f9e0c8c81c52a3874212e42855023803612f49c84fd99ef6148494f94849f6b13dc9514f399e723ed410d82151fb13ed681182191f69527e07f80e0a93b13c427e8130a62313d4988549b82fe05ec179549989f612eca4bc2a305e5503619c940ca92b103c20494938ba244b2a48c0510062020aa47c8450f3a0caaa46c4b10abe1eeaa45c73115ba4e5a3f4c13f0fd1223e446888f004952260818073025d521e9118690a90b03bc57254838a4612642c854218c76191453a535f8abe4d7aa07c10b01b20092a06c33506762a6a82dc17b281d3dfe82d8f7ea3071b448c153e58ac64e52987c513261d4aee07e92ba90871b4442151db8686476a9c0d4212819482e0e6920aa4cb1b8493250318ab240c2817c1c7205d456615b93e49cbf0a9c72f44b5842a4e021e4c0fd22b1035e25a80d6873b0e741e4411d85fe0472194c5db0651517e38a91ca9e7700d479d5303812a08220c2c513260505ce0b98184a28705f48a154378a3650da9dec65b277a1cba3cfc32b0f3e1e748b9884528bd52068ea8160a8ff160c24587ff104e1a5289cc4b7227151f60349336889b1c64226547b869651e61a788e8a8ef145c2898990a8eb1cdc1cb5473853238e28cdc6d1233551c62ac850f270f1b449c384c8a8df147c9e0546d8c7621148d0871e9ef715b47bd546ba34245a2a34c51b0aca47ea84cc71b0aa9425e84b90110d024262a33ce391cce0a9c72154658ce2119aa31c2db100d514632f865b120d)) (q (ReplayFast.packedGroup 6 0x1fec2c456c38ef644bc2e9840cad4359cc7bacf7501a15a7eb4f96a0ad8320f48fc9278ad7f065c7d355b782f256dc89756bd8d8a0a7ab5dc13f01fa0d2c0b256b98b7617941ef86890bfd5ade2df817507561ed43bc56b59d06085475656b388f6582a1f2c4df09d60f92089c51909d6044c1f25531811a01fc0129531028e527ab23d03d1ed60a9c8295037853240daa1fc1792c8e50fa991c57f02824c8a972c7d1239a4b92b58c30923055abe18791b8ad5b45ec9cd837b22fd5aae0cb825aad5314b438556a7a8921b5ab52c0350321021604283210dce1c0c892404f809e091c0ce56a39e7a3d640de8f26ad4339f474081d31d1538ee71d82b11eb905b60a0816cad3f5a7c0e481c51dc95a7e76281cd1d7545e636195250dad124e2499178ace7156c2438588a9fb53f451d4e779cee41841598f78abe712dc25d86d6a8fb123ca3e55c9891a57ca972c45308a213a4972527d88f649f43fc96732b912b760b1816109d613b429c853b08aa2b74399569d8ff24f4ab4dc00d0016088410685af05455a661ee83aa8257016402e850b0256147c93f545586365152b4bd10d28bd5a5619a8372969f0dac5a78b570ca60a4431d827f1d8d5a4e13f9211269d2d46148849504fe2d4433a865b1d915a462b0968f8da25a368cd84dd23115a2e1a3968986120dcab43c135071e01540f081a8a6934d240c5566d868e59b2b42c90d2d0704143739682a0631b448185683862e526ab36d1cd018259b2b40d68106a60ce46415681986e0d1c62c5629987e196c61e53d382c6058426f93d2a4fb1f44060927c9f531dac7d487d709b6114aae4c5890b1614bcae4560b8aba1622979d6290ff24bcaa89c55d2c11529e18491e0a91311bca535411a82250329b7c50f26dd501e287960a886b10d4a89535f8a224d7a9c0c52b291118cea039380813718cc04d52f588ee4bd2b3fc069265959f61859456a7a314549e8567b89d21cca9e8c48d015e4f42a65c55d29965682b3cc6c50dad52c61ad94b0acef1574b065229861648a2b3ac80123cd517609f91cd01821c64a2e5651868e196cb2d563181fa58c2a58c0c129625942b32c33f068e30aa979c0af08f659942c585330a5e136c0b092f32a01572626f95c8a96302b4a5856738a661622ae4c0af2b921142b38c607199956d6ada8804a16f42dcb2553d1878e4f42949c60f0e190f0694980370782176c386566f88f658a2b36c16102c614ec273566b891a4162b34c0e30c0d599e1838378accb11ec2c496290ff1598eb1487a4acc3039c81850df88f602bc28a881b078e1fe49e887d121bd597e4568373267714ec99d87a6acbb1854387565b8182473439787310a7651629b8c5dd0dad20de1a387a50f5a20dc8e691f926e2139ab2cc7152caf0bec8de5655862a1c32b29c5fb28fd59468e680c106b6139c8a9564f874a51bab26c55d0a1e466ab25c7f90b1151aea3587faac93008c00880f4ac8f00442dc5205a40a0462b22c5d50dad0ede9be83b7222d590e38a87249003200408f53bd8e6213a49de52b9a5723972b20c6cb23694d3628b830326994ae642580b3257158fe38a872eac7b1d6408f563b860a0b3ab17c0672c5d58e62488a6aac6f0d6c32e93fb0e5e212cb1ad1f922e64ebc2999252ac67145c07c83590dc24ca49fd8533218558c637090c29a9b35348e954b38a2e52ca98bd317109558be182811eac5b0d6c72e562b8032007c1d080b908c558a63e880c1015e4a460b1816109d64a42b13c0f902c5589628b95a0aaf702b4abd5623a99a23c2b10cb8117ed184609f8c3e8c13184430454df8076537ab0fc34f17ed587613380d28c1318242dc532389724c8ab0dc55d0e4958662a89124ac2f12442c5561588f631a2b09c1050626502ab08c55d22d1583e20b8464ac1b4354392560b8ab21312b04c7170c7a1c92993c417264d1e8623d80af0fa2030429d85370f41581e1e48af4a50f12340349286a51302bc9445605a42a440c2685603887e10e4230560197c2341c62955ff8bfe0eacafec7b5101d57ee13792a6a4fb02bc93e55f98c7a09dc34a55f7869e4702683c13f1a0d57d620b8493263957ce03480d2a7a31dac06087d70ff24f44227530d88f6156c2c287f901821f4498653d38a661612986c415015e1e825bcc15d16f214cc3e887f924753ea63b580c10fae1fe49e94d07815a341a7b8c473261a45826eecddd1ee206d47d448ab89fa040c45555f18cca2f42af7c3d10a15539e2ad94e6a5af13d496b55ed8bae44b2af5c2191d5957a674981b11d490ca6020832880c7068403155e784ea0dd2af2c5df0781578e3d1877cabc3134c94f9202abbf2dfc3d655dd807e4422aedcda11d2606d475255d982fe05ec17b5411868e50427a8cf510d25575e19c8347189557560dd93f8aba70db475e55d181824672ae7c03f29b157361e3846b07c5572e2eb85d523f557263ed876f02b9571e1a591c0ab8b169c32855c38ac2466aae0c5b30ca1555e2b09556a2ab01748aa55bfa67621128e0c55d238156f63578652a9671574a5953098ac64c22addd0f701a556e613580d2ab6f168c01244d7891a03521dbc3b709ad56d63d78374ab6709cc1ba408f811e107aad8c63d0e4156be02d80b8aabb10a4aae871ea3ab47540af530788d64c1aad6c3b11ef5550690a809f2a81) (q (ReplayFast.packedGroup 6 0xbe41848a0701de45fa60cc32518222ecc6168717108630a428f855d0f3e2a6460c91e70d9652145728a0701c6145cad087fd100a48043d7811b2df60dca60cc325182220f441f91f90f5e56841b98517066645ec5034bb38f3e2a641928c111832281c1848c21107e1ebcb888bb2984330c41928c110f3e2a6460c8a07061215a40a0871706760dcc8df87a909da137429292012d62046c61480e315ca05643658331014a56246104c19864a5c123cfc32518221c5c0ad813f0672529c5038c3106c651743cf87a510660dcc15582a92b56389c0778c2896d3479c419883d018247e48ce891f89be568248ed267296915ce09f91c0864b059c54c8325140e467c61685172b421fe40608c03299a2eca0b3c91f123a059c2b9975e8fd35cec3fd4573a81e4ed20b3c325140e467c61685170666300c6188bb30e3215cc610855b2166121c3fc87fb100a47348d092250e4e4d143978c250db213b432c87e929922da4197814102b215042a191650152059c067806918322c4629492728fd330b461090b30ffa480428b80e3241a046417c806500d2019c60c8b110a52453c30c871124d91c9e2ad846d2e3515ce5d98c03014a2da41018263013e082475383851d6d0c96bac96f718525d5c610832518320e9c2c084af090e14f698a8f08864b5bdcbab852b0e4e2a648c88bb3180630c438c810107f602a461084870b0215cc614855f0962247448f91510fd202d404a8c25095619d420a86651fae4e5c82283250a791fa607480ed0a5646ac89e926f00e612aca4a4727adee30a4bab8c21090e49e43fd87f90a1e5d5c61096f71852157c2588c030fd21c5c8d086030abe1b4426284230e4d5bdebab8c21123a247c077856d0632148458897590b02121cb7b93812e6a0cbc219912916d2060c3228e8cadef306425796f700d63662babd19f185a15bcbaf80ef0a425ab454c95ad1832300c28a848d0b161fe40609756aebf30a48cf8c2d0a1e56843fd91a10ac24604601575d81fe478abadcfb502695d668cf8c2caeaf341c5d957558a52103ab73c45b0ce95a66b4c834f06a2298ab4cca5506b62c72176c17f02f60bb29f6c5bf2d313cae2f4862104a25b9a6eed3ed1e56070c6ee53ed8302073c6ee53bb833a4fb42fe5165a7760fea6acd1651ab21c32ba9c6e7062e14b48ae870b0b9e59e286bc07d21ad5d46134865f04b549be081926ea48f491c92a574f802e007405e4437869610daba6c10102d15d2e3408720ae93038cae1574795520a6454c5745827e1b4421b5743903a0ee41388277164d025e04b80bca017158ca625009866a0cf453d5007a00e402c33e9008ae83050444b889521b15cfe081910eae7b0ac475c408f811e1552ae2c59d2b895ce65db8a7d06962eaa455c0ff11552d5635c829096a319743328b9a969f2d545a7856716a22d5e292859296a35ce45ab8b4f0ace149439c859116b22d441dc573b8c060612b9ccb4f2e6f159c8744b4f8bee2d3a9c1c73527cd2d3e5a78f67a33e0ee225acf67270612d47d94f679e7e3d9c10b8f36ae6b449cb99d0d915d905260a48168ae630df41c28efca0a7072c0df8f289cc7414c731526ba4d60aac15a8f4aa4d73d54157902aa0a749ac829466d8cda4c722dec0270b7a0f7426183ad2e5f57f43005149805250148a490acae5b08a479d514da29a5482b95c2490cd5135633280b109aa1caab94c65b08fa1c5495388212e4f1f448e6928309d21caaa07c039281d5c9628b845eae47041417855a78ace569a2f8c59d0be2554636b870c88ff145423f95512e4343549e7571f8e3204fc1a9879eabef04fcafb571d8e320d34a47c299291e48f27d3cd712a423e9aa5ac71729694bb638a92ecae1f2114423884d0f3a1e5c3d783272e1e0b22b8dc665082a3fac72e5719abbe0dd25bfc4dd16fd5c5e2ae96898a2e495440287af2d115c5628b830924225682b89c4e908a95c4619b8372ae1f08f41b8570d80c206a2b85c1e501055c2617d9694adcb157428b95df2dc95c1e136833706e910de38b8299086d4a5e2939296906f1e9441b8831239a4b8e26e92e2ae0b0d848bd5703821a42e2b80c10300e6435a8dec30323795bfe8b5923cadfb421c7b682191fa55bee07b91f2adf30d1cb2d924a9ee314541e38f70adef44fcaf055d38aca44fca8f480b9dde574c76e47418e82202ab7ac5f122015bce7128efb056e3b72b78c42507b60eaab77c2ad05623a42b76cd131a22142ab75ceef06463ab28a6c2e1229944de2f891370356017c2854ea1add63b247508df4add75bac12582591d2d5bae6f582491bcd40f6636847718fd3dae81e8e3d1ed60ac47a5503da07a396c1578e6ca07b0ae4156903cadd31df43c296e7833a001410356e586065a529b2c30326c9293e28c8a4e8b2b1cec2ca53878ac24e1ab71c7f92dc3473482b47478c7609b43a356df80a24eca0a3c14702d15b7621084bf074e4c546cb47df81ce1f7c0c2482f826220bc09656dba90a3dec2ed80ef0ada1484096951d0cad3f8e7838fe31db55b66169829cadaf5b5c15982ad20655b5e73482a71cc15b560da81c71f115b4e71982ad1db50136026806eada33db473782ad207d41d66ec83dd20e95b3e2ed89daad9b106c23356cb84f209f45e856c9802a006c05e50a98d0a1a2c85456c7853a454406e812ead8b) (ReplayFast.packedGroup 6 0x84c73e8deb1d2e05e401d808d00b6076c9be8ebb1d960adc1558b7b1c3e3ae42d180db004901260d783b7033e085c0c08213009239f4259803b05364df476585bd009b054470f40498116035c0d785c5042601240ec8de70c0200ec046880f014e1ed4bb140498302022c06b84ef035e0edc2e2819f0c3e085c0bb82131bca39e402d81df2ec24ecc02483ab0f6e20442ff867b1d260e2c14840498892379467a8cf90b8a0e6c212863f02a23a242ff8e1908b620344078811022a3a3c3f9859b0f6a1d2c0268667075a01bc06886db09820124575874e811706bc1ce83b70b8a0e6c0cf81770302022c87d8599101a203c40887b50e960eb41d584211a3e13bc023806f0e7e039436e81d90ef3054470c46dd82a2386a2ccc1af0f0514d61c58b5489df13bc6c681d91b1513be0f081e91cf10e762e287792eae1df206bc1af01ae16641db85c5033e085c0c08213053612cc1ce84212e5e0eaa259c2131cfa00d40f68205a6fa3aec0a88ecb056e387a06bc1af076e17140cf861f042e05dc0c08213040a093c128824d01ae0a6c25985ff101e1ed41d58421073a347a259c67b0d12108c0f48e851d123a4c1be8b54884737ac76496e71d850e760f488d51bc90a6e1098d8b1b22079c01d8d9326fa05446cf82b71b11035e2e2839b00961e0c406880f10221ddc2cd873f0f6a1d2ca0284b32de24fb41d6806f01f60a6c36e863f0846144c07280d10e9e1d443e880d708a214d41ce84ee8f07171430043b78b8a067c10b818104263a0c75e803b076e06bc0f481eb03b2365477a8e9b00560f742f28599049e37bc04680a708425cbc9f645998bca0f7401585c52d6e05d431f93ee876f06042e48e82833f3ab42cc8eab19fe3abc1db81811cf6084cbaf819f03da079c6c787832e79067e75a85c507ae44240c6800d007e00d42d085d31c3a363c7588ea90f661ddc0cf4599830239ec10985992ebe3ad4884803f056e38722cccead035e33fc75781811cf6084c2cc975f289e5cb40ec8eb51d62363c74a85e50b7a5cf22ccc1811cf633fc75785c5076e0f5c0d782131d4e00ec9be8eb516f6174c758868b0b32203c3da973d1d5300b489d4cff830239ec220c213103d0ede0c08e7b076e33fc0f38ead2ebe3ad40a8844099ff060473d85c984263d120cfc2b11d520a8415f82d51d2a012c2f281c3033d110676b8e1c876f060473d82130076442475681510426060473d803b0b92363c70e87831d5e4454af28441076d1e0e10981811cf600ec753937d1d6a170c3c187b7102233fc76b4de98ba62dea67fc1af03b607bc74a8eb10bca0f7434585fe8f07009c10981811cf600ec9be8eb50b8644ec1ee87831d6117260c08e7b0c6e084c01a8d3b1d6216ecbb48ea70d163ab49be8eb52eda06bc0ee8e950bca17f4406880f0eee1ed40278de900a233fc040948502a21084af28e1d0b923ababb6c2132ed700d48845769830239ec79dc2131e755d9e1c381f305155d96029812700fd5d8e21083aa9f1b0fe427280808303086431b95eb1f1a0604b9e4f8d84323e3475a86f91d6d3e3631b95eb02a20ae47c6418183020accbb0ce8104323aaabafc2132eb317745bd57578f6a1fd41d5863f0bfd3e367c68e1ca21700f41df910b225957aeaf58ef6a77717949dd573d82a23872b9dc5050e0d5cd637182a0ae3716bc36b4ed7856e3aaa690d5fd0b31347e67f82131a3e50bc690971b2d6a055c0a78ed722421952b5ad6b51d795c6e680821519ed3b5e0a88ed71c3e085470c4ed78baa3b5c7659713857239f2b88c3d701013b5e1098653042a3b5c6c580312e213b5e0658ed6ae23084c10a8653014e02346f280c91daf3a243568e929a43347ca17821319fe33f473d8ead02a2055c0a78e1d224219542ea82b91d69347e9b38cff84265c4467f8d211a3e3acc10a8ef71d1a05440ab803b1c5e4b84053937d00363c7c85782b11dad33fe109821b042e39ec67f8ead19fa00ec0a88157014e4b8400d937d215e3aa470e82b11d695c461098ea71d8e086473e8ebd0076029c00d81511c3e00ec5bd937d0b423b2c151973cadf70adc75d56f784d63642b6dc7171085596e2899556a5230d1cb2d44e59fb20ef2271c4e509c6430a92fc76f109a1dac3eb80af24bd139e42287670e32139c8ce47d38fa61d9c94856ad8b960eb4401c80302e556ae1e392aeaae3137408f556580b602f2a98c03101015326955850aa4970d1ca2e924aa4d352c43a79268a98b03bc2908132a41b14b490654958c8a10b29dac3c708ee114a9cbd1850e5d4abe33292aea4e71054a62522f8a6e5c4a906c31f0269466e18e9455257a1854144832f0dca1c249be94ba8fb709ac1ba47898f121f6a8c8d5a3275545962b680ef0a425ab2822c3fb0032007c05e4d7d897242626adcd5b1a9e1a043458d7c9faf19747644f7580a200c4a984f09a43e045a5abc73916ad30c632c872e985b13b4954453d87ae0e9c241853c985309c49174c2586b6058230dc48d26890996132836e8bdb17b430d4c219eea162260cc3a72b99135e03484d698230e9c8064c03860e0dda5d9c5610a22466a54cc5250b210c961928c028c5b1754327441f8c5a107a503d571022d1fb690095648f3f521437c96da89631c5c25887ed23010c9638b879f15322ecc61688431852147c60c83251822))))) (q (q (q (ReplayFast.packedGroup 6 0x4f945ef47999d4627da3cac9f109a227ba39dc0e30b2b03ec99542cd8ac20b3208ec11d0e7615a42ca473b8282047439d879502d213dc8d447958f2a5b2408e873b1b120dec9eb85691af51e5608e873b26a615a48d4859509ee0fec3ca808d2a6e4eca3cac32f2a111e361e383a7082a573491a844e8f071e0c4df806915f11e0e033806b13dd1cce8fc960a859b46148c0411d859a0472333c6d126dd0b36166860f8e6e3bf21cbc141178a0d745da856d02b20a648a88ed0859b0b341ae8ba9178a1b8419987152e4a27ac8c9916501c659345df42cd86ba0b340a89192859b0dec39b82cd072e27a48a882991db50e5e2ae87370a2e454477695a11db61fec15591a123cd0b361bd8737065e3bb471993e1055243f476d42bbab421374954411d97825cc41ae8bb10e6e0a6408e89f702020c742969445072e04d43c18033063a2ec439b919b065e2c045a791091cb104765e0835d17620a645f986e10e325cc4199857f05fe379c3ca87990f2e05043c68761108e1ccc32c82cd06f60c6c5808067023a2fac25b851f0ada54840ac80e322a20aec7f081b11f150b365d88de70f2a468417f80fb02220a6439b8397065e0b342998ed70c2a183c309942b010e2c040c680670ccd3b5e384929d0d753ae628793449d63145c9d04eaf8f2e211c97d4eab8cb65c9a754c26d16a13a9e1ab94e69d2b48f44238797069a3a52751d23d108e1e5c74ac6e11bcd3a3e42487d7260d38b607d8e2c9d0f0ddc90f8a4e9c5b01a428c83030fdb1fb408f4e2981f2457a70fc1b31fd93876870867899ff1b9c18a8cfe9c371b9c30a83150e1d37a6032926c9bcf03ec14c91de840b081418f917e9b3f09e4b334d8f861e4c7a6c4c5270e7646a2690c065259133fe29287352cb92e1e23e8b8699f347343e8865b08fa4ef267ac51f15c92e6e03e920c971b3d3c7694b87868e2e12575c46f0c761c545754b858cb6497c0578adc96c3158c31d8aeb882a196cb938b6095bf09ac5a7442388462b7c2fb8b8c95bf467c1dc842304fe2bac5c285670cf6160429285930b22125456f8b8697231c5419d8b5096c31f1c2174aeb8c7619ec2108653233e0ee413f95668847108c8cf8aea95bf2d3c9fa829115be3b22575c75d0ad2520c5b083b904fe19ec3298aea96c32e441dc827f172a1c5432d96f914de2d441998341217204345b04b51a21a1cba575c63b2acd108e8cf92610a4616042b494830b2211a45cd83b9169e0a445d38b51016209ac2114adf88922d4432f8ba68f6f149456f84a50c26474c2b287090a0a1eda535c5192431166e07c80ad0b36059246ad3c326f91ee60bd817903f11ede20397550bb64c923d9c5050dc64b7a3c7c6e70a151e0ea9193590dc65aa23bec2f303ca34a23bcc10522060bca3a6c0af27a259bcb4e473f85124af426586150dca4dfca5d46dd81f658ea333cdbb1b6206c46d3463f8f2642fa300c357069a2d2a2e2c5a90dd616f615182f08b3743dca3e459985fe3b3a29ac6d101ce061417f878e89df3e440e48f8089830c243ef4425a0a636ca1dbce7903923a7a1cdc4bd096e15446bd420582020feca48812e83bf145c0cfc0fb2c5d06062438a6a82ef0cd48f240d781c64d92045c5cd0d2e1942016c213030200b47418331030200b4741819f042e022c73e40d1887a4a2a024c5d113b500b6024802d01a21104770821300764df47858151056e38a2068c02d0426207c7784049805a067c10b8181042601247418ef11d7a079c883404980922dec89485df219d012606885bb1cfa3a1c01e80491d1210f4053815702a2024c0468de5040a035c0d781df1cf2179412781750efa1fd40bb83d70c0105de1de929f23d2578425784a709e61a9c2334049809205da0fac50b05c654ea024c689070e16ec1ef80c71bca0e6c0248e79073a3a3c0fa8290873b178c2ff880d0eee09440ba404983be01221cdc1af0386012473c41f58d4a3a4a068c1f501a10a3601e914525c107d60fa881f1d8100b60cf82170302084c1db802d073603440fa8de91d8907d60f3912881a339f4745838703ea0344146439b805a0edc0c0839b2ec23a2c1ce83a51c320aa473f842509670adc74844258b9e1b140ab96a6873b05441db439b805a0edc14d8151042600ec9be8f191dca0adc716429b842637a2068c6b51d2500b61db819f042e0604109802d07ba05440688205840a44a40f381ed1b21081673e8177aece362a072c52123f5034601683dd076e067c10b818101a238646c4972d1c3d03460c0819f01a200b41db83d91d12084c10b8e7d0a6a3a4a068c02d07ba0edc0cf82172ebe0344b7d80d12e5a0adc6c940d19d965cb46cf402d876e067c10b8181005a03448948e7c81a300b41db912901a1035e1c382950d723a4a068c18104260edc016828b01170e2c7494049811a56bc1458765283100b61db819f03020124015802d0ef2022c10b81e90535022e10b84b31b2101261db819f042e060410980490bca022c73e8e970076076c102408b809217941db821301a206040cf8217076e012404585e509de011c0d785c51cf2077cbb080d70c8a0eaa06bc7b90e9a01bc08a87788117178c2f281af0b8a022c27780d71bca39e4747805b2766116c74486891a425bc206bc5e5042603460f381d91d3200ec9be8ea302a20adc70d408b8bca) (ReplayFast.packedGroup 6 0x467c2ba813f082a21bc22987672c45114e2b18717073e4684a46895928d20f1e36591e6873303e4a50432d827e045425180af065a5cdc8cf886f12c203e423e871716da05860b08964865b467c4a941618ede21343b587d70cb60d4cb3d8452822b0584270845f022a128c196813f067215e443a973729022202196c16109c2117c251832d027e0ce42bd944727ce1cd4a408324865b0584270845f027e128c9f383990ae20cb21ccc13f06725202196c73513410586270845f078e0454251857510fa058420a8563027e0e7c7bd84b11321058608a83c710fa214c270845f027e0ce4251839f07323dec4c88661015e05843b380c10ede1e748d087a5109a267c38c85612c864aa419691692b66170c30f86470dbe1b6c40a4661878e045443e84e108be04fc19c8661123603f417d88ac8cc319ec1b584a30b6216d401185ab288e0c5c373899f0cde196c1518d652c260c1c46245578da246ca270c3c7022a138443e853f8afe12e42b484e782824262180c30104f60dc2270c57f288e0dacb82445f89460f1c450811510b64e0c4528019003e0044011857b288e223c19a836b0b6216ac454866f06c6196c78143c789460f1c270845e89c70cec48a44e18e2e15742718339027e11e641884e106e6137cad087f90ff61e6c23c44e38e2e14b41cf80110046007c00c96b311521fe419d9187239a1b2c91e888f288e14fc8fd8843113d13862ae8717067204fc456919d0ece1e7423cd1a1065611ce15591e688bf0f1c08a84a310b61574239916108be1622239c13f06721fe406081610166218a22fc87108d211e499f8880878f045425185b10b6a1c5c38d83c7110a0cec991856f10ea1c9c43143c78aba1c5c2bf852d02024a8c1e387f90ff647348d088d9247a117c8c0899888bf0e7c7bd43c7a17615fca23839f1ef6245cb2c899885df15d43dd84e12a0104562518115078e0cec38b82ef08be03e409f92b92382240222fc7170676228428b89872b410bbe25c857b094615a484c8139022a0f1c38b857505de10542b18aeb08be43a4452445f8676139c27187ba85df12e42bd84a30ad242642928115078e0e7c2d885ab2712529c44c889f2e6e134c33788a5029a0bba227c6d9295d0f1ea5388a8822b16d42d8871b09464c8c2ab85690ada15bc1e3899f13322614b7289231b1214a44aa89772876476495681151ee10f1e25185b50b621c6c991856d0ad215bc38b844f132226048de891b1b1214a44b683c7074e11ac480833b0e2e128c1cf85b1003e16ac33292af0cf208445c882411fa9113e19d85b50b621c6c991856d0ad251dc2b785570e2e0dac1cc95a12dca117c3fc87fb0ffa201436c84ed09d21b7c36d87d1239a468492492010f5e1cbc72e891506e60dd433082f9109e21444bc89131a9a11b420a8911089e0314239484f900a1ebc1b987fd240249241cc8d890a52213c47988f508e6045495688f8930f1fe48e68e5d111511ce1e3847311ee047c1f185bf061a4b124bcd23d122a0c924aac337120d24ce2568e14922b1c6432d872e91b31b64373892306761cb2460c39f074615bc223489b85320cd481644a38946263243bc6e71265128e25189870e2a399cb2d887689471c544c4839f07461594a3486cb11361c8c39085630c6e25e422380a509462364ad8898a9137262428d8e6710ee23044aa8833107e47343d7945f122a1b9c57c968b11353a8e28f86e7254526264c688c112aa399c43b89890a2e56843fc91cd28be245440287af0ff6180c0c2968b130e226c28f8d889ce702f40b74e679cce24544c688c12cb22552733ce67131215eca234e67931a0e7c7bd89871cbf1c544214e43ad0e0bd2691ce3928ce0aa41568f5c926715ec29292a291833a8c48a8933130e16d42d186d70da22304b248d23288d230675189151182455c43b496783e25a92460cea3122a168c2da89330dae261c3688311073e00440738e671ce60c2c460910512ce0e9c4bc8e5f1c86029488b4e5f9d4624541888933130e1b442d185b50dae039c73380230546397a751cea3233e2622751c98d1266261c2878ea310ee1b448e892b51136038c8c94ea3930e143c72cc0e701f60bfc9a04de7abd63a0a5f1c357274124ce499919f1312147c4c6941311362f8c48a8d898dce2be25f1c39f069a3a8c7bd887695f315fc08692a28a9f038c8ab45498a9e152428548f78a2a494240ccbf3066e318a3cccc830cbe2f4a3c2c33918c908a61148818872f1e8c3c2435d86665c9208ec7990aba04741ae8333072e0c945e18bf51d464bec4fc884522ca46848c08bec872f1e642ae835d06660e5c5d48bb50e2e12443ca8baf22ca27a485a97250ff21fec27691cd234259f439795130e4a2bcc3408b4905060cbc75e47958aba5b048c043978f32157419983970f2a459447b8bc5177e124438a936c91ef0ccc3cc83970f2a04041fd91650aba1c5c2969445063a038c07680e9247259340288bef11f223dc012948f016a14e42268be28f2b15744fd89eb0e324bec3708491108a3ef49a291a10a1e479c9f289f50d961e521cbc79906660e5c7588bc4872f0bfc3cc851706661c5c751955717de0e5c1bf837b1dd91e668cf835d06662ec45e08bf315f215845f591650f312be6199919f17e604745f8835d17621b84954884523422f04b048b4f014a)) (q (ReplayFast.packedGroup 6 0x222a3bcc55b082a3facb93872b0ff213742c2474d900a4894067445f8b0212ac00c801f0176128c23d81150b4616c4327892d1126251c057863b1c25035e0ef845f0946045406b473f8a52103206bc57f125a249cb5987f90ffa4734924920101ae24dc287873f12163624a23852910d624ac0348c188e7f517c4a544b184d60cf48f840d7873e147c7bd856d1b1221aca24890b0a2e035a22fc1150eca117c485886b12961b84b92833309611c9e059866506b63ea456e4673a32e582a162c665058912b60578726858b196c48141df822a128c23d82c5128e12b4495960b0ffa4804339886b03be224c40a877883bf145c294839f0742362448581df116e1864690840c8ce7128c08a82c5128e11ecb0587f912961f44060928919f2224c273c33322f512b62c084a308f60f5c2568115128e128c00f801911da02f433992cc858b0454251801109720064427892b0ade214449382c510d60204034873f0afe139a39fc1150946007c00c80bb0e7e224a162c4a3022a11ec1cf801f00320c7422f8f7b0176224c49b9427015e1d342ac94471bda437c162890a90a30294469856f109e24ac139885101c6214c435852d10e208144494851ad66145423d885b126e1564428886b0a5a21c4449917b264636244a583330e264da44854871ad661fe4057966d1295216e28a839f1ef621ac2ae830900d2491a429c84f12560294469827308f60e7c07187bb126e49e4428c805244a572405888ec909f128499f48158cbe23b23e9c0b318491d0e2fd87428f7715aca24477981f202bc23d8fa916f11cfe0578d868e4f02c444546618cb62d42302d1852c8516f67e99001042e421a270d23b0ffa480428b92c889b302c4b0e44b18032007c2de41678eca059a0b0c50f0c090456251811502c212c433085b10b6a1c6c26c84e08e171464b3f44e18962058443e811512ba13843b28e9512351386258816110fa1c6425188a106a603e495c890089b30e7c23d855d17021c2c91d84d90ff64684270879523ce227c365946e89c34c8c2b681410afe1e54270876512b11c2e42d8795264615b443c4661910a267c23d85b10b6a157438d923b0ff21fec0608603030a26642b693231152191e09f94f48b7b02f40b645798dae15d66918e3905560abc71d450186c242e2270c4b9213215748c0856d122d12c6270831d004616d425882bf054214b41cf80110b62168c7bd8575065e445c36b871b08be16f4280815528e5140601185b5057e0a84280870b06fe0a646af457589c212c42ba8579063a008c2da82bf0542191c4b385c28c8f16c42d584e1096215e418e80230b6a0afc150852d0b4648e42e1943f299d170e93596468af30e7c7bd85b50b461b5a2bac39f1ef6138418e85b50a5a168c2ba85092aa115d62d884e10b5612c42ba866f073e3dec18e85b5057e14b40b084a300220e8c1d085a30032511409a904506d21c6c36b870d0a0205541c785bd0af211a4203808319220a0c2b78651088d16f61a5834d115115e62bc945120d105561d184b9029a05522bcc99b25e622922bac39f1ef60c742da85a30e6e15c636b870889c312c40b0811509460e7c4ae847b12ca1c64370834d1ef625642878da289b34c5c91e44b18a5a0454251801f003212c448794471b12225c05d9426896314b40b084a30b62007c2d58019096213842b894470dce362426c80bb042219e42bc84ad0aea11ec946457980fa1864a3045759af233a46a4945104aa2f9a2b8c333063a128c00885b10046007c2d58019123611ec2b8832525e6223c080811d0cde435c05e9451126515c6251847b06660c7400885b10046007c2d580190e6e185485e828912221d34447919328aa52ec33c873f046a1aea270c4b102c2128c0088023003e00642ba891b08f615c485e84e11246244444783530e9915c62518161096215d448d847b063a00442d88023003e16ac00c83250ae2223c08089230cde435c32d84ad1e2115d618e85b5004615d226cc737257912c618e85b5004612c427084d90aeb041437385bc89b316ac00c88b303561362270c01f0032040473944d982c2246c25180110046007c00c80bb111e51ec057847b1c0e37f4b3781bf037255b2258c4b10e6e0c740b084a30022008c00f80190666138448d847b09b2142408091d3111e1d3448844d9896213840b0891b0666128c0088023003e006449187190af2020c99f84a112261364447845f8282117a26cc55b082a11ec2ba813f015e1f4c98684d90f7515e618e90c489c31cdc18e852d002216ac00c81050dce4d1c90e808303521de409944b18a5a058425184b11336246c23e8d8909c2267c4508333170912c618e852d09460044011801f003212c42708325116611f413e8571111e040491c816f12460194054865b25ca55b22b8d47925e5138618e85b10b6a16ac2d181050dce416c17a44b18666128c00885b10046007c2d5801909620c9423e92f3111e047433780bd28a202c46fa44b1863a16d401185ab0032041437381a9292d114e73f832d85663b3a177cf491fbe08547dc4161822a128c196919f08a615eca23890f015e5aec3b587d70ece04fc38b816112a61054238856305dd058638b857b288e243c05796bb2e6e258423e816088bf007c00c8101017a05a2196c115065a467c229c53f112d0cb608a84a3065a) (q (ReplayFast.packedGroup 6 0x2ce431d8b46966f3b7474182b31c4929462488487166d0e4e1c996f321a20034a6c4393807e548c2d0912e85033d14141839314a20a047a1439387260e2c7774e6ba0963d847a782b5056641ac8818e6a9e9f412c7b082a720690e4e7a2832f07250a069ce810d02de0a042e2910094a35a645284f439e862bcc57a834d16093d261c68efc9e8b0e341c38efc9e873d0c1a8834916253d0e583835716393cb632e92651e4f488c9534f1993920e9c4e6456b8ad6147c8fd4f179e2e072c0e88f429e2f3fb40e38f589e2b02c49574f13869a4e82363c29f2d7a1b1cb544f0ba3424f92770c101025d3b5e3fc96729da71d3493c4eb1823a458a751c3750f4a1eb4739d1cd23f20aea44dc2fb113539b633f86871d8d399e15382ab1ef137ce73c8e85058e39fa4c6d41106ab26346f9834906aa2a726f9d61f151937ae09f833910620dca132c30704c90816296820492971b144a54d87a8d249c48f443e38a32492490092fd07c5031e0638d991be6031476140c7818e03240658d86818f36440638dea9cc717040e790ac9c7757cc3834e398a3e142a70fc7152575385616e850a9c27232ca9185c29c2341b47e9824d1f49381eb758ed09c0341b481f83231fa537f6b4189189b7718ec81c4db59ebe0aa47a94db1ae424f926d2c63b1915368eb0685848ba304fcae345cf8ba2173c8fd4d79801a020a66ed4a50e4919a60f082928bfb16ec30e85fd19ba19a26b2c70d12ce232a6afc03f032134e617d94aa96ff516495447b18e320cec1b991bf16fe1eb2172c2e50f622dd266dc3f92585334e66981c9038e336a669ccd303aa34e2027c1bd009d116e22d93f49a9b07746a24d4989fa13c409a4d2383de0642690c4b709f213c4206840f087a4b72674c6ad0c9d013e2f2804e992700dcaf64c918b8206dc2f285fe984b0f5c0434c19849257525f3c2db1a852e4635684ae96f312ec25e82a295e3578c33549078cba4a9a480c59d0b3e19c247cc48d0922325247ac4b729a923ce00c801f017123c62888af091db12242488c9288bb15f427c845d0aa9025604a80b891d30ddc8b5872e9197398c8ac8e3d056a39b2310c015003602e2215c3d70855081e3108251040d1e063738366840f4fe43c08206911709acaca436d9d0a39f41b68e8090c709aca5880ad2ad913ae48384eb11e2232c39b8b791202030c5c8849b11e61454234849711ea4f3c3fc91cd002200644768863010254aa275cb791202232c0618b91093623cc28a8469092e23d49e787fd24921fe48e687150ab615f41cf80110032517c474944710c602040348be71116043475188f9074e0f8c6ed84eb09d21ae49b9934506da36fa5f3c0c307460e8400f801902b64a4405c93de97232de448088cb17224cfc24688f29723232c4838b7912022e4447880c307420e8c23180a90afa1c5499f88f320b21fe48e6966d28be222c474810d288e3a8c431965b11f12e464658b91267e23ca5c8cb791202232c24687371e252de646585978186127624e85969197232c29fc019003e251c29f80b8920714ec31d967691db030c2be944711d248f447648cb9206232c5bc4b85823a45ea5bcc901092215745bc87fb234224042ae939311d92de62c48900919718ec31e88f5014a232a5b6cb6d12c209bc4784b6d84fe09ac4814af9811a116cab249a18d4e4e6241bc347106d2636a08973893171464943492384de248a43cc56310f106062ad81808f6f1cd43db4989805e5ab24c3c51b2ba525e619f900882c3156c0b0491b897a246a1d7c5cb075d022e311808a92ab08bcade494b85a60a7a336c41b0cd9245e1d18916928f519406149378456513a499c23727b124b61358263077124ae94a8d4c83470bb40d149278a2e530a491c0b129512476058956a923713f4a4c4917ac56030a489c561230124462b29568875f00bc1d7490b869e24723a8c4872d4106663a7875101821ffc9e940058ade15b48964003800a000c0cc90ac91b300f41e18443277210aa45bc5c72159037e06f90d091670ab41588f788cef22cc45b867703a607446da48b7916636c47c081d51f2122ce45988b7037606f46e548b7916636ec0e18fec916706e40e081bf1b8513be27788b32d4606e40e08f4289df22dc27781c5039a3e1245bcf271e4a074c79648b3836206dc70f48a58b3e5c6a450cfe51c89227e9ea8a49091228da44cc487090628ba449c5c71ead21e6238927290ef3c5c438c8710d021a1478a48719d8e19f4762478b8a5601e4097432d855a0cb2140c10d2a5d066e140878b0335214674d8ebd04923be240ac34525d91cc618e84a38a5a48e2162d39d053a3b4a08ac35b2571035e33283450e61030e40a81151126214408a894b0e2a0d1c06b80c310ee03dc25180af2572058c3b7884d25521cbc274957f058a5cdc47a40c3822a030c485485b88fa2e12061c115018623b22abc5610aad030e00c85ab035a007c40a80c3067e0dac25185b101660d7c1088dfd1c02094433c8e1090a700b4763485181ae467c08a892681af035c08a893e902b035c08a853f127d1c9e972964a895b1c549c2445f83a607346d241dfa0b24a443fc40d783be045425180d708be252c256847b0e2a2054979960b25761c9c1a387f90fa2214487588f111d24d1c479485188f61c9c47a48158e2a11ec44c87790cca) (ReplayFast.packedGroup 6 0x4cec1ba532b80d201ac4e9474788de1d1a3bcc46d0ef12bae2b18aeaa64b17a4b955149836a4522979c68325e50e6e2a0839aa62f070cb5c4e638052398a3dbd7370f6d4c3601e80d08cdb126c336453d897e14f22f8c5a90be14c1e1a4970e9f4f35cc7d352fd87ae5b721cec1c307391ece37287b29157140c4554819a3822062979c255282d37760328ddca05709fc81546eb8dd64b3296fd13d081d4b5650c833913754b3628286e925bd4b1e1848116a1d7199487552c38afa1bacaf752bd88b2142a235c41508d54ae613f924a92f70e841d1897aa56b0ce48ea519b867a466ca2f52afa24a0202951c10f03420bca94ec345150d4a4e28f86d525254a5607c8309115911ae23592c6a51b0a5cb09528984fe09ac5f65039868240e2943c27f0cc1474e1a291d2a3af475cb39527384d62faa938c22d052149b61a28ba89ab31b9c28f83151ab149ae38a9220a4bf0c24910d1bf06e613b426e92209d1f19947478e5ca4a331945e2865f18b1493e25b95cb2245491e23180c2890b18ec242478d8a2211ac3c65243868a0cec53d5235868a0d1c54251a3a346301419b8bb4a3470cf48d1522f86820cec6004f87820215fc3f590f71f0e0092911c33d0fb5487e1a287da920b24142758024a43309acab95207985e2d140cb8bf2a3eb184ca1c51f189ee142438351e58c2614a4a1c44cb862a132a8efc34513d547061a291c081af0d1433280d7245e39728cbd19713d2474e1358ea2a2d71b9cb915101a4ca45ac88051cf89ba490a29cc3030a713e1e7c3973e9e9f11f432d8cf91e9d470e28590e52e19470619d8bc0a3470cd45e2519d989a27e2180d6ff0601466e8b58264a32f0d141a089e889934d7426451818dce041418b975305e13aa632e83450e2a3aa28b0c65d068a3aa28afc5fb07cd4566ab187aa8987389477884c31df5380e70192071f65451618382fb14a544ee0c8823aa2630bec502510da3465682815c26b150d0b1e8158f8f058e412a883c23d064d3e1e2a881689b8b137cae844759b8a070c7c3411394d6123c089406d88ea01b2880c26d067a0dd287ec7a706dd43ee9568a7e890b12143484cdd84da18ec66e50f78fd602dc01250eb81624ed286fd2a7004d433e2768a4ea18f1ea431ac4ed249d106e20d8634a17b18ec2864135820604d284cd1b1185541a641192a6a0c3461482b4f5784de3d5a82dc3cd0cf14116185934299833304753c6e11d4d368e32e95fa996f1c2437186d6996b1a0c7fc4cb39dde3bf41c28ebc9957157438b8da298eb51743fc961709be13748e14c4d866e1f6a60ec33b2e2d2f7618b86e72d51011e023934e933326644cb802496a3473cb054ac78792465cb0b463f868218fa51ac5d30bba1c324bec20f1f8525ee23380c28e671ccc41e46cf97c62f32366c0e314d518fe1a28bae8a730d0428b83730d9a46f209ed6e32169009e01386cf158e18fc51a8cb70eca307409e8cb30aba45ec19992fb259e2e140808c4d0e3225f44bd8731232601448d5948f0fd614e4655847b298118fe65b8c4d0d9e2b1c3b2863e8d9f313465b813d282632ca366c5312bbd009e0138c748c7f3a5460e413d804e467c63a413b89be137431f87a4808f09fcada4027996e2d445ee400781f20d1c38a968b0d9a1b3c18487a50f4e1ea48df88ad01824a448d0920109ba1b7c09d813d2c4e590c400922d0c3a011c013800696a309ac1a287151d462d44659865d0cca32d424e8caa857752c43fc82bb2b42212c26f917322a540e68e58303249940ce13c830d00ce40261ba91bf0f5213b426e924e9e333c644e3450d8e2a45f428688448e87196c38a85630c761054b9387c710665572036c51900da1d0a401c5271dc1025e02e84f90aaa117404b43af90060eba7f7c4ef0cee00d48984191807606427f6c17902fe3daa7f5cfeb06120bec4e04feb96120bfc4e24fe58a2e491a765c6cb02a22b9275aceb51d2208547654fd59faa3d8a733ce6720663d4c15a90489fbf3a4c76d96bd22a238ce79182b91c65399e7338f5f055e4182125cfd1049637fa7eacfcb042a3fda7e1cfd32aaa4002230c3a107461184061459985321662478c8f108c113ce279973a91e34b4c3aa84628abf157c4784fb99eaa3f0410a8fe89c833ee49e38a8506a22b6271bce411c6d391eaf48ecc9c8b39147234fbd805a3b9a7dcd3c7154d391e7238f3c9eb712041d3842c9d6700b47598f5b1d8d3ace0168eb29eb708547464d3b806a34ec9be87088327082c104859f0325394e729969b222d3cd646a91fa8d2f085410b8f768bd7188c34b85ea9c8b3f0c79a82171eb5390671a82171c8136d6b6b8db51c893ec603e8619040139de38c813f06a64e7c5ae4e51a1921552724c2b91ca208547244e699cee39a415a82b71c8939a673482b91ebd394e2cf85a123ea0832725c2191ca5391e7f78fb09c6b392c723821b1c693ea6140838e9f23362c0db8d8c8ce712443394f8589224b5485a4f79826e454a7b8c4910d293d167bc8f451ee25bcc006914a9e8b3de4a9193590b4254a49094f278cba3c9a140c28106fa3d14141c28307253e069eb93e701e90e4e7bc83932426440c59b439387263de676e8ed1054e0aac1548efb1d06573c7124f71ade6536459b4f5d816a431a7acc5a50b6e1b5a7abd4b10cba3d3e41086909673)))) (q (q (ReplayFast.packedGroup 6 0x4ae45c3965917f9001e103836b000e0cc208fca1115d6283a003c7350a4a15a400394832b4e24bc95c833b0e2a24c41848373237e1e9c3d484ed09ba4684900811f27ca4fb2498d395136124be49789ab153e2a8413f80690c7636444aa8d9c925f0d1c38a891506125a2c94a92210f4a1e9c29992912342590c391822d04661a04b894915a656283a1bcc63b20560dd2003c0072aaa0cec38a89b306120dcc8df87a50f4e1ea427691cd2342480448a93e5158a293c3ae8abc800f1c54a978309000e2a8c13f8aeb0cb60de455087a50f521d748e69201153e433c39540078e2a0d1cb4592950f4a1e9c299965123421c8c498892f000d26ce94389b2aaab529ca27d0f124954cae3b6863b20571e9c8d093de840f0dac39a8207106a0c943f1970518bb155c62e47e3a90a03bc3f14c5d98ba1d5c56942078e6a1eac1034dfb8ac2544a51fc665147d1eae1b5856915320504292857b2cb20c94373810d2e0605a419987ab21e22c0c18483151a12142c22c8dfa8f5702a42b48a9908d20dd4acc87aa840f1cd4103932b2056529c878532b86d61e1450b8aa912822514941d44f0a664a52103c36b0f0a1c54103924b1372596c184837515a646fc91087a709da038c8d08e8723d22b04365875d2b122b2a103c36b0f0a285c5548941128a4caa0cfc3651e0102ae07d8335053242fc164832709ba13a4964819f2aee4a0c0558206aa93084c198553b80d23672a9bc27f2569385616f8e14a56b03e495a552f9356285c5c38a10a59b0ecc9665529953a4e161a88a7c84c34e1413094a4aa271c54b4755099b223b041ee8ec4a38f4e148e395b2aa03054448854f5a3424e12a73c563236553862b180268993158426454d5a9621e9490f532b81f20dd48ea87a70a6646840039168a0df4cac598425384a641ba171c2e105c5533e238848718fd2bbe1138aeea993037414e53ada362285a837d0771ba60f748374147820e051a99ec14106c5491e1d083a3248d4c5e009933c95df024457752ef846e023497752f3847a05d28d2c615063607e28adc00f004203d288fc09f23564b9a701c487163d09061208e02a21f0d446464397872e4bca106c21304191fde2dd93170c3e1fda125c24b1d7941f644993ad262d41c61eb84aea0b7014c887404f848e447c0274fd1806a5362382c04b22b51bd637a87052eca0fcca3c4f8f8a525d548d2905a9cb750643b295ae9c7b3e747e5825120f537fe15a907c91db123c47644259bfe10947c74dff9bfe06d48298f549bff36a40d98dc89bf701749d94dd19ed208647e842539bf641c41ef8dd0849f094c1274dfb87b20f6c6ea42578906121c597425384a637ec1268dfe84a7095c1298f7c9c1338247a582a91c79382615382b31cb5049606c812501e9093e7048f99049e3f22a54d4a920f1530e7e48f610432419aa60c52d064137e66fc82191bfd50d62e081cf286a398aa5dc089276538e625b8e38a9533f2c10c8f62a9433e0c0e18dbc96072c0c13396ca96072c0c593420b8426082aa4cc34d06b22aa2a47c57f2991523695583faa9174aac0b8424b849637ba9e7d3cf040151f60348ca4a8f743bc17951098076029488454798106021c296973e8177016405d4f2b81963bca706c77f1e55092e0628d948483092c12182411c1907d602a803103e951de2248c9187ae12a22e5c5cb005e0eacafe8c90a7f3178c2f48f9e877f0f5c1df4af18bd22bc49fc50ad80625d923a2c3df0739067630f823d0e8a5ba2000c1c9047a17042f28c91101a203c3bb8773033a000485642e385c6142a0fad76501060fc420181f491f3121c47c547580aa5c2aa39c59d0351519e11e85e50bfe1fd4b744c199832578c99253ff8cfa4ffaa32c21329c151861098652a8b3175c4ed5455981e2f3c0cb8b24a8a30f5c25351498bca4522898c3092261513e0039169238e5a2aa1fc30301f6460aa1dc213014d509e01894fe852b084c14a5075a0ea420a917d22f18c60cd46174be5a84e19745f25427998a197c5f9541b98c630bc1a48bf2a82f505c056941aa82f2ac40588a7ca56b04fc95a40998c52026c04c8210a1f343e42aa53efacb6009a9efc5632c854f6631d8aae8f0b4f7c9ec8785191d4fb655d806913614eee9dd8c7b0672314a9efcab7253b4a7456d53d9868e0d4c61e53bb868e0d4c61a5133813644ca6d2cda518ed456e2dd93ba9c9716848ad46318c621c6a71bc3532ab138d671b8e35042a392a9eac02d1c5d4b4603485192492480496853d3805a3bda9e8c21305214f3e018918ea78f1c54b2d53bd83763cba5f2c65b17c94d1682a9345209500febb59109007e04b28c2d18525f52356290881f11aa03929dcc35725f549d61ad87d30cca49d29dac63d0c8a31e27fdc38d1ff54e7e8d88c62a6c74d8c76e4d8faa5e17140d4477d86b258c22e7c31d020a1b9c6c797530efa45722b2c5650a4a361c2e7870ca7274e4c32e865b17954e4eaf88c80a6fb58a461b537386ae2eda9b6c8470f2e0b3a70dc7371c354b469688a6a8e8711bc3a1536984d25aaa966c49b259a534a9a9c66508e202c4a454391850e1cdc1c8446b816211aa7f0c38506fe3f829a7c28728e94d1e1c19345870a3fa29a1c6d1190d48d6aa4923515b12df6109821516fa3a0a9a0d1db13ed2c0e1358b02a67f09fc1358bf4a677) (ReplayFast.packedGroup 6 0x415c4f65099941648f44ff506f9ef2485a60dc5272471200e14893b088eb001c8cf873508ea306c0a88803144a30f4647856915320cc4830c52502a2257c4b0857b014a027405092ab1d2a4f1c1928c870dce512c71c83e92a01354e64393430ac24f1c8b48a25106620d48e6921b0649306e39a8475000e467c55b8c8f187a306c3ab8325062e0c545128b2701f252bc033945d09ba58f2438d3c7190d11d639a919f10e211d438086f9000e49c40a891e902a2200c0a085690af60cc46be809d014208cc83083211aa6518cb815061862a4f141b09041a55642e2663c65b198d40b64808876a0572bac0134d39986a3a54604476d8eda34e280ed6ef1db20ae473f4f5d8da2235a3ccd3930f313c2e3b7884d2c7d3ba632d8c73156237b4605487188ea467c38086f9000e38dc0a88239045a08cc8f48ee9062e0c544388d511aa53ba61b183551e023ba475f4d519b223b140e78e7c90e3097413e89c514ae2c54594955306a62d744388d509dd31a2c77f4edf94ae2c2458a875716513aa69e38ab29c6f467c1984ded8ac6143223ac735000e467c23a82390e6a001c8cf8569153211d41168ee71b263aec34080c51dd2116c6f64e2d946a2dea23ac4750771306e60d919f06c9354e4e28aeb164534e64d6885b143d306e60d90b92e06467c0038d39187e304ca64829917a60d248164d3982825c0c8b18edf19f3334467c937317ed33e61a88e95175511d6148847499a3282c1a689fe998f287c9e38c7c98b30d4c9c24c1ba33e001c60d919f000e3b7c62ace372a51306e61f8ab92abe3b7a60acc15155e1d0c5584c15a7761d0cb404bfd99122bac5134bdb8eda2554575d5532cb52556559835318711db65058353135911d613b8eba84eb18f413a95e723aa14ccaa643c7862e4962036c3371511001e036836b078e46bc052806d08ea001c2b4876d12aa520c5678a3b1482291c50c863b0e8e282413f86d1066a34e23a3c141021a05a40548746959f0c24abe87a70c0646840c28c5f27ca009a4aac76d235e11d40038955159e08e4575495580da05043b68569262a1cd454c84a90a4a11d4003857b021a1b9c0b4827f08b2142c5ed8a3b29fa2bac4aa8d5297b70c246688d0900ce0c54837476d8e6a15a40368a9908d214940a08475000e15ec927950117b61db436586f92d7a2ff45048a3b143209fc17d863b066a52aa5fec30910820c24611917118a51db6a3783a517fa282451d8a1904fe0bec31d876d066a43f25fec30917fa18ec3b687a72af92ff61b58c2318a60a6419a836105892f6e2b49483028215ec08686e702d254649d947478e8e27ea5a3c10d293643dc0b44aeb8c762bac3688b4724ba360a5a3c6d1030a157c5184aeb948e54ec6514acf9476009ca1f8c228edb1f248d091ee80db01b494b846906d61f8c41a852708ea001c3b695a72d8e50441b18a9115562a6c56a889b05321b4437c904095232a442b086d104fe56a41ba966318b11db641a94110eda2b3454d8ad504fe18ec17d8a938da252aa3b6c7290c762a443688721107e1ebc3b64a91a132317a394cc532362308a330c66109121ca2036c52508ea001c54895a700da26ec5208a1925aa04fca40406d8a4a569c3ae83092afa1e943d480c10fa24924900830915262b0c56780690a3201b46c992c914c60c5454d4a93a94e03e462c92f518952a462b48a9908d211d400386611476286496a93948cc30c24394863b2afa1e9c3e48603234206146c191ef0cc21b2cb274729959a529c629466195aa529c62f4475800e1cd43308527106a1f8c66686d10e522b6c080923922f64b3c90686f90e022d1c8a08279203a506423a4729906a0c948d88c648cc3198439480070e6a02945d3466195221ca40038735015715a45268cbd15320c242b1846918ca53ccb2d8ccd0cc20c9407d96950f4a1ea43c9879b0fa248040558a4f198e520c65446618ad22a640a0857b021a5c0c37381691c724cfc19984590cc256a41f4955a9523001c39a8a5f949a2b6ca538c648e530dacaa444e3868e4a0a228c65b08fa1ca2103c63b27bd001e003820706d60f1e8bd883506c1081e1b58569000e2a640a08207066214942bd83c72b4e1144373810d2e0605a419984591c72138c9ca8715004e596c489906113e1138e38a932b27de283a228d5a70ad2520c228833b04fe5a5c13f833b0e2a4e5427148e99eba523a271ca01182a0c248df84ed1d0d1146228834124d9114613f932b141e2fec7168c40878f15a454c84690282149422886e7021a5c0c0b483330152138c052827f078e1db475487a71e162f6a3e6d51114661a4e83093e48cc3017404b83d50b4e16a438d44e38e2a029408f830904fe3aa4474865b17791146228833b0cc2138ca2f46618676029433093951835198613f87150cc11146228945f0682138e17d884d0f5e09fc1b844519d522ea21e3c33b0cb6138c3e688490f4a208441987d706e21a4c22882f90bf214bc1e3870c94230c042ab8c5515d6009a180cbfb15d62ff2003c36b000e20d41b194110a4a5b1c3f182070ad224bc5088301152a2a4c48986d12906569c41e8a8f15221f942af43018602155c44d831f14bd2a4e5498a9519f22b16419891294232a2c2ab8aa4925f24bcad392b914212a8e368863b11ad284613f8ebf2cb225548b78bfa925f)) (q (ReplayFast.packedGroup 6 0x13743ac88332ce91d0e11787470e6a02ac39c87ab205621c431d81112aa62ff43928833107a51743f28185187108be117874701561ce43e68743155e4f6455c93df106647348b88a9c8e871ce439a85690a36001c3a38111015615ec0a087e31532520c92783f907e251a437c86ed1c7204343a188411a7231ea3a1c11124b208d43a191ee8f9b1ce439a822f0e8e04440558569000e15ec6478ab718f21c543f185631532520c23483f907e251a436586ed22d238e4419810d239a0f1491e8324845f1d1c39a8111015615a439c80070f9a1f8c54c948308d221c4575822e90e321c464747ab8ac253823a3c111015615a439c80070e8e14943d5913f0eba020497b805710063554373835506c6505c6f847ab800e04443a380ab0e7201943e680f90f56322438a895518722026a14813f28ba52bc3b3875909ba1e7499647ab8e7202ac3e680f90f56001a3e6cea915711eae032930e8e8f1d743f14729860e3aea330d49b27fa51ea08fc57b2a8102ae39a811f267e245439c87350e8e198405592970a4e047c2b480070af61eac0a6941106c61ca431d8ebf10123c02394c72915991eae23484a900fa01cc1fc840507e23dec24a941115222b3456a91450c762a4a24ac10509291d1e33080ab0e6a047c56d8c6529e646c4192915701c603bc66689132b8637144194661922a001c05592cf00a2050494b87350ad21ce42bd8d7d0cc20c068bd83012d060d82330c57b252e149c03e840507e215e69678051020245ec1b08495862e2f6a180c101095208143f591aa855b05448ab40ab8e6a047c2b480070156297c54c82ad143226ec96a827f027e0dd4a4087a71482468424a93e514750ab6292856900ca198418484c10eba55f415687a9227e480404081171006038c37691e8815702ac2b480070fc6520c3ae811f0602286451d8a4127ca1d1c41f8a090f5e5c22180c0ab000e15a43f18a9907f21d74292811f159e0544a2540ab8e720cc410980070fc61d7439a811f01550ab66668c5f148e54dc56a41238c7a1914565411f82a2047c180857b000e1ce42b485270246520c0a695a7130e0d8c198814f282235f40188233013a0ab4a4e813126225cfc07f94c9004a16942db8578855b00c4379831f28f22de46778d5d055a34d20a6c6e7020a5a0c8ab83170f9a54e40a6940b16f21eaa091c7390e6a0c0408f92970a4e001c2bd8915095201f403983f9080a0fc47bd89b301c604a40918bdb28220d8c8a889311bf62844497889b15292f6e373870d0a1657cca39891a9367047c94b80070e6a245425483f91ef60fc4202807901861ce418085270af6455ca088363136604c4988870d22f23d642b488aa9367049c37986f90a1635bc5bc8cef05623572498cc5d06492456052873906611f3602a891b2e7d1eae2aa86c92a45191e082831302610c0608f929722f64b3c22d84690a4e1ce400380650e6a0cc4b2c8301040a455c8bf807d080a0c948a0823910ed0c0696780a922f60ccc07180ef1bf64a248ac8374823f1cd4292811f0602191ca27833b0e2a26e449895a71365191ea978a1713560d1cad389148603047c003871500ca216c323411f8e2a001c2b487e324c2520c3ae83d706021eac08f833b250e15a43e643018e2a001c2b487e324c2520c3ae8065237a1eac323833306765c0c18046478612191a5b0d4f50f4d216e1a392429007014c02b90ec8fc71f8c00c95308fc754c498b8009002e0144a464647a48a191a3b6c7351449191e1b990c7237d0c166048305163d15969318820845f322438a822e8a1b497464444758a1a31c21e2cc3f186a4df4b938c36845f32240138b6118f9067e244848f18cd001e23a82f9033e306c8cf8569000e1cd471b8a99045e28946479061187908be003919f198e067c23a8e370e6a15a454c858d0aca04341fd845b0aca04341fd970306661b9c17c8c1b045e15a454c84692aa6191c31d8c7b179240ac87683c508b23c5463946478aca04341fd86e705f215a454c81410af635f432384590a1612f40508b468c8f1e6411c8f1c8acb0be460d822f24b233e4aa98235040e20cc8e692fb0e5e19745d5423585fe3022117ca0b144e287487e93e4833f331c8cf8475000e1cd40cf8c79156e30f42b18c8f1aa61f8c512945d1cee20cc1559168833f200c663919f0ad211d400386472906001c23a82f9233e4a543b686e7033e31c45138c7b17fa01a431d85650616367437b8b29046a08bc100419f800e11d48cf82f9252a216c0cf93d90c7603e461a8c6728ba2f6c73b419fa33e001c11c8c55033d216e505916f13591db61aa8363047249c2323d2f50eda0e64323932b182a4f6431d885b18e50e66aa98c7b157230fc6418563027e0e62995c76d0c8e305411c819e8edb1db451352f585f24a560a8812ca4e33c049ec863b18f645f661a87571811200e003919f0772331c2b48735276a194c4018c79156e323c38a93df106620f48e687cf22fa21e41928c81106a520c512953b18dd200e8cf8735000e331c32983b9276a200a286c50d180d49760138c0d0ac614345594cc7814a38da5edc0690a321d6415481188c8f554c6638bdb0e5e212c8b9864715622d7461b464795d62acc3238c38a4b3475451351ef85fe302a8eac2ff182545c682b8a7ca2df517450e8833040d43f641991cd219f) (q (ReplayFast.packedGroup 6 0x9a42e88a5301f204fc7c2815d018a34e22e8c5170aba297c2e88a6284d3145cad087f901822c1cb038a54834f27047df89c28303069c052832f0302205c8cf831d04d2059c5248acf9d2a333a134c31d0736467c18d831104d214d460f93e5106630bcb708bb08a6b05042bf919f1d2a14d465d8ccb0c7615b428f924f2a42481c7d04269828215fc8cf831d04d228dc9f288332482292a40bc181233e0c741888a1518021b768cf8c630dba2f020c0c311065e06047d8832484d30c44192919f063a2804886827d0c7615b428f924f1ff6421a0c0c1a7014a06041348517102e3c4c56748178aba58e2134c0a5063a467c44f81810aba0c6c18882f904d22934370923d069a0a649d488470ec7137c90742698ec60e0c1c0826902391d8e197939d053a09f43b1838d23d51d8e197923e8303157405287632c7206023b1c0a5233e0c7450b889f141e09f431d8a1913d61974a439264834f069c1888325233e0c743b189b5014a205a4dacad718c21d5c6674817864a15740c085d11d2a3fba0c0c18118a11d8e9d689b8834f069c1c1832f1df909a61348816834f467c18d831d06220cbc17c80a5136a0e343b1856d0a3e431c0d38eaf01c651340ac8ae50ef6152c05086ef2d9e576c62c8b4c834f06540d38cd91f4d2d36a8c807e936b467c18d831d06220be48e283950e061d8c2b691fb218e1dec9b54763936a44343b1902b01f22a5a3b1cb4d0ec64e2454a476381f21d8a4dac7ab136a03ecb1c90611d2a4ccc62d49b5913e26d44db8a150eae292a4dacd2d0f2a46c44da510d913e280c502879513f93abe7578e411e0d3abe17c855d221a52ccb1c8eaea21b44344d48a09227f31d44fe510da21a27ac9c789a6a21b4de4b5f47638a2e019c3b190b4a1fb1b2c9844b4d93fa2c1c5ff8a8b01f22d32867d38121b1431e8a8938d05393c062438f00a15b3bcc3478ef49f7f46c44d14817832e205a71dc1af1d9a3a9472381bb1fa236826b7c0a91add205e40b8f889c0b0d5ca0d4817902e507ca0c8fb7204e09547024d519aa23efc6c581d51d1536de6db90ad2daa4ef20d3c1a7285654842ce86e51c7536de8568dad036236da856cdc72daa3d1a830cccb0da24bc2815d183184d06960d381a50b520a92757ca791d5e294a76bd4b11dad3abe1338d388dbb1b741ab8eaea02b03f49b6921a9fdf2b6c4dd963915353f6e0de8d8c9f7f35440e481c71b353ec613e8d389bdb18ec6f64f8d91e6251a7c2c51701f21d8c9d74f5d8a2e03e490293ae9af3440c8688d7902653d4673f82a91d0119be311866e9e93145c4014d79802a35e2780c49115953ba650c8d0713f53b7e39792fb0cba29e2755c01f27ed317662e90549d530ad470c4e778be206a22c1c27d0b0539ce32e92ea9c9316ac2d8867108c138de035915e95272a4c932472781621c9a6b2c6cb01c63594099458384de2bda1f9c6f107e5122e2c1848b0bf63d426f8cfbf1db537167768edb05863a926cec67d202935be033827d1f09357624692d08e4f11ec33287269aab1be4b684d53aa42069c25b85f086930d5c1a48a188c0b18149324d399e923af2237c46f1d551e6633d87988e8b1a0c3a2404f837a013a0fac1e303e934d601b8f8c8003085400045fd8bc617f267cd51d19b533be0038ef699bb001c76e4cc7863e3ec265ec5bb27fd018e087806298bb0dfc9a34c5983e642b262ac31722d5306e00391dc982b110ca2c492b8ac633723dbc7b712552ff615a8e488bfb19f42fe453d884214f22f8c6e50be12f6e0038eee96c3001c75e409789fe025a5acc1af1fdd2b3e0c08cbc954717e41f24a93a3da4da2548c3e30ff9242e1a3890a906f0d1c41b4a5fa56e48f2520d71f052e584c40e4a11a3a627aa4d9c35723090b961728b58930f11ec63949558ade35f49654931ac8624be4198e731079245619d8c5892170dd441bc7a5106e03048e685330a62516a39ac73517e121061a18b4a9013143ca0a48038aba44323e6c4b70a3e470a3a1c13f0e851e2e08087f10f1643da3e0d67321aa59cc24387fb0f924c623cfc48d090e319a286c34b027e02b428694b48ec3074c0dc8e9e8e870d3ca5a4735827e242ca664697805a3c822bcd0250d2e3f6a286d2672d7511d62b18474892b06dc6db4007800e469a23ac3a70a221b449ae84c486ab01a4ab743018a3201a424187c0845f2d849c8414d8dce041418b82f2815709acad44007922a08bc3cf822f252e11a42938915015615a439c80070af61cd424a84a9060205341aa87cd0e861eac2bc876d0c7614347ae84748af32ab45598aa3156d0c06254814124de35f418044958e6a08bc94b8527122a02ac2b48739000e15ec03e8073290610141f88579092a3b7c1aa87610f9b32246098ab9187e1eacba247618e860d54aa987610eda18ec1038ee9272d1db661e875706491d865588ab70e8f09f4b94474398f645f4557422f815608bc39c8a27122a28743b68207106647348678a0a8733038c102422f8f9a15a439c87350a4a001c3a1913f045e03e43a38111015620242b1863b0912554c3928833107a1d841cc94832a3e0204071880314d61b9c23a4399aaa6056c1cc945d0789202611780f90e8e02ac39c800700ca31ec38a8c35277620223e6c22f01f21d1c39a80ab0e72001c0328c8f18f2158c61e94af28ba) (ReplayFast.packedGroup 6 0x316c63086d128da485a0b2c0ad027e415c32e826f108a2124425879d0f0e45cc195825b02ca0a5c0ca80f705e50a0e0ae811d0eca292c6318bf31c825abc8ab8717027e02b466580e30503244cae1883309be538a0aec55d023a0cbc14080f9275e1fe43fd8603014a057438a8b8129622eec24381852cee59f45df863b15ea147c70d8bc282bb15749d787f901820604b00815d07220ccc18c415d8aba4ebc3fd91a102ba2f149f28bf482bb15749d787f9018203e405694cd02ba240c63242818aba0474197818105060ccc1ca8b81014a17149a782808b8b27acb57915701c6122a140c55d17020a0476b8c508917181c5df4395865e06049a783952d5e455c41a80e300ca122cb3880ad092206645a1448b978a51c45f743959dd219cc52643578dce14b4082915701d217147214283865e0604141838e86931b9c29681052d5e20d417a85f11a890c66a1494c72c4d0b465c089b8823b467c08e42698c7612241ab826f0cba1b84834420786ae4d4a08ec32f0302081c052934f064a04746178c1f1762434c69684890cba1a4441091cd20ae300208ec207065e0604134934f064a02942ae849105a248ec3ff882706920e54242811d063205b2242c26f0cba12121cacbfb027a2eb21a4c32f04d2081c0c0934f064a029416884910a2e308c6d88c04863335bc69c42d1865e06049a783250922029416883190c760d244f489fd04de1974a439056869305048b18b85066609bc32e948725d90c665008bfb22ca1e5401342d1941245946028795185509a61038269176230bc38a8a97065e06049a783251a5a26f432e8849104e4a9c0528c1e84d3081c197818104d20b4418c934f06490c662ae831914f22e045d44319827a0a0454542d1872a0c947c682d1227e26a2168c32f030202841b48d3905a229e463a8ba885a309f4248855d0cba0a042458a8b111a2a3c3ca97012e662a52140c4910e2a2d444de4269840e2a6c5da80ad0aba0cbc0c0934f064a12441378c20840f0cbc0c08269269e029410382d105022a4c97d8849104e0c6469c811d1d2a31846d18c4e86333a5436e4281865e06049a7820705a2333c5f982ff04de2a4c9a24269865e06049a782d1014a09a41038a5f06921c5437080fb25b6430c5f88bdf0a6642f2134c2d1273e2b62103c32f030209a49a780a505a20a041038a49146e27dca778f2c840f1b841978181269e029416880a1170a4b3c8b29193152603a497d884523420c649a987891226081c6644789927e24ec9e58c568633009c4898c4e85030cbc0c08269269e02941688a4b17e64b3c8b28e0501520a02134c32f03024d3c13482d114be029418c83498e2a2a1456b8ac91dbe09bc793431986322f7c6f68bf086330cbc0568369136a274469c426985a2292c168899d133e2b64197818114be2fcc056831905022bb4134959a85030b446678cbb0c7612245f9826f0a5a060466586d106922d141408cc7194e12bca968c10869332ec5f98ccf035e0bf40cb8789198a15f46a9881686332b642b790c706d24e3c63142d185a20cbc0c082ff1db90b461978181269e0c6441780a50dc215741978907113e264c2b690c706920a641a6923d275247ac81a8845108e137c7f0811d0f3a1e5c88382d086931b8450b89eb141e0d2441149938e2a15744c9923d0f2a211401391a127ca29124c9c6e113d6284c1a48eb8920f050405280a122c62e1496791650202464c19980e301d24bec42288491096180c41391f9120e199c4c98995004e43dc660490789221974137927921bd20be18c832f105d22a61348aec905f06041b4937b1a720da417e904a86330cbc0c0934f1d5e0cbc18c857f014a05046dd890686330cbc0c088a7137622a456d8aab014214b4248879515aa2bb4077831904d220ba6ddc56d15da147c92790c71432293451d82991b75241e7ba814122c62e148c98f1301c645441c2890723d6317a789cf1323263dd650c889f0f2a291a789c0e322a2241c62f8ccd04de48fa483c55d0a1e1b449b786030fc21fec41c858512261244632482384de18ec41189069d5f056c1978f131d5d331e30c8b9b198e01f496e93a69e270cbc0c081af07253abe1b48d3983023ea22f6d4290bda058a18cc0a506311b9602891ab1ee918362d4860d0dca5542108d133042132de3448ff89197170c8a888ca8e1f32dc387413580e204d2479c3a10746030c47995349a5b53c41924cd98a2e532a62cc2ab04860c9a5a6c6e10a2a186a5a1c491266d19de33b8fd109dd2ce6248960a962f3dcc82e81cb1bc12a4ea0d8e05069a2f0252fca5f06ae0d645424a5fa9ae2b624e8c3570cba2a4a3c4d4890f125d4240bcf931f2a53a4b2245ed978202b455343f387e617b2302c2fd059107060e08e968ba3156c2ac80268a6b039c7f24395865e183a143d38915a906060c08737050e0cbc9b0839484d303bc89390ce834f5214b678f7a83030cbc17c8311063a0c6c0c081a7014a0e6c0a0919f04d217448cf8535064a2c3c585851714a236c229ad19f0c0a14d45a146058aba145c52885850ff2473491e8b39195517468cf89c1139e27444e4855d0c76274c30289be84d32c1c4e18b1b162e03ec493918301c64efc58c41a783020cbc18d919f0622069c5878a6123622c6a0d3c311063a0c6c0d385170aba0be4ad087f90182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb36959826584ca3d9c13282cd060617dc1a3815b06d62b7c14883651d7d0c0e181826508460f5c16687150ad2001c2bd876f02b215440a089a50a4a46f49c58a6700621e24040476f8606099421183d7059a1c54003857b0ede269429291bd1a1a4e2c53392d90f131b9c892476f859a2d3c132842307ae1f8c3b7836b0ad2001c29290e921e2164c2c8829113ca092c32e845b1ff91dbe211800727150c0e5a782cd04ca108c3c481970a22158438a8569000e0f8418186d12b7e20521f0d74927350c0e2b490e914e90b361b58265059a279c9c18291174e2d3c1368b60859b09945ba82cd23c24ad4181827f103a2dac67f8ba6859b0444132800714ee108c1eb80690fc63652132cba516e209945b382cd07720d2638c965684cb2e941a48a73059a0ee45b883e10dce455c41a80e901da14b419d871911be23847c38b4f17323974424884d0fae1ebc875826526922e2a1f0c2cd07721dbc3de8a7286932e9416683b916e21dbc0ad86e71482492a166c34916ce0b344f18b711d2a2e921a4c2cd0eca29cc1f08ba4859b2dc41a48a7322ca1d940cb8b67174a0b3491e434996e20d2407180ef032e1c5c48995c3106613748e68ba506a64aa221bc13f086d0d265b8915716ce1d5c5d2430f820a0c3c3738835069201f4a5e488da676476a3dec9e30eca0ee45b883090e2e0dac1988141174a0cec1b987a72342244c0cb856d0efa278c8e492208edf278ca538b7087c30f840cb93c713c50f8628f89e301f20f841dc8347061222b41b985330a761e9c91091a101c62b9433fc6cb22d10f864f18b7106a61c54188851f0ada121407c8b5d2e3e5174a57876f052e1ef43ac883309ba13a4426872f111a1b2c8b487210ac62e4c1f087bb01c6046c185818b023a2e8c4de8b4e87c3147c2b68485074a133c6da873717460ec433f867d07c22e2a446c3110a3e170c90e837f171914c62ae8dea865714cc298832a905f1574a5f4823ac5a04dc56e452f88f6145c972928489ab11ec1a287270a6214bc78a84e909a91e2e034966b091a2a423c4c0ef084618141eb89108c0b195c21e9436832f1e245388197173a18142b48ba121d22dbc95c8b9e8f13065c5ce856917421c5400388dd11b6050421181590072503c1998a9908d21e24967810101d202a487b8b532b562e5a3c4c197173a18142b490e9173e0dac54c827f0a4a164c21183d713c21f8c0348b551b2118160cb8f671739065e5b7819713c21e24538860507721d945b28e9517411816302833716a518160cb89e10a2e18143d287ad239a47e4859966b0b1649540138b8908f614c45cb95f518622e82302c7db16a5065e3c48a71259e45ec08080a90666065c1dc860517121e2c5cb847b103e0dcc1ba82f921ae207240fc7a50f5a1f448fc93f08f1714ac3c48a71020245ec96788dd11b649bc05a8b53235604c4097878b00fa0b4c0c5828b283248dc5b24605832e0ee43c48a7122f60ccc96780a911ba236cb35848d100a1ebc9128605172e49bc05a8b53235624b4adc930b06ed18160cb83b92cd61fe48e687d10f1229c496780a91742035c5a941978f1229c48bd833302021d945c28b65174248f414c884710961e5c8fc966b1712205c0c581970c09205e18d90d68f132e84a098b6e8dbb097436e87328f0f0fb41fe850a8efb03bc9cd41b59bc206d47d647799a8236040e78ce08ed31da480890190cfe406a3b4c7690d121a0c81047699b3a404a399d0970d0e1a3485146dd8d0a1a3c84e46739bba3662307cea91c4517c61578e8081e31484078424d84be3d04798824d1e4917b638a87788b8b3aec0ea8d928aef50c425a4485903e3cd2239c63d2ca50e56399961081e303c4ac743918e2a3d221abc0e31eb90cbe28b855d1eba3e1415b8802863306140134283947e27e2072c5210ef64f0ca6c80e4850314c43be416591f2059212dd5bb2c4d04568cf81148303149c09a91aa823b147c70d411583020cbc9a78115023a096c052876505022b5a12dc25b023a04543b280a505062b6c38a8765150e145c2ae92550ff247343cd832f15520d44a65872f196631649b14283823a145c3b28f0105060c64540863b195629ea18cc7150a2e157492a87f9239a1d94780832f0cba4bac39784ed066659f469c42838a2e1d947808acd0c7632ac555425b822a04743b2825b15ae0294140cac915b22a143498aa684b70454052811d0eca096c4dc89bb1362269c32e8485104220ac8e691f925d613749e6425b823a1d947c68115014a3c0419781810a5a5abc8ab85cf01c60d5c1c2825b095e0a04141826f1d850a0e554879515a50a0654090fb1505096e8ab96832e0202748d5419581f24cba0b2c8ed194a120c65c415d8142558208ac32f0c1e0cbc08e816501f205743b28e410bda1d9c3b4876f0f3a4684900884d04b61c543978281242e0454630819519710a065e08bf12e3e32cc9b182ab2e95045638a872f0cb24aa426e80f9022a485c6308cc3027e4cb4afa947c84b72fcc667826f1965059608e815d050602940b24195ae3e4d8c2b1847282cb06543b28e410e2a1b9c1978181269e096c4fb81651491096e38a86e72d5e455c071825b17be2fc45f5863b0da2244c2bb91cf1065096e09f8715015a096c1408cc884b71c540b241958e2a0cbc0c08c4f142a2f042b196af269e) (ReplayFast.packedGroup 6 0x15643f4881a866314a428f827f031e0cc48c6896c8663147c294827f031e01a4260418f92d2264485a8805244a135a0aac7152071008e00f80110b46445c19885b10b46194408e8eab1bcd007e08a834b233e16c42da801f0e36008c35b828f1f1a1864991856f095d008e23086a11c91007e0118141022a0044061857d003e35f42b780a6804700640118115003e0044a19834b018615f41cf85b10b6a168c38d818f02aa0e1c1c5944d0ae1063e08a811d002216c42d184b9031e379c211865486970454008801f014e00642b7839f0696007c06190cb0772008c08a801128660454429811c86970454061857d0b62007c2d180190caa15bc1a580b9028235f225cc2891f19124e2b086d106691216368816088a73b4476e82ab1df50e0e2e885888697030c4a38497248d022e1a5839f01160e8429680c30afa12e421181010a161bb437884930de616d4061857d288e008c15080110b460294102911702a2170a045c34b018600442d883a1003e16ac2d1842308a6022c33895f52c0602941048205023a445c0a884b481170d2c06184971182030c1a5849708c2213c211852d0afa511c1cf85b50b46193404593671ef6081436b870f02520e0a229c5b110260e84061834b084600442d585a308a619c4b0180a522f60474148911706fa5bf2229c0c3092e118434e88c08847030c7c68497122d0ee62758b6d022a098c08e434b86960ee44798f8c8773004400f80a7022a030c2be94472e090d2e00f8011014e14b4061857d288e0e7c25c8023074200641a591f508a656dc04183b90846245a229c52d073e007c00880a706963dec2d1831f0c2a1c3a1dcc0c30a5a0e7c00f8011014e0d2c8fa93e7022a16ac00c857d288e06b425c8023074256dc04183b9084704041c1850b0dde4b5a1dcc0190022020c23480c307460e8400f80b908ce1964353869f100e22ec46288871192077c45e43838b6a008c1508101025e05449b5434b822a030c2be94472e0a3e32132c02d1dee3ab45be8ebc834f10648908446832f065c53d8bc5068e2eda0cbc197068650720cbcaab068a2a72036c33900d904760d384230772114c08e831d090a09940cb856d01de521446a91652d7a4f841bf8b8d16ea2dac1a58a7684cb04741c18264890b108c1dc845304ca5abc0cb854f0c0d0cd619f965e86570cd414c83730f4a1eb43cd91f906564952229c11d13ce09940d3855d023a145cad087fb0c0646840c281970a3e2dd476591e6884746bc0d342cd81c633d20d3c2cd023a09940d3814108460ee44f392cf15da02a40cb86d1105a038c9d58b9524321d42211c1a7059a047413289e722ca065c1c1d6db16e90b962ae8b68834f047453b82cd13ce0e0c5ca82e5171e108c0d38196884712fc1d393151de10b9608e82cd13ce0b943fd91a111ca238c454819712262dd21c1c2650706065c08e82cd13ce0b943fc80c12cd2047416689e722ae495c5b54383823a0b344f38265290a56b43658b8f0a2a532c5ba42e5823a099485d96732cd6065c5ca95ad171d0b3608e82cd07060ee43b28a7716ea0994172857287070e0cb8b826487070e0c19c884087070ccc1668383066e5c0c5324383823a2dd2181c51f2bc10b3608e8b6b04ca145c1668e59032d0b3608e8b750ada147c863848505324dac2cc86f91fbd0476181876f032e108c3659485023a09942ae8b81059a58cc4ec43038ede065c28f84230d9652141c1811d04ca487439b855d170227641818b7288470e0c08e876f032e099421184532d5e15745c14453823a09946a3918688470e441324383823a09941dc88372d160ee4229811d068e099441b876f032e160421184d10d9635641c144d1877204741a3918704c9114e08e876f032e09941d7d6412909062e41b834706e504f6b698e92823b1dbc0cb856d027a04744d288d501de5214369915714ce59641dc831d14d20a7c14c84531c41047609e876f032e099428b84d114da01a4b3587fb0ffa468490092c914ce15ac071855d0e2a045c82283af0e4a0c240c59421023a0ee22b5c2650a2e1dbc0cb851f0cfd0ebe09e8a6f04ca145c2688a6d00d259ac3fe92012592299c24681110ede065c2b684b725a241141d283af0ad6512428f86e726fe03cc6c58cfb255d13461328517027a1dbc0cb878914de18042684789827a1dbc0cb851d04ca145c2ad90b30ff61ff48d092010cfe038c822818b0e5e299c88286cb23ce29a2397c2ff124d19fe09e876f032e15b413292030c031b2ca658a68858b1b2c6ac413d858a0ee409e878904ca474c4ea438393ae0d244ec42c5827a1dbc0cb856d04ca45943b289d70dc218044ec89d526620a6442582c523f259acb3989dd13be14741d89605090a3b5476d8e7f06fe0e0c1d781af1e8904f633f876504ca145c09e8b4b17c62d6a09ec67f0eca20743de82650a2e044438c8e9516920d4409e81670e5e2d7c3f180690e6e3682397c76f032e12dc28e9127113e1fe48e68e5d0e5a1cbc5b186d90cb20f2c474489fab42099240ec8cf1d2a234a33fc2650a2e1574ad087fb234219fc132855d0ede065c28f83b90ada160490180e3103a35640c5830700ce3f9240ec2650a2e56843fc91cd28be20143d7921f16911ef64688e9511991e263b781970ada0cc43be476f9cbe0992211c18b103a300a181d6371695)) (q (ReplayFast.packedGroup 6 0xdbc3d280c1015a589a00cc1830ad2001c2db81790042003c086826907f63e04ba7948305ba4a5c3be90f31eb2006216ec975002e220c96c938a84bf030c003818302fe0ccc12f8963129205dc19c89212e06229a12fc183048a24941a888ee848b0d1419d88ea8187060c4ad899d06f6267411e825d0306256c122871506e21e943d391cd2342472c6fe887b2442038c061831b12fe1b2cac3424585f6091448c40c38e2a060c4ad85b70b4a0dc406187a5239a4aa42768dfd063621ec36b92151d0e25aa11ec18302f205fc11e825f12b626741a582ef06f6568c16e40c386f6472c42687af06e2029406142dd8e2a060c4ad897f05ba155ca73898f06fb1b2c67a42dd8b6e05e4007817b0b4a05fc48c831b062a1b9c36b95f30df21bec37e88c30ada5124ac18db715fa578416e87868697097c4ce818312b608f417c817d02f2054411d8637069625fc9ef883f0f5e0dcc1bdc33b12750d2e0bc817d02a208ec2d985a5014a19440bc817d02a208ec326826502390c8e45988a0863737f443d965b19ea263a177d6d10df23daa12fc17d02f2001c11d8569000e16dc2d2825f0a4e146c36b82ee858315a42bd85b3003a169447a95151b0d08f60be8179047a001c11d82c11f7204742d985a50ad20294874864e85df456c7f6425f8b6616942c8825f0b250b0611e800702f205f411d817f0b860b1c0a582c0858f05e40bf8e08848b0c24b41887a847b060c4ad85b702f216940bf82451cce36d436b80ef10f60c240be817b1f8e3e5c7f8823d11f909160be817902f605fc122873d09de1aa437b823b02a215d2160c5690b66008400785a502b23e047ac865704bf10fc674423b847612d408e424d82fe05ec17d82c6848b05e40bd88c306961cf20c1c5b30306169408a83a30582060c1c4838b022a04740be817902fe068e7228f3302a20aa471a418383060c6c0c1824d03460b040bc817b03f2001c08a811d0b6e05f400785a502fe055c0a885752d4e185430c929f087a110c71f8f3305320e820c1c24d022a04740bc817b02fe097c12281831be5091612f824d034622bc12282991169097e12681a30582045408e837b04be22bc13182c106f6068c08a817f1cad097e0be817902fe060c17e82ef1e7a0a6412f88ea849b0b04126837b02f205fc188c1511b6909360d1817902f60c8c18891a504990d2e30a81f8849b045408e817d02f205ec4588183049a239a191c1a3022a04742d985a50ca20c8c188c31105d90c8e0be8179064a18f42bc41a380220b0408a811d0b6e16cc0bc8021001e00742d2817f06fa0e1c0d1832306961944192863d208e417c1538f76869700442d9802106fa003c00e85a50b6e0e1c0d18115023a0a24458818311ce045408e817d02f224241018e7a86470b041c3817b02fe3712160c115023a05f40bf83810b6605e42d283b905820d2c1918e011e96086488c8fce858300440bf85b70b6605e4010800f003a05ec2d2839f11d611841c68e6b0346242416082c688c305f40bd8e108773045408e817d02f23f0c0be8179022a047425a85a50b660e8e39b86508703045408e85b302fa05e42d283a3096a194439b838087470e141c043a1927612444a14381822a04740be817902fe3db481f8fd31f860a9c10a838118b90e7e0be817f02f640d47dd8daf1f150c8e1a58179064639ac1c6906c869705f40bc817f1f763cdc1538fc1071a3802189c09d023909a62b480072735081e3708206831f1ea490087a5239a030492992e32459030e139811c81171e943d680c123f2247c0b140819fe23f1c10b905e804713bc7e8870c803f48f4422879d069a045408e82992e3a0c9c09c82031d6100661898e128023030c00880190116007c0118269069602040c7839f12da257403483a1092e230423084eb0d3a5bda1d0c18f073e26041cf8269031e007c011834b12da022c0088019010254ac4ae806909060e8435c96f709d50e862308ddf0d4a13ac1358dc0873f165c011418f8742007c13485172b421fec301818f073e13ac5f1890f1b12147c0c28958873f008c1a5801f031e253c246826900d21574045801100320204061839f112e365c6cc8f5d092e038ca26943c831f063c1d0c01f00460d2c13480c307460e844bb896500d2123482c8805244a0ee4a9a80a92b7213aa1dcc01f00460d2c4bb848d20b22014912896504d201a40458011003202040618ddf092e2614275826b06a90d2e061839f23c909a604580c30046127443e88850116007c437818fa3a613aa011cf8d031e022c00f886f1102008c134887d0922582c40287af069621aa134c525014a362443a8867110a09a42754331815a096a0c7c53f0046007c0c7899b07722db4198442381ce4b1a1dcc487014a260a198c18f1336007c4b0960b100a0c248ff418f831e144c19887e92c2d0cc619880230b62168c052864e86630cc40c784bf011659240738e2e8663008c052863b1301063e011801f073e063c4ae899128de1b2c184957d0f4e46846c180a51301063e01180a5003e063c4a9855d06125a4a0c7c5172c2e1ffc4138805244a1fec8d084910662007c1cf863b0772256413f8f710d2217e432c897b0152034c6f4818e87730e7ca3786cb0e410d2eb8384ea866314a428f801f066225744ac834b129d0cc6294833112e6147c4ca899b0697) (q (ReplayFast.packedGroup 6 0x4496645758022447a2b9c011291d15c6008948c8ad70044a45453f80221baa298c0111f0d13ae00890f689af004457344d180221eca260c0112eb512e600892aa896b004445544b380221822230c011281d11160088fb4887300449aa4433802243ba1f6c01125cd0ee60088586874700448d543a18022438a1cfc01121b10e0600885b8804b0044012437b8f923d6a141c28314990dbe2d295c0839b2c5c1b781cd039e37321b7d2271ebd0d4608a857702390d2e6a58e68865b37fc7b1431b9fd60bf4183830b13fd0c4648a955f15710bb61768311056612ca188ceeb05723a02177c2ef065a3d42177ce211c460a9c70c42ed8c1e38c2172c5d52cf10b1e7a38ff1054e3f9a15ec52d0e190ac61079367057a045415892bf02a20b1a16ec09f01460b02163c115023a0b1c73e8ebb17fa0acc72a42c7822a0474163821505ba2ff47e242dd842a0acc5fe8e4c858f045408e8e811c320adc75a42b18c4a167c9b3801b088610e422282bd022a392c08e81512d4e50bc00d82b10ae90af69b381151c960af4b22838b1cce548c73442c18022410215ec01b088605443dd42b18ade2de487c429187120c820c9c899146d029e1588eea8037006c08a8193022a047401684331e42045400d9759014d097e2d7944d0dad029e1c484331dce0544219950f056e38ba049c0a7095e024c6bb8d74831f0454089401b84be0e2c1c3815702a2060c0c7801b001a4344734401b871610cc08a811d005a361400d425f822a04740c184331d65093628f944d2bc20fb471c4245856e3ce200dcb79014e4b8400d90ae847b358c1598cf08347191431e8c50831f10cc0c1818f03460e2c18841a3822a068c08e418f822a04741c38eb283070454a1841138eaa02440a781571ca1030e08980c308e211ec65c411388fa12242488cac8187330c2438cae803b1b9c1b040198306007408988950032030c4368517048a063c07389570a3e2b94365823c848b00740c18113112a0064061886d01c6063e28b95a10ff21ff48e69201031e1654486418f82f605fc373810d12c60bccaec82f9066630b408d4113803a060c061886d003215740bc817b031e038c9d794b31eba1ff417c830b00ca492490088b903fa17e430a861912be044c4a6418f831e03e48c189570a3e2b943658517047b532c492418f8a2e05e40bf82f905fe15d448686cb05da0ccc9fd88028187030c0c1801d0a5a5a1400c8925031e157421b91e7112a20f48bf87e501c603bc3338956831f1b2c11e40c3831e00740c1831f11720be406188952d0a23bc80a8962831f038c00e818305f25a140c78018847b1b44a428956831f03bc4ab86d10cce1f9c3c882bd1249030e0c1801d2d0a00640be917b12ae0ccc3688963230a584200ec01d02a2030a00ec019003a063c19982450aba229c8bd88830a2e49543fd8603030a265c1be94cb1291063e00c855d02f205fcb44823d09ba063c287824d132d063e38a9187031e46fa126c01d114e05f4441423d8aba05e40bd817f24aa5c64402825d0f5e0dcc17c83070aea36d436586f7230e07e44634205867a23aa00ec01902f205fc12f817902fe08f4102801c847b0d1c4a44205906e46d41b9818f8d960be42ba401d803a0c2417d818f110505f6080857f096e1484a428f7b22fe04bc10286ef0f0d030e06185b702f216940bf817d01de1b5c9b5417d8032030c16e82c701c608f40be8179049a0a441608882849b05e40bf851726ae532a11ec24d10d2145cad087fd100a48043d7811b26ca0dcc07b8909066608f216ec0e302f205fc12f8607049a24d4a5980ef10d10b1e44882c710ae307445340c382f205fc17780c2858f1c5c07180ef2c9a2272160c92f0aba590c751863704ba08ea010c26d068a493440a401d8aba0084007801d002e0dcc8ec87a70f5a20c44cc91a12c6a14ec39194b711050a46199833b22f6220a12fc53105ca0aac15a8e7e849f3a4c76d82af1e45093618488692d060bec484423d8dce57620c7d683124105de18a8292818705e40bf824e8033060c0bb823d018600640c7824c849f0b1ca9f424d800e0d94477817d003a05ec00b80b9049d063e0c180070042003c1348f81124a063c35c92970cae456a0c7c95f0b6605e40bd85ad02fe23bc33882930522415c32e8213014a08c44249441210a3e8c81d8f6912a2209c0f986390532122499c91491bad05de11e80c304be00640bb825d0042003c00e8017031e093442b96832d2e223a126c5f711460c2412e83710f4a473440a8888831f006412f80c3000e08f412e824d061205e40bf8377031e038c7b58d552a7d093611e80c304be00640bb8007030605e40bf824d27ce5a0c1b190351ec239ac15786f920d5093612e924b10d105de0bb8021001e09a47c080e30ad20934003818302f605fc3be86570d720b04432830924d50b0608686e705260c54179424d8042003c1348f8102ee05040c182c10df2001c12682bf06c10b0632b82fb04ba51bc21e82c10e2649348e541778042003c1348f81028215a4003817902fe3d646bd85c3252e45ec35c831f22810066061818312c6006449082fb02ee0084134800f1f02001c0bc817f26d61be476e41779242060c4b1800702fe25241b181768033060c4b1825f018608f412e8021001e007400b8019114e2414b4188830612) (ReplayFast.packedGroup 6 0x14b40f291992206455a2e7c15105d90ebe01a8a35061d04ae09583af01162f121d7c12b0d22044419a8347031620dc17c830706ea14b41d78e5f236a2ffc58c86cb0dce09fc38686150b9d04ae19a800718021a44631831722ae46e4071812b18b51b96a6a8bc08dbb1e943d380c1239a46845748b7e8d4315741a389308d3b44842eb82088d230dac00386912a8a1a72348c36b02b6065c19a836b000e1a444fe8a19031646d472f83070d96284c6ac89c28d3b001c6318939127a4a0c50a46918a2e03e4184934a866b5964003939f05f603f419f916d269a286417d80fd067e45b48ec88ad18be14cca5b83348783176c1e095f30f0d18362ce860c8acb11f42b284508cff15848b440e181c2009202ec0f3096e10e42b8805d0ae50076284801d217117fe2dd85e5038617fa2ecd0671f92085c7f9436f8bb20dba2f1c4b902d116fe3b486dd0d161cca2c9c4d71c7113ae30a86bc892716fc1ec85e32bfd0d360038c77190a323423a8c6c86930e94168d18b280d0a0e28f924e813b0274526408b868602b404587da813b0274512867f142e027451282d114720a0cb3988050f5e4672141c01f028221fc1348461013a0d840868169011a00e42b480070afe1b9c2928a990b26116c193802509d601741418d6d0a150c9e25e96c908b215ca168c09d144a21fc193801f000e09a40528039013e09cc2b8849327a20b447d94327864e0c942e785590a1e0274512833b21e25c62193c09d0692289204ec115142e0274192923d108a1e741a68299064e0b4610189f8813b285c04e855d0eca0b422e7c5cf003e02740498a2510fe291437386690cff26e4a6a89f88cd309a408683fb01d603cc04690ed00ba00922e7c669148a173c5698765190e474c5f645cf8a5a19fc00d85ce8cff1604643873d2c822f72334c66901de455a334c55d0cd21d944dc8b81142d19a651291d313f1198604683a2842745448818bdc8227084c08946558426394a1b7c21322690576109836e823b057408e403f842600fa08ac1150239194e10992a08ca3084c716464f84265712326d13b0239192e10988f08c93084c69d4639842650c2307c2132e85048610981208c03084caee428d84260a322dac21316f515161098b548a1b084c888450384264b4a25ac21321fd124e1099302871f084c918437f8426439a1b4c2130ea90d4610990c8846f08dc08e4187830e0472187c213222d08e611c811c846708cc08e422384460472112c225023908ae115811c845b08b408e423184620472113c22702390296052811c8143028408e42218442047210ec21d0239087e10f811c831b084c0c6428b84260a2a147c213051d0bce324811c850b0a1408e42c78c9a0472104c2130ca906260c4811c8347192c08e4177842619420b3c2130411024e04993e6813b467c00fc09d003e059c0bb8ad71492045408e873518c105de00f8325013a5abc6648c610eca2b5c08a811d122620cc3cd874317e1007e5f8809d02ee068c56b9165003d068e04e8115023a1434630417794922b3c630412388722b9204ec09d199d007e00f8cc8813b322c630873d0676048c524809d1ae635c48bd8ad723760c9408291810dce0c5c8ae856d1ef60bd4a6280f107d651d204ec12314921cf404e81231492322c6308ad706c6492cb8f86e7251a553a091cc8b18c21cf41848e95064a322c4458ecd02ee3bb200fcad7003e322c300801f22f602761b081011916222c18b86e7106a45745ee915712ce440c163866905e5007e6678167278e292400f8c608127006c00c81230126323c3b68c8f0e2a1814643929722ae038c2b086d108d2570c3918bb309b620cc63787d10eba126463c95031901024e30280070af614b404983250dce20d404e91568257158436883470e2a5a3204ecd0d2e7e0e8c2ba809d0122047432993d281270bec07e96590926333200dc0930032511408180ff0a060c740968031073e04ac4aa854500360562095c31d025a511401893110a5a12d40ab81151c5a2cda049c7390256006407780ed063a045429681510296054c187838f064a0a3c863809322f2549488b88ca8127045409a85750ca6047425a8817095e059481b81a3012504ae00c831d022a0474296812302b60dfc1c2836928621b9c41a8e2d06a234cc2da8653224a15d2091c123259e006409591930e6203b407485892dbd04ae09581238c022adc091919f15ad15d605185748247180455b855d15b61c5418e81230c1e2b4c8dc95ad15520c94560834d1699183e38a86d12c9a5844071883322ae4734192949925f5048e2c08115023a228c00d8acb1e02048c329907927be12bc41e859923f249e456946018c020dac0958ada8c1300641d14605800e52147bd80ef0b321814b6746018c022a1c1a28609062e455c38a91b901c65a4456946098c022a1c19282fb0dc22aa4ba39307266118061b5812b80324b3c080857f0e7a14b4003826901da03a40468589004a5b7c91c920d0de60a4c5818d4f0255170e238935309d23c522dcc1010afe01440b48361003a58620a4c149004916de26b870c8b6b33f46a782151a6116c617690d105dd16ae3bb8e0c8b47054ca8d41819dee3a0c10d8ebc802300440c04599802222a20aec01102b9165e00886e48b1300449e545878022198208fc011023d15e60088b468aef)))) (q (q (ReplayFast.packedGroup 6 0x15a4003857b025200c41e88158852b4f9c94b831f21e61c042b490e91aa200ec2e4912f0626240400c80070076149c1dc84450ad243a404993e70de61c0418f92970af6442414a93671ab6142a14ac01507a644f425440958ad243a49f3800728c202542c385d9063e0a542e481808bb3006429380070af648e40968d49098202442ec45878de64b5a04ac56921d2518400c8605252e149c00393d10b0e00ec3dd85c9061e0ebc66380711202142498884a907461fac2ec95390129161e00381808a0b15a48748527000e20d437395330a0a0c4c0489461075e4f4411d45058ad2006441a915701d20c5c37381050e6e181487492970a4e15ec1d180110982161c28280570a9a12a42338901225659e48cc45d986ce4f442ec47b38a2e532cad086cb0ffa33d4900873a8ecb15b400480f30e0d1ce61ad88228b3352147bd85992d9d1cde07691568e0f05649db839e8d07001c6178c27278e2812338c03b0ca5194659784871655180663980af155d17c6633847118d112ee8a584ba8bd710f401e94f68ba7070c73c45b59ec61ae47b645b39ba242121cacb25072a1b2c3688cf5164514d62ac85348b5b3dcc79781c31b590e561ca8b288aa340f424696148a8b380c59245419572117c55944fd8032135c18b870689f7039c82244f180361512263cc3926662fda25dce092a7d1196232881688ab1f5c22a44658c5e188c11d445f8da219fa212c51f003a01721f6c05100490f462a8905b073d0e3608284b31fb10e2e0a88cf4870b1b9c18b81050a5a156428790bb0ff6180ca038d65098d0bc6086926f22ae1fac1d142dd85ba08ac27d84f10ca10b7611581e70a8244a42a8860102b105760ae82dd0ef607b40218d231a410b760ae877b096e05742ef84bb09f61b5c8a7419d8b7617940ce428f86260092144c28904f209f46434289964609fc59f415d89f213c4144815d126e08ac79d840c851300ec25b84bd09f213f427880f5051201f486b81ef08190a2625b84bd007603d40bc84f909e21724b61831300e60e8a0aec15d051208cc2a8854102b10a26a6f8d1e82bb05e425e84f1014a00ec2e485b50ba654140ae41838f6617c20b6c2d52849059e32a81fe82cb075c22f40c38d1e1a0c7fe40a38e6e0ac200dc1670306006c43e838d071604540b680a30512030c04695272a6656bc0b283d303fa4a6c2f58de68187379ca7584172c1e188c06140a3830621f41c5811501460a3a0b6c183003621f41c2838d071604540b6917b0eca02d416e828f284e396c35794c3084a3d0a16ec3852172141c0b6816700360a240b282dd253616b42d9867082cb0a240b381830e7221f41c581150ca653ac018803d24b60594a5441678d72060c43e838b022a059c21f8de682cf53ac6f3415d813e0092061c46308ca0f44352867081471abc6f3401b8e6e006c39c887d0716045405184ab01863bca051c09f02ce379a00dc739070a0e341c581150d5e53ac0ae843f051e21fc00d809f01461fa43738433223a0fb417847e98fd23b7243fc67510fe2f9477c43ed87da036c012487f89223bca2c5c83d23f2162a282d7010745025627a8505026a0254233487d90fe04541c5887d27a521fe01d9465022921f608a88130b3e16d243aca51003e122459a4555a0b601fa1a8c3510aa921beb808574880b1014378947890d737e4705486788c209a22b3c56716ae0a52432c62904191ba63748fc28fdf00c401c812c8a5f1994297446d88da4a02374d3670b7919b60e78d3e8cd71b54a424641a6be4ac47ad45778c76187432087ef0cd512b649784ac896719b425b851d29a64b0c3748577096650e242bcf0906ed214e07c834706ee459c3d287a90a76473490095710e59124e3418492875f1eec1d745b7803216da089c1130449097e2cf825e909f123c71b48179f5e08ea324c7bb0c9118c636486308cab05ec40b42218caa08821c0c03b25dd0836106811482ff05fc3628380833b085c0ce484d837a519a37ac1f70de9208e05986651045210619d87190612039c910483780320504ba693770ae120c65db80b1186d207667e8d4f042e35aa40dd0db13e6269a2ecc98d0bb1205e046805b00491fa619282ff01391f9e003812b152a397c54b47e3982604ac54d47db85fe0c248ea93c718191ef6a2693708f7707b4bb642bd8dce0af23d9c7bb0f663a443ddc2b5054e3b623d9c2ab1cfd1e468a593592eb91e2667d8d0b054e34123becdf11dd91dbe3198d128e0f1c24a6087068edb2cb459893c7138d1da60e28dc28ebb14b407a475581f24dd23a8c1970622245419b812b15111d0e37c8734834b0b540d24735a03a510c71847338a5a45fa398c0070e4b2884505879514451a4678b8691039e3cf22f8ceeb0be23b3a260c0ed07465cfc260470f8b561dc211ec23d1a6d1bbe4c6958486d70b6c190432386463d4c1b590488dd726341b190931ede0abc821469183aa3c5a310d0931ede0ae473844799c663a4a1b5c2b91cc10cd62438489003d0bd60038a6102562c920f2c2b727a904ae0f2812b027e0ce438b855d08f1079609594a7000e0794095813f268107960f2812b000e0cd4a568bb083cb07940ad836b06c9079641a8317020a1b9c296812b0672056c62a82f516f201540f291c31b1e3584310830714ba339a0f2c105062e1b9c17a883518aa) (ReplayFast.packedGroup 6 0x2812158c715056220cc8e691cb232d0ac6b08845f0d960ab4b2c8a02855b1c5428f870d0a121b648f991be8327001c03c811303260ab418482fb2262465c50442ad800e496438a82ad14460ac44218a208563496415689ff0dc2001c51187150a3e3344396884523425844365870d0a121402156c715000e1f6c17f851f181e145c40186cb0e1a142436c835d2171064e1588192852b02c429740aba30e27ec50c855d0155064eaa4822d2a9204340c984bd1236028432a83fa83270544aa486e7021a15fc03c811302ae028405283fb052a4f3c0c942958a522c44a5d4193860601e4003819300f2001c14a876d055a0c241ca42ad939a272423a89d283270ab40c9830906990ab63cf848d060e1db20a6c871013904c60338069167a4414650407980f204c40a68113055a0bf4071812b000e0b3c1b386cb105a2afc28884c915b10bf68ab82ce85e3487c54242cf8256001c1678ad90a1e1b44a658aaa859f12fc2ab87e6855b04c40a682ad0256001c1678ad9154e1b442b0855706762a5cad490dd04f20bd2167c12b0a1e1b44a658e5f15550ab60958131029a001c071860715b22a9c19d8dfa847b001c39e41318262053615697048263044c098875106ce1b2c18b812b000e46e456a918715a104c6095941106c604c4a4286cb0df25af40a6965911362aaa0a6c12b000e2a5c8c387e2826304ac56a9659152901e603c8007191a053455a8131020a303c3ab8c3a826301e40038c8d029a2ad4296823d181e486c42291a108be3214a4280ef0df204c211ec007191a1c5418b91572372038c64295c308be137441991cd2a8e4aa20a6c079022645ec080817d047a2e6c0a6423d800e05f464286d118da144461d8913270e20f407187e52322157c63b40798032044c003855d00f208f48bd817d0666202417e82cf05e2554c2a8858b0e450b3e8bd833302fa1574167835918e246b46034359891a41643fd860307324dba167c8090aba0b3a17ec8090aba1b2c3688367059f32246068c6b0e2a1b8430d423d80f2157417e823d290a1b2c1678aad15721234a359058859f15741678c13086e30fa167c71506b2200c28a8c06847b1574404823d059e1b44606932919110bf603c811306ce0c5c36591b910120b3eaa98802847b2ab42a0848d21aa416203cc52d0032044c0038445059e0bf4546810506ce0c5c373883500e601e403e94d90e7a13bc077856d1ef656b4259824d1a6a2abca67823c85fb044c0808b9b02fa45ec0a6c52d06c20d9c18b915722065c0473b814c859f11142968113000e1cf4282917b020205f41998b9b059e121c17e92fb108a468422f95a3004d0bf6ad18c7a859f45ec19982cf0ff2473497d8c890f2a30fa167c55d24f216146448b2309be4bec17e88470f2e0b3c5e645058aba2ae427794850d9645a441991cd247a2a72277cab30a821b4441e91f90fca49e4a03847b074a50e4558444589de14142938587290a1b2c222835918f5161e6448027090e0912293c6d123a2111463d4505a36256b461f91d118710d662ae916906b224ba277c4ef0aba20f48fc925509be20cc060815b0ea224bc308815e89df13bc1568c092b5a30344898bf689df15742779621182513be08983670d9611162ae96730ff64684b0891e7187d0eae6e5920b1b4d0d9e18b82bc850320645e7910f187509ee222812e814f3b3c0538e2283cb079478f4245a16e14cc14041138dee044a11ac5890ae1044e3808235022608cc0c14235aa92045414d838906cd044e37b83ab07122de411a822102a209ec0894235875608d400d8389022a1bdc14d8244884f475c8ec8026877308cc2e743ad800e30ec9c48c8487571c04158836782a21bdc17642b582620414a6442b1aa9208ca14ac00706160c1c392427b84f6359c69e82b319e509ee13d82b5057233b213dcceb056e34ba122c1511c8a091471a423587121aa4158406f846a2872015c5bb0d161794025802b07ba17fc406880f10221ddc3da874b280a0eac1d6806f01f6109c978417d81de05f2136c43305ed04a69e38c84812b1b44a2940938c4a1c6a011c43f28c10046094856921d24f9c94b80190c0a024c136827b00220254004807100aa43cc2c180230dce1bc43c083b916b213bc8978901131a401a011c56921d20064049827b00220254038858327ce4a5c879805500e6015c13695330c0a04a4293857b20b6153467294172b4e119c28289012256008c1dc4095803204a43f78095073e0e8c60d427b803204a49f385270af6161c0968d49012a1302008c01904da04a42b490e9000e00441b2880b052601c403b839e8023001c00c826d02524f9c94b85270af6306c04a83a300220154879880b06ce1e04282814d0982029421f838f1039025600c826d0626027c282809484db04a4293814104d2458c91c974d0b721982094c56921d24f9c94b8527000e0c7c18b87010de61be400c9485012604a414a826d0bb209ec36887bb02825d34879941929423fe23ddc3670f765994a0647bb800e15ec6b490651b9e45340e18f988bb30c7c18b93e70df252142b490e901260a54136948504f61b445868aff22022d0213dc00705263ffa136c27b04da2bcc582855715fd0a569f386f9290a0c5c18f829507732ca45918b09077226cc57b43b992262c5214ad3e70de6006414a81298a4e)) (q (ReplayFast.packedGroup 6 0x132001c1512a9208ccaa4822d000e3a4c0068157000e000c75b400d800e3b32001c1152a92020411c800d000e368409e959d12965af478382bf05aa08fc7528f210b8e40bc3b8877f0006508a08ad549000e08cc9f04081800e054423c404d822a055c003869726ce05dc9f0400d82a2001c026800d27c101360068157000e08ccb969367010208cc9b3972d2ebe063c15b81e503265cb402641e584664d9cb96975f031e0adc00381511ce9064e11993672e5a5d7c0c782b702ae001c10b81511c9d063e0ab80071fba42ac10b902882ef0e1c0ab80071d6e064c749400d800e00340bb818f1a4a349c01881e505b20c5437e855483cb05dcb5e818e83270854766418f800e56940a8813c831b00c404683ec82ef001c0a895a508f105ae1cb911a827704ec85390a50d02407a0abc6390449053e27f85f3074104ee85490250cfa1a2c813412d9fee32d47fe412ba8c233ba094d5991091044e27a93208213467c00840a7862610e4383402b8c5205da006c02b000e0424ba98105062e457400680a70a5a20d47bd83ff1af1042600696bd00570034053811302121bec18b94d9001217740c682391fa2573c114877b05f21ef42d481ab0d96001c7908f1b1e1a38ec7668da100563a92089c11302120c5c18e800702a21bba089c113014e14b400c81511dc20c4c2cb92ce8227042418e954882134a5400680a71fa2001c3be400d801a04540538007063a1c2428696a90dc62f741a58115000e1c242868e66801b001c5ee80a70a5a044c094829f0d8e2de414e85a10b5e003427e96c7021215fc37a41298252044c00383228253001c109811317ba5c1400386ea8227029c8944109800e2f741b1898d0dd6084c31040a78a5a001c18f8151014e1c248fb813303e239a2053c151063e04b400380a70c92054418f852d0c8e1e446da40a782a24be400c8077073e029ca4f828e814f054418f852d0569028e1b48350805b00b43468cb6805b41dc3458ff68037028c048801b022a001c4328181007600b410640a3803604540038264805b167c187400782a2001c1c480a3000e0e2400d8115005a0bb41778eb3285a1b1415184bd031d00b6baf80a7044200b40844007aa92001a084c1e51f79039e01a9464800f08cc00340a7814e039c71882a91db1039e15582b71c4101e628f965480c315f495e400782a2001c094806100f21be418a80e7131a389c15c8f0481cf01841b14079aa92039c0ab80a5025202840958b7900f2044c0fc820105da16c48c786c52d7a1bb40848b1105961dbc3c3825f2a0e408a003d549044a04ac0898e8b2a9208e474685bb01ce39f4345812900c201e400380a11cf602940ab814f0c3e04ec0b5820105da019436282cb1d0a0db411f8a7d13da2edc5e78717065d05ae67b8cfb05aa078c14e829f2992362c37987030b5e1b24062850b204611746f2413b9d1639f40d781fb1cf21794426874107ae4bdc6f2412b8e860bba094c06100f205ac365813b05ea04a409589a319b2295209dc16b0276039c089867702d604ec07381132d3e1decae794d90f7a0024a7c416baa920ee409dc07901ce0184089813b0ea20d9477f8e9d1d7e06f417a81290256298c4d18c1d14a904ee03c87030de60a44030836b05c205ac09d84ff0c665bb20b5c7511a2104ee381914c82633b8c74482b31c5504a658a89c515ee57dc52b40e7aa9208b2030d54900c202841b0801906260b02030c07900c204a437c82f9000e0e2c09d82810262064c1d6806704f2215c0738ccb0e2a40ca09dd549014a01e40308129021a050417c813b066605aa09dc42702761cc42438a1c82772bac09d4193800e0ab459e4129862a0182055c0eb19e9025e30f884c80c3044c03c823d000e064c094809700c204340a0816b066604c40558a21148e474c4fa40ab8da202ac505873128e2121c0719191143904c65118a4b148627dc368867f04d65632030d5490dce04342bf851f1c724664369806102624ecc1fd41318dce4a4c0868019014a12cc0a889db2899025e094810d0dce15fc0988e390226147c8cc86d3047a552411c856d02820fec04b95070c560ac422c822d0d790ac603093b28533533c63b4061802a0184a4b41318252064c0038299055a2facaa480a5000e0eb41568ccb18b60cec38a87ab04d646fcad484ed09ba1b2c09887ec855b001ca76965a853304a4373810d0326050411e816b0666463428b855d2b425a243fc87fb1912554c8e691a10e5a1edc276898b194631ac3d88c448277145c6448b232b425c9403386350ff904a60c9807902760a640948c13055a4ccc64442ad827604a46098007191a01e40c982990f6630fa094c11300f2064c09d82990252147c15685172aa6200c365801d0e190ab603c81930276001c14c8c0f1d2a30ea094c00702524f1c60685170d9d0a665138007144627fc3708cd12132282c9d0884705321d8a09dc193000e01e408982ad0562292c5048a19065604ecb4a42b18226001c1588c2f01f648bca768c632cb6332c28f91770f4a1e9c3c9879b234242fc8ca86d90a6645d2158c55d23465a22156c2b10e2a596c17e855d0a2e5a2440186cb055a18fa17ec715000e5964341851f180248bc1b991bf24be1e9c3d486d909da038c8d092010e1a293ca2686cb182e56241d88c1e8563001c15882cfacb2) (q (ReplayFast.packedGroup 6 0x9cc13a92b5189104ae15e8569153204ac162c0a5087e18e40ab412b810a0af42b48a99033e0b1413480390e2a14942548341125231242f88c41207218ec5fc812b0dce043418983fb064e16221a0c19f04d2038c38a833b24bd0b1600d82bd0ad22a64008820d141a18ac514869313dd0af600d8651010b021412e819f0bee035c15e890b058a0cec06b8ea3033d0b160cf8a9f2e2a05f450642bd833e17dc06b808504ba0af46228bb90ab2143c1a29718857b067c19d85f701ae021412e8ea2810b006c00c85f701ae0af404282c507aa1a0c2b683ab06c64cf40ac84250626024411642c5833e0d0419d8bf8810b0af42fb80d7058a02141ea8682810b006c0cf85f701ae0be40c583150736006428f863f022a0cbc1cb86f90e02021467a93c1031e0cac3bd81d5046629641698460858b006c15e819f0bee035c2de833307aa1a0c1c982c5230d0f562fb8e5f01ad0af600d80190a5a1a448ab83170dce041498f873701de03a41cb83a10726142c82d86150c1a0af41ea90d10a62502a348c19f06c245eca0883aa86c3006c1b04683833e311460e8a2c8be3067c13f8c4887333de440a420d803617dc106419f8036067c06b86830ada31ac85d87fb0c0617c40c286070732286a341c01b033e035c63885f1028225340ac80e308c20ccc3038c6b02fa147c50d85172e4a4e8436c8c0700ba043404681688be3006c556819f01ae30cca098c70833f006c638869118ce067c2b5801114361a0c55680f90be22f1c34bc0af22a61994aa5419f803631c43488c670d062ab424e8c6f0c76067c7ab8bc68d23006c3418aad0022286cb9b8c6f01f231c48378bc686a72d741a98f0a8d07006c4a68867066617dc637852518e21a0c05295a704ee18f47a7856a8d07006c2fb8c6f18e2319c5e3801b0d2630ca06bc0d7188d19fe135815481af329c00d8c6d01ae19fc55f40d78d061c640be8ca1158a006c63692cf015225ac3e891cd2396305c8ab873717ae03a42c480d70ad51a0e00d8c6d145e1c6419d8683157e05044208309194248842b680e302b11a0e00d94a718d90a3e050828e8cff53545eb467781c637ea330c01b27a119363268abf158617dc38a8ac122c229fa328c73d022919362b58ac309aa29fa324c64503c915ae2b58c9b0bee327494c84a90c5710fc11e80a48ad7310c00d871718d215742b58abd108632640be8a2b2d120cdc5ea456b988615745c08c9e854b082c11d41ab85aa0a940d54321828215aa070c39f01c10a6600d8299090e261a18dc01b06360c8414f427b803214b413d456780360c6a273c4e7161e18ac32480a50ace1932324c62b064a2c4c58586490cba2bca324c01b09ce2c3c584862b064a09fc58988b1254e20848e692912c7e294c19988668c57139c2fb8b0e89cf006c58484e714a62bcc1a1862b0c91193600d8b0904e60cba273c64909ce18aa324c01b161227041848321063918ae589801b161224bc2ae8b070f62479c5c082f90d96294c399915108a5116600d8320889716e4315844b0b650d7e00d835e843708a412b821b08b1124e0178492825b24cc0ab4003800604b2129c00304a5191e00190ac805b000c01640a78006029a31fc0030ec9030e00180c2870b000c1c245b5800616d225dc0030975166600185988c6b000c3834633800621ba2d9c0030b6518ae00194a88aeb000c2ba4629800641d21f0c00307c1114e0018452865b000c1964625800638f2120c0030481092e001824a8c43000c795461b80064fe2261c00309851846001864c8c0b000c909439380060e4a2f9c00310a117760018fd48bb3000c703439b80060e6a2e7c0032de5171e00190528b7b000c40545b9800621aa2d8c0031af516a600193dc8b2f000c40b458b80064e8a2c3c00315d915460018f288a83000c7cf453380063d92297c00320c9149e00190628a1b000c7fa450980063bc2282c0031f351406001907289fb000c83d44f580063ff2277c0031bad137e00190808993000c84444b380064142232c0031df111760018fa288b3000c7b6444580063cda21bc0031d05109e0018da887ff000c7aa423b800608ea1f6c0031c490ee60018ed0875b000c73743ab80063bba1d0c0031a190e5e0018d0e82b3000c0ac43958006373a1c5c00320ed0e260018dd4870f000c7fc436d8006413a1b5c0031f050da60018f3e86bb000c7fb435980063e721a8c0031ec50d360018dd28697000c6d9432f80063af2195c0031b290c8e001904c863b000c76e430f800636f2181c0031f950bf60018eac85eb000c7be42ef80063f32170c0031fa50b2e0018fb2856b000c6dc42b3800637ba158c0031fd10ab60018dc88557000c83f42a98006420a151c0031f490a7e0019054853b000c6ec42918006422a132c003207d097e0018e0e84af000c800421b8436079211fc0030dd1006e00d8114847b18f40f2423980063bca119c00326d508b600182648453000c4be422580063da483d908120fa375a110c0031d350856001846484270e8ca4f420d802202720f8c50d0445044e88a92dd022644e20f2c0031ded064e12b8651091a2cd20c7c0031de90606001803b061e167c105826482ef000c77d415780064f4a0a8c0032d6904f600185bc822b000c77e40818c7201360018de6801b000c0c040078d220eaa001c00302a2) (ReplayFast.packedGroup 6 0xe7440682e10eee5014161838f04c9029e02686288113179414e867b051608aca1a85b4810f1ad408a405f8e361a44332876c8097012c024c5e5036e4e9201fc3a10e021bdc2e780010dfe1c0437b86f1007e006418e8087062602941cb81e50072052c0a9855506560124a4980890a12164402f8011064201a478c405f8656021c1cb860b2aea17bc20884b9039602ec232822104960acc30e85e9037e53dc3a082fc8093021c05283972782029c3bd930d00920fac02f85c70865022637880010dfe1c0437b803f072e00e42aa8087014a524c149832b0dfe021c052832f04960a2431084af07de0222043c28b0c1e0cba01fc019072e173c0a581530982004c189803f10d900064358933065e10dc000824b038e0cac3108029087e1ab4307822705fa021c0c785c1251e1dc43ba87770fe61fd497982211e9a11943428243280251dc860408790d60cbc000832b0c421ab430780a1087e071c1258933086e4a2c284808707ae10041f7898901130e5c1d086f70de2130c00c80890a16036414740878d5a2194904400190d60cbc1cb83a10062000404382b30192101411c40878d5200c41f994fe800305cc0008011010e2144084843f172105ce0008509126610dc0c785c110d60cbc0e483d7084e02944c481730eea1fd4a0084650c461a6431c862d098518e634c83970742052c0a9950d0d8e520c208443384724b0443a442790d618e40964001831e00c4499843710d60cbc2218c1519262bbc1eb83f905fa08e4323800101920884159817b0b3253fa1ffc20f001904b60968150839713dc2199136838f24cc6a88701038e0ffc18781cb06d10ffe0e881c5084d071e15683ff038e0ac20a3c013011a051a436c15907460244189828b04750fce2e694910a56500c1f9801901fe0632435c28b0461219621f950c839310dc0e4818e90a308e428483d9031d14161ae838707b21432280c4ef0a020f7426f4253869614141ee85408293102c1298010828f051c0a44821851608aa0b4c141104205a2099c9671abe04ca420d4a3002101d603a8010906312f42b9482d8d8e0452411c6f919e920860a0856d0a3e0564046805c8c6b15b428f80a687970f2c00845218ada03bc290931b0c69148e2918010903b43340084819806a536c6a6414da4c2004200dc01b02990a0600d828080df006c03745838036160a144c01b0511131e00d84c68c03006c30045458036151240bc01b1061007600d801c8c1f006c307431180360c420cbc01b032d0c1600d83048f33006c3cc43c580360f123c2c01b0f09204e00d93d89023006c6d2480b80365152404c01b27691fbe00d8d588fdb006c4c647e980365d023f3c01b2aa51f8e00d895e8fb7006c59247d3803622523dec01b11711eee00d895a8517006c145429380360a4a3dbc01b10d91ed600d8c128f67006c63d47b180362c7a3d6c01b18e51e7e00d8aae8f37006c6044793803631e23c8c01b18ed1e2600d89508f0f006c63e4781803632023bfc01b19051df600d8bca8edf006c50f476d80362c823b2c01b186d1d8e00d8ab08ea3006c605474b803631fa3a1c01b19111cf600d8c388e73006c510473180363032396c01b19091c9600d8b268e47006c591471b80362ca2383c01b14391bf600d8a228deb006c4ff46ef8036289a375c01b13891ba600d8b148dc7006c5fb46d7803630d2369c01b14151b3e00d8c3a8d93006c49246c780361cf2362c01b12c50d9600d83648d87006c5db469380362f22348c01b15ed1a0e00d8bcc8ca3006c5e7464d80362f42324c01b175518ce00d89ec8c1b006c55a45f180362ada2e9c01b151916f600d8ab28b5f006c54e456b803629f22acc01b157114fe00d89ac8a63006c64344a980362f4a22ac01b191d109600d8c8c87db006c61f43d5803630f21b1c01b181d0cde08e853f0a150ca69ed81cf0ba50a3602680a484531aa4114420b899e05620aec4b702ba444a026c441066e013406f828d0651013622083370466181415c801b0082036c22095232db22de42d786c904160134221876f2b210a3619b8441051a037e0ac80df0b150a362ed8337088200643888041099e045437c86332be61b5cb3c927f0d861e241cf828c86a715b405343418da205da172c56d02a64d9c2c582e5057305dc21b82b907d90cde2b7833706820cdc2b68353114a5d7c409804c86a7054c2e7833706a6450c026435383ce17221a0d4610d5e045219bc337030306040064337841e08b2193cae506260172190c06b0021087600d828b0439067e205801080fb01f400840b38e7214ec05987390fa649d429b876b09d2115206bc417010b4c74008c19f01ae004404285f71951067e00d8321033e056c1b295d707550c860088ac3033e00441908a310a2e312cad088050f5e31345ec43218022312c0be96db19450af6a30864884eb02a4190412ba8c215bc0118a98810b00446258717033e00445ec83372e0e24ac3d68c9723f2021459c80d6810b18ac94c4011810a0af42b48a99033e04ac13a801109521124193896f12e231245608c9528ba0d4ca5794ad10661b7c36d857727bd0c9e13a8011033e0c9c54f8abb06764e52193c19f01f209fc1cc92b51771004600d8011033e083450692b9135d09d6292819f2b4e15ac3268275170e083213ac19f0c9a0d1c05280f9033e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f048e086cb0dee053c363826b004246fc1b684b3056252ac2f386db0cc60a1432192c485cf318c1738aa70d9e0c941358bc0864b05f462d917b06660c0e36794a508bd0b9e36786e518c50b2e10e811f83de0f2c008401b803620b204ed26f0c11025e00894930605006e04b91a7013a047c13485690282006c088839b0b6249fc9bb810704d200e441b85252532080e03080bc813b047c13485690036047c0a081110b62036c37686f308a5007e17397348037006c00c811f061209a407188670666146c1b98cdd0f521bcc37c9201064e045c032802280370f5408f801b003e115438c809d0a62143c3ca83e1090e15bc3c9409d8036007c08f817d013a145c2b683d52b42532c3fe86cb2402147c67a91fb01c60e9482285951aba1c94192821d00f1006e22a82030f26047c2b487e310ce0ccc32683a107aa1c64134803905960c4c2b881091d1e1e042c480eb00350e861ea87190a4616440e485c30f01080e08f8109073615a40a0857f014a027c05182028597518440481e484070f54326866104c6080c165439d8e76134a1c7c3cb08c50e262388696870f077440c436b8a960f42053c68b014d0ca603283288427050c109435d839e41f21acc4bb05d9051e96a86ee8017002c0a342bd88420af203cc6e700f10d462ad846c839700f40e5434d83b606921a5c00f0c7d020e1eb808286430f5c1dd431187ae0ef2008c40f00210c3e20380108607102400842f5876a0042177c49b00210b861fb801085af0fe400842c38762004215ac3f100210aa61f480108547185c00842658c26004203dc07b0021097e1d9801084b30fd4008425588060042129c3fd002101ce039801084a314740084249879e0042121c3cd002107be2948010823f07bc08f882d021202742b096b1030a1b4407c87e115b620e48b441ef88aa17c408f882d021202740c281ef0fb9047e41682430be2115408f8109013a1c541248109013a1c9407c84dd245207bc3ac4195a95e13740ca411f8486115438a882d021202742f880f90a621f8c1ea8785027e50a4a2e94af0eae1d9c3ac86d909ba13a4192879d032a1c2c0328011023e18643c994a32afe1e02124d2db0c99090e121882d02120274a538c6512822514271424395a64a7456d882d0212596419286e7013a0c2438a88a324420dcc8df80e30f4e1ea42768cf5234248043659169149e158c008811f159507bea58864c805306bc08a831d03da076c0f78028836b16b40da81cf0929089627c953c843b18640084219894a004210bc47129c902ce33280b283d7127c008402d805a07920f3c2d905ad021e205801103ce07ac0438dc083d70f641ef8dbe83cf102c00890111b860f6c80741d9887657b20e5c43d2259072624c8010838f48041f19301022d070e3a5865f0ca106fe18c8706836f2faca898bf2833b009c3a1872d0e621e1c7538682832f036c0cb870d23324d6a0cbc51f0eb9064e107812c830314ac008416583c62f9a003c00702ca3c5c3b48daa82e73c3c78886811d8501b60368311032d01b642d806d032d032e39f8010810f40341ee901081030cbc19581d5031d008e011866100460204043828a8103032c1078080819705cc0658661004505d612c825505e905ce21b802303ca086417084f103ca0864011804d05c2052435a86608197013401186b10d560522043c1af03b2079c0f58029010e0a7a044c40d0021008e0658181087e0224011818081131ab404440cb84720cac065832e81b31284008409782120272044c257053a086c062867104bd012e13f85828053022435686a30d72025c006843704420cac2f9818f0052012a04bc089012e5cdc2528011222a02ea04bc089012e10f4250801101770cac0c783dd0a11025e04486b90d5a0794351867b29be02ec1eb8097044217cc382818e814f085c0534097861e0d2c1c482b50b76085c04b40bb8022445425382530a02112430e861b01760c3c15a8249264a1e8c10b96e881772bc460c82510595029e2dd884c811302240a480c7007a023405381790176445496e93510a3a5b2496f40bb82924d9c0f2867b0842013411180bb01b20e1c1b5835d0fee0b2a06cc0cb06b20e2c0ce830281770c3c1a58389033a0ad2053c089018e02342fb867b03f6000435e823b014e12d405240a783f6000411d862f018e07940a4803d0ca6029c1a68f8f0325029e05380cb06b20e2c1a885e52869029e1c3836b06ba41f41b440898d4a1abc044828b03ca02ec1eb80d901120a2c0f281730442029c1158224814f029c4108533005222dc10f87710b560bba053d07d014d05ce145867b06b213f41c585bb197a0e7440783030ee6087444985b48177022414580a50175054e154829d03860a8a05dc153011205241de81730b1e02ea0b9c14902a60ef404484e505161a9410f865703260d34312878282a700f40a440bb83260aaa044c149009a0a12043c2f9010e02240a480bb051611040fe40bb810e17dc04481150d5e0794352867b050a02ec11c83d7014a064a05dc0bb01b30d2c1c484ef197a20342d5821f056902ee05d845d0a8232f440787730456224c2a840bb831e17fc406880f0eee1dcc0ba8893014e189410e8350814f16ec115821f044a1d142224089810e19ec23486b90d621a9c154829d0546079426485e50b76022414280a7197a) (ReplayFast.packedGroup 6 0x6c2448ba906c2219c0c58a8a8607056c03c842119fe006c13f84890c76087418a81ef233233fc373833106ca0cf403681c906050cc6989929904d202340e49103254602f20c5c33d24d207241e5833e82b7011c03c8393003609fc1b980790726006c0ad85f90a4a0e7418a91990d961b9c31d827f0906011c034818b12920cc433488d718bd0cc65e28047155601b4198418b8a4a15a431d85630906011c03487150e3e20cc41e8839239a1f9440a855f03162efa1cec0790906011c0348155180a24245d4836110c6219c5454393866e01e415ac2b5008d062e18481c682b701e42b1818b0c76056a0c5c01b03160cde2fb80208317120c02380690a3201e4a5c87fd24920f9418490b082b7120c023827f0d2a20ac3a9835480f3011c03c85f90c2a087400d8069090618ec0ad802103161f9c2b180470a321d6c3af91a10f861c7c1f386cb074a0e9ca34873c831701e42fc821d0c2a006c0ad802107da14942b48483008e01a40c59249104a4ce4361418b808e14641f383e5074a0e9c08c92ff0e79056e03c8615003617e410e863b0ac651fc13786c280f3056c01096730ff6180c8d080790d9658441f6407982aa1b8c0238079030a1cf20adc56302b6055437183150dce1b2467f852500360fb43f3870d0c761b2c38f8833107a1f942af873d0cd216bca5886c282b7055437183150dce10840f7870d0d96158c0ad802119fe006c3f384890c761c7c419883d078a1f3c0e483cb061e0e94216415b82aa1b8c373831503de1c3436586c9008e121cb30873d02b6440c951835282b7055437186e7062a07bc38686d5096e59cc3fd91a10f92121c36586c9008e51341d2930900360fb43618ed7052a16bc3b2857f05de0f2c19b4155808e05540ad85f70042145c1f68be30d85056e0aa85f70315055615f80470036056c1c9818b003209fc0aa839d15550e4e0ad801b057e1b242d7839300420e761b08866872715740238491254a1ff490087fb23421f2428b82bf098e13842ca856d0a3e0e4c03480e3074a0b0c67a90fd0dad056e00d804702b600840c58517158e1b0a1c9c39d008d056e0ad82bf0fda0d7c5ed427581420c4c13a8c2086fb1deca2595cf27810dceb8a8020867f01940084303a12253ac80242b5ae2e0cfcb8a427b856a142a038c5610fa9011e023807102120082106d737003508160718065060501c6023837d00e21604032820d040a160413d818b06e5083600c858104f6062c0ad92cf02fa08340548bff090e3b4a038c04706fa006418b8071259e1ccc03bc0e9031901c6023837d00e20c5c1c9407180320194038807d00ee59ac246839f100a48941d583b104f62a848fe8bba876301c42ba43abacd6201491287fd249212341d0827b0b0e2a948fe8bbe874314540b083a70d960f9c2fc836687231ae4149437d808e0df441a858104f6062c2ad96730ff646841c88bff290a1b2c8b48c0486fb011c00c858104f6062c1be8835041b2a2c1068bfa8723160413d818b1cbe181c60280e306050df6023837d01c603bc13d808b09150df62c0804704f6062c181837381162ea213dc37300460df407180a1062609ea1bec37d0d921664303873c86fb0dcc01180a486f3006c132836c86e71b2407283730e790396290948501de15b407280de86e71b2485d8805244a0dcc36b8575014a01cc038848d18521ba21b9c06506e616bc2438ed3015a1b0a1b9c6c9259e05f4054873d21762014912820d0dae121c1b98065019d0dce364820d0dae05f439e90bb0ff6180c140c6670da2038c0b081811dc1083614092ce808f1b4c023802114222862023c20d008e15a41b98a0f0c562a621b9c6d304fe28641bc88690da60ccc1a388671355011e36980210aba011c8ef8a18867f0064199806d067e219c010433f8b02062c19f926d18090cfe036833322f60cfc13589eb231a2efa19fc2790a3e12dc036810d0dce15fc199801902de09ac8aa833f138653ec0468517100610e41be433f8b021fbc4f58bc50d960e4219ec01b00da0d9433a8f0324a2196c32e8bbc860714b41e342c7858e006a17dc55d08e508162d78a8b0317062c102817d05f6596450c42fb804214e4b1288050f5e12c45e242e7814a0efa102c2bf05ce0cfc10242e780420b9c4d5853915550b9e0c58021290a1b2c173855d23662aaa173c33f057e08161af83aa83170bec010818b126a08148ec418b8042062c1738a132c4a20143d79223177d0b9e01091d9067a4ccc4f5418b80420a340c5897923b200820c5c021051a2a940c58c5e851b4b3c8bd833323b2475c0138281814a15d4028802280431b3c6318021163609e41408c01245e5a5a140c02116361b3c1468a15061a09e4631871500ce0a04804428d98c61c5401086cf051a315c181828b178247042e180a5189d0a363678021163609e4173828d05260c0e01086cf163609e418b8728851b15bc052828d0516432c000825685cf1cdc3678021163609e46318715189e0b9c49d838d18b61b3c0108b1b04f2318c8e0830286db0bbc192c3cb061d0b9e2b183170dce006c36383350c764574b5485f90d961a5441d871e829f0a1400d402185ce28546318939127a1b3c01084e3154d00860a0857f05ce28543678309035e318c49c893d12761c54b2c965b1802316c18a86e7021a15b43f78e39053e)) (q (ReplayFast.packedGroup 6 0x236474b81131d8e0d7473e40638142018c00a807502ce031a031c0f70f720294070806325b9038607b82370192029411c819f00fa038400d833509223dfc3c88309146d038607b87b9051e12f4050823700f6062418980a503de0db41878353083e141c27f824302a222940bf80e12a0e168a0a8c5cf01b6114a07bc43701421ee41008075073e0a3c07b8227025b085403d40f784760b940ac831d01b60a9c1dc40d9890612343c840a78492416c00840a38546006a041c4b501050036051800d014e00d405280f7091a04b413587bd01b104b657d88af0a7a2bfc2cc8c2515c226fa07bc0f704d6564c57d86570a7a2bfa07bc7db0f62195c29e8722814f00d406480a7014a03dc135823902572bec2438b0081ef029c01a80c9014a151411c40a781460ffc0a840a39266079401a80a3014e08e206cc7b10a7a1c8c2cc86eb184a2b82053c68d0906123423b801b014e09cc0528b35093a2cca053c7b12e6e1f6a051c0a3014d03262b485230b21029e0c8818e8147028c49985f900f6029c09685030472032415940a784460bf2051c9330bf201ec0408239044203249f482b28103187c053403b831a509c0288212806b00d40d78081025a00ec308408382e639b4764868d1e3900ee0d78933007600d438080d88077020c01d812b1d3101e61b280788103020401a80a301ee1c04095c08324563a0207bc08101b300ec72340a3810200ec72380350102020c01d87011d31020e01d80831d2e071473c4083837206cc73e4081806a06bc0f8400d8326003201dc03b006a06bcb7a824a807706bc6948035835e00d4197803b1aa202041db8083006201540bd823b0122009425e83972812028a041c20f007635441978081076e00d40b2803b065e02041db808300f102060de81b11d1500ee07b80d9007600d4040822302ca01e207bc1af0b91036606c832e807706bc01a832f007644bc2ce80f702aa04ac0ea8fda82ab16842ce81aa82573a7c0dd8d9a81ef0cbc01a81af02da036611081bd031d028e0fa807a810700d40d782d5069a350c6a84035814600d47628ebb03ae020c6c84035ad3e06bc49980348147028c3b08ee5037a3a62051cec503823aea041c3872d3d00d6b4f81af01b2074c2e28035037a3a6402a8d091a1601fc0418181014606bc06c81d3037a3a646a285c481b35a7c77281d10372366c74f8055035200d42fa807b00aa346c68e807f01060954051d0e5020a350a03dc5bf0d7a006a03cc5d90041018e0f7835280c31b9c8aa8062808f099400d40218042011c03d807900ce018458e85f70036036452a80f9014503660308079008e01ec0338b1d0bee006c13f815509ce469c98992990526116c7eb8af480f7011c030807902aa044403d84e7004217dc00d827f01b24c4c14994271b21036603c807b00c2008458e85f700362954023827f0612214a051c39915e901ee03d802180420ad4030407b808e018413c830d01ee0ddc3d49201084603640718019014614942b4807900f60df406f91e881ef011c030830d04f20064051806c81b3011c030830d04f20064051806d10ad028e134886701c6281a03dc04718be214c552406180c2036439e4061814601ec36b804700c2008428b94b90ffa4804243855b00f21ba403381550dc61b9c2b6851f2cfa411418580f701f2038c0e385af289a15fc1548e3881b30184010807b0dae011c28b94b90ffa480403c84fb0dd1028e03d86d7008e0184010848700f21ba40338d9900f61b5c0308021090e011c0aa86e30dce01e40888c2503de345c68c905b24ed018694c804700f21ba40338111014612740e4801b184a09f42fd80610526370a030c04700f2055437186e70dd2019c29280a302220724612849d003609f403085af01f2146406c83a5109e1f143a4922881b301e4023811101460724612807b0dae1ba403380d9074e1cf4a3786fb06160ab206cc04700f21ba403380a3022207246128d9680c31274989810d00c20a4c66b40a387da01ec36b80790dd21d9405182190e8e006a051c07b0bee324203dc0a500f60084b9b801b0a4a0af4ad3876480f7011c28b80a52b42201491280790dd209c403380a300f60332051c0470a2e0294ad08805244a01e437482710516019c0888c2505f61234ae48dc10036125c40b407b8152207440b407980f601e409580a3003609fc02380d906e504ae05286d681b3036418a807b00f2029402386d70612337206cc07b00f205540528bfa814701ec03c80a502aa2fec0c586d680f701e40ad812b19fe008403d86d718a6474c5dd407b825601342b7815b0c2a0c54373830303de03641b69199061e027c0cf850709f213fc121824900f6526c1cf81a70146541c1d780bd0cf2451c2dc844b09d616cc5de81e102e90c0e095804d0ade011c0ad8cff004259ac3fd91a106060fb419890cb0eca0a54361433199fe00842ae86372c850c0e0ad812b031733fc0c5412b808e006c0958021216a1ffc41387fb234212440ad83152bf217e400d863d0e421b2c3638708857b0fb431e86c904ee3d3c2b28333015e219c2d7412b803618f409581e482b7056c00d863d03ca0af40958020857b055437182732e2a011a0adc1550dc601e45fd9737031501e603c87c1066e0af203cc07902b6062e15a802082b7056c10e81ef02aa0c0c4848c050bee) (q (ReplayFast.packedGroup 6 0x19ec21a41758cf653a20b9c67b29d50576865801a82a31adc00d414b8d6a006a0a1c6b3003504be356801a823b1a8c00d410f8d3e006a07fc6990035038630a801a81bf1afc00d40c58d52006a00bc67b0d8d003e00b800f2e2102c605880ad0ec502be0c286828103062c2974009801206848974061a0b65c4202dc0410471014e029810100fd0166057856a8097043c3c74041808200142b48313039208640f5857b05ae010c02582310bae542c0ae84b72246050405f824a809701040028219003607241708675000f063c04081e4800b038402082c30032166400280e100820b0c25b82a904b2001c00d84ab0526012c2be805900b6159c75d405b803204743c740598032116406281e71c2a1b9c08e82f6800f0014003801901c2010417a84b705520964177805908b21b9c02d80c503ce3854189826c80b715fc52e80bf19c50166021860501c215b402184cf01bd0016002804101c20b0c12f831500b2052c0a0835f0fda442c37c8f0680b3038400c80050086010416b82a905c2097c17a82c30ada12dc02c805b0afa0bbc414859302b21c4436391f080b712ac142824a80b30c4c02c84ab017a0a14ac540598626006402c857d1c721bcc08a4059897205d2002c31301c215b402082c305ea097c25b800505c20aa416b8259008607f410087d9043e0a14255857d00c203fc2d3882921c2016c32a841b017206b408380590a9103fe070856d0082097c1708259041616da030c57d096e050c0a58141073e0084885806122960d7c3638fe281c3072c2d280e101fe16840a8804105c20b5c12c804306ce04bc6a5823281c3010c0a8803d0572038407a41518bb6072a02cc15103fa0bac174805882a30b6416f805983121fc2002c04100b20bbc2be843b0bae00f40e58005096e05440a5912282a305442eb8231008210ec17082d70086442c37c8201000105461e1823100820bd425b805905de006c2be843b0bae001c17082d70086089c2b693c902a205cc32a8143224505ce0fd804b1f6e407c6e38f471f12409c3878e6280b3010416b82a90bae10ec25586b10d5a00f40ec93c9017e15fc179808d017a005c02c859282bb0f0c11d4151a732268434d823a800f010417082d7008606bc0b9804105c20aa416b825900860574021804104b20b5c15482e102a2010c02082d705c2335400381af0552096400d827d02f203120a8c1af02a21ae40038cd5018a334c0bccd571a56073c66b4151835e05420b9c807072206d20aec1af05261ae40a8c1cd0ef203146bf866d19bd05369ed83291f2103161719520811f175c0a84041818a0104021808f0b3e068c2cb40c580821ae408a40418082029483840418082175c21d83bf0642146c1a540418082176c047c03d05cd01060208079807a02941884041814a006428d8ae500820efc2d0808f018a324494580eb096e15ec2f58313051e08d41e9807902e6065a062c6b927ad023e2b4857b008610f411d803d077e0c442cf85db096e146c572814b018a127404786310465031621e803d077e4c34816801a8007060c001868f0d0e137a040c67d08c9010e3bd80430bbe02941df8237044608ac06282a3029a1b04732812d27922be412b8eb71e423c6c0408ea4829b177c02180a5077e0314115815d029a05e4732824a82f308ac04b415d8ef6177c02180a5077e0314151831304564b74128815d02f2064c73282a905de0d4c02d81ff0de615cc05f4193854609440bc8353049201d400840c583261b1c062413b814e0d4a062c193034e006c1158237014a04ec0169399034e006c11b80a503520794345868d2136385c73280c51bc106a611582568327069c00d822b046e177c02180a5077e4a640e481930bbe010c05283bf0036069c94c81c9045608dc9fa8876834f177c02180a5077e0b841158062832719d409d419185de006a0c6c6b90035062e1ca83dd0a4d062600c84608307000c1c5868509f905ee376817a830349fc9bb80bc82ff0994177811e82f71bcc0c1417580b202e2012c831004905ce0f382a082db4c1404441678b12118a0b2c0332e21040e33d829281ff040c07f828e82b700c4b8880132875055633d866082a310ec1df412d82761aec00d40f786fe055a063c6a50229025e11c8063014a0364246848317be09ac1974063814a018c04b80f70032025c03180c7051e07b408a86f901c104ae27b8507061d038615c80db0465031e0528063012e03dc18980c702560a8c07083cb017903860cf80e111b2076c096412b814a032403181150472006c19a849108fa1e44656827f07961c040cf8ec511b21a2476340f7822a092403a80c700b61c04070c011033e07ec12892dc812f018c17c80c901420c4c0528035022a08e400680f71a0634040a88b3508f62ccc04b812b0e020382095c0c901ee151402880730ae227240958a5a812f0f2c05080a5012d05460068d011a0608e401a80a5019203dc03180a1022a121c2388b3b0796054404bc1ef06a6025c03f812721e9054606480350472121c05280f70a8a003403182f901420c4c08a870101c201440398571139e2984095ce290255018e031821d00c6032405280350472054459a8491008d054611c8265066903de4618487117d018e03180f6822707bc18740f7801a0cba070c249002a3b146818239018e067c6c8865500b2) (ReplayFast.packedGroup 6 0x155c273408b807e017c041852d22f60ccc33b917e8107000400c852d259e02a40be8101036232ec6658b45063e04d4906917f0746019403e80b50f1a331202fc03f036245ec199817d04f20c1c02f8ccb06e21e9c8d089130041017e01f805f036205f48bd833301060c1c13c92cf015205041b887a50f4e1f448e691a12552117c36c84e9184e55dc18b91570e6e32fc0748578810700040138c1f0a9e37ea02fc03f02fa06c48cd855717d500fe01f80830002022c02f852d01de2b3424396730f8220143d78d9f14c6038418f80b315aa1b4430382d102c2038c1d280cc81df0004045805f2cb2474c72f8a7915022a0c18b84870f8202ca066c07d02d9022e02f80cd011603f41a391872cb2397c36580ef175d03f60458bef0002022c07e8383020a1fe442186d10f420b440b083a5005a2fa2082c00117c103f60008487091a11ec0138cb1005a1b441a440f185220eb415b829e81bf121c11c4083807e020c36580df01df04142968367062e0384099860481bf017c365948503621b4461396591995033600080190b31020e000803f0362020c5648ad90ac645a441f87af03622b64178805e810700fc000805f01060d1c0d8871529aa1b741ba88ff17be23ec2b19169231220cc41e84ed09d21b6c36f80c10fa24a443e7958102c6057c2bb95968107017c00081b11976158c91a8bf304d6223202fc1b100be1834041951706c606c421292fb109645cc07e81b1084a454c3284083800206c402f852d0f76041418b80831ef652142b680ef0cd653140788cf903660efc14c807d2a8604c2041c1b100be18340d8872d010619444228767036210941ad92a909da454a041c00103621b4421287150f22180c2af80df0e9619441ad85c280bf0004066805f0d2614b4243967309521fec40282450c0648943248083062e02cc34183850cce0e941d380e3005a011c0b68b770ef902ce0d88f7b01de0014021813080bf0334056805f016659cc76b87f901820f243da40b380021e6c70f87b280bf00040668019020a017c2b68113062e1ecc07880b303661eb2089c0cd2ce61fe40608d070041017e0899673100a48943fd86031dae121c3a1852d062e0e1433383a5074e038c016804702da1dfc032807d24fa136402f41138002009c85d87f929621eca066c00102261e7c24381b1023e3dec0778005008603342e983170261033606687f9239a15ac9dc8558823f16f400080cd0ffa49243fc91cd0fa21e7c243856b0ab2085c9dc87630ba6037c95682050741037e296819101bd044e00080cd0ff646843e4879f090e402c32285372c35033600096730f3d020e8d087150c8a586a01fc001036200fc37e853f0dde1c1c76b8632807f00040d88083149626dc51b803f08d211c42418a3d008e047c03289f704d602b4a58874f019900fe00081b1146e292c1a38715238e08e402081b1149600fc4fb819104d6218c07b8ecd00ca050ca844083810602fc40d82b281ff02e401140e79cbe280a041c0ff0472064482c87f9239a1454041811301ce215442c89bb134e12b4135882f2c7e010407b8ec11d9a1b6c36f8663006a0ea40a192c51d89039e11c81910a2a112407389fb10c2217c0ef882f0db61b7c2bb86a08227000451d89b1296227c207fc001090e28ec4d88347057627c207bc18d02a2053c0208c250c51039e1a180ad033255ea06fc105079615f4023802d023e1b9c18b91991c720f0206bd45104710316000803d06220efc2ed91e8818708040fc80552e2102e6000815a814b36840a18d9a813f00042154087800206fa041d579134e0d144dd407b8a3e0df201fc9f7147a02cc525402d83de0de2015c33b06720a1c0a34025984a094c2aa4003804a02e2000c0a500560b1402688510002055414582c5009a00ac0a481e903c200ac2108437031e08842e585088003027c000812100020b14015837f00f50006162802b000203dc03d4001809a00ac162802d010e039c001802d009a00ac1628421043616a42ee80ff0a1a00041b484f5035e124a016c04d00560b140a482730006083401682630ca100b6162802d04e6098c3be847b047100b6139826300060834328856f00060134162802d02ba1234b358805244a00fc0c580ff055500fe03292e8805b0b142b78003009a105c06b83cb0c96057407f823e80070b14015802d041e0b1413b802b0886069c00185050bba16a4061803f0796071201fc02b058a044a001c2c5005606ac001402b80561c0408a402b818a00ac08180c50056087449b80de8057045404180c5014a00ac162803f26ce177201fc0c5091e087401f413d8af6005a06fc48f0395020e05280c5058a027c0418156818b0b142b781cf01be0314052804d088e106414d82a481bf073c06f81cf03760a6c16340df858a037c052837f0279073e0a58114837706ec163402b8b9a00aa0e5c2c505560c8c37b832c838f0874024c249011100be7868ecd1d4a3a4c78d8df7048e00bc02441c58cf619ba0e0c67b20e105fe33d8c90803705fc00d41bd8cf612aa014c0290035031e063801a807f19ec01f41bb8452006a015c67b005506e633d828883670e3400d41b18bee006a0d6c67b050506ae33d836e835319eca3041a78cf6193a0d1c67b10210686265801a832f134400d41938cf65b9a0c5d3270035060ea9a801a82f3)))) (q (q (ReplayFast.packedGroup 6 0x1e6006800b0a2e2f8c3a8901704ce06843b6406b800200343d987ad0e4e1a4a01dc55d00161b64276870d05f2515a014c001001a06c43288791084a170c3a5400d801a00ec0058309022a208c18e400d80520034139828b065d0036005803b061200a40358115065e0c7400684690df203a2035c03b01d60064147800b0612087c06384b7072e045418e846505fa052c0c6818f0472147c379816b22aa0aca01fd4cb004100a601d803f004215b4189800b0612053c25b81b1072e0454197802904d601ac0a08211047604bc04b406b8016529c0d88a8500da5c5a01fc27300160c24011831d03e60cba01dc03b001600fcb1287f9100a47343d7945f09624ccc5f7403f8076002c999800b03622fac33f8cca8077000400581b1061200ec01f8063004e332c38a822f00d62cf4819834517d501ae0d88315029e49cc15840638016014e9c48020807f002cb1287fb0c060614b8a826b2e2e2fbc19d8020807700ec00581b1184e4f1c617403b80165894b8a87fb04d6180c0c28bae806b12f41474015800206c4b88945100c20144112400b801600d40358c25007e006401d802d006e01fc009c013002a08d201dc00b006a01ac073927700d600d403c803b007e15fc085805700a61b9c0108e390e32210c4fa4053807e00d400a800b00d6007c03c803b08b20d6403d80630199007e61281ef0afe0624019807f00a6005402b927f06fa38e4373801f02f60c6a035c001007e4b3c054803b02fa00d4032807900d6121c72f802680d700043a68382806b00ec01f803502fa14b400c8ee1106a48e4071807705f20a34000803b03620a64818819c806b008c005806b006a1edc01f8313014212e404186f50dce05a406640838002002c0358313007e050401d80350f6e02842f180a905820ccc383848700f21b8497d882f1092136c28a87d7003655dc3b74035800200ec2ae803f0282008c01a8313014221744e485e3090e02a4610826b137d01ae000800b007600fc2bf825d0106123404482f9013a116408686e701ae1c1c375848500d61ce46cc87cd02a201ec05e40d780764844b35409d800200ec041848d036200fc2968ee100ee035a044c03f0946000401d8083091a09740058089013a1c1c375848500d61ce46cc851f06fa05440c681cc813b00ec03c966b068a56d2044c9bf0c6601ac1838d928107002c03c803b007e07bc00d8089247203b404e80e70c66020cb0540e780f200ec07391d30edd039e00080790076135433285ed0e0d022600d800b00f200ec04480e701db1bac4df84d51395039e000803b0016006c04480e705f201e401f92cf02fa45ec41a80a90ba20ccc27380ed04ba01e401d8727103e0ddc34840edacb21db2073c00127e5022602381ef001600fc07392cf1dc220d4a0c814d008e07bc3bd95cf033e02240c684f281cf006c02381ef001600ec01f857f08b20274073877b05ba067c8a6818d02a5039e005803f017a069416d81890b1502f60da818d0ce50276000848708f628ca03bc1010fd60272031d65901cd01360f7807501d9002e0d880e100ee013401f800b062607bc1fd8063003602f4076c249038e0014008406381c201dc026803f07f602a4005814f0076019403184690e9a582a066c00100761c1c059c7390123121c045c7950041002e0008019007e008c018800b2875013600c803f020e042c14780230062006401f810b020e0a3c25c8091009a08b408a818d025501de01f801901164b3c080831f241a01dc8f1408b80020064059803b091a00fc0d880cd011615b49db80e90daa0efca2680eb047203fca288313046903a60d8946f009a034e0028238819b000401d8515091a157438385850ff247342428739003201e401f86332772017c37a40b3800200ec296851f01161c1c24287388117000401d8515091a17442c288050f5e01e472f921f13e901e604580790ddd022e000803f02fa01e43a1803b0f66121c93c8805244a1fec30192cf01520a04368806502c212a4069807d04ce1c6a03cc03f00f205f400c8101259e00ec14682f90e6601dc8624079800200ec51d87c1110615744fd826b00f1020e40287af1b3d01e601d9673100a1ebc243803f06ea0ccc13a403b836200ec525803b03621bf41678001007606c451b86fd14961c5403c8a3d13ee0d142e14079800200fc0868141011605c40d8803b0106290c52586e7146e1bf443d80b5016e27dc13583450006120c1d380792006423c0c6908c80f300040d8803b146e21ec373803f021a05040458171016a02dc0018a4b0dfa27dc1a2871504c2020c03c4003879607bc00d802d006e000a045c001036200ec0418a43007e292c38a810d0dce28dc43d857f066627dc2e18a3d08ea0f2c0f7801b005a06442858037097a15340b34083807606c401f810d0dce21ec0b4405f8dce04340b4403b807e45ec1998101259e06c4296801900be109438a808301163b848bf915705f2002c01d8363052e4bec423879710160b22045c00103621e448bd8333259e03b407485890e96170c3284083800205f40d8872d0f22006429692cf0152040418f8135241a01f48bf83a300ca1e3405a874a80bf000401f80190a5a06c48bd833302fa4b3c02f80830116009c59e87ab0e2a0c7c09a917f0746038c05a81b70b8632fa045c03f00be020c045831f062e) (q (ReplayFast.packedGroup 6 0x1400186cb00160444a6e81e5107a175410487cf0c4e188c43c874b0172006a002c0230026000c002851f096e003400581b1002a0d8c004837d0fb60c2c6c986f90df633848a681b4802b004c001800b05fe364c37c829c801303840a78003000a1b5428f800d03621eec18a820103fe00241a94013800a147c00681b10f76002c0348067008e1f6c0268352800b06c40068010800700340d88003000a0046031872c800b00340d880030f76002c2b68013000a0194034806704a21f6c8fd80a300460104008824906a5004e001800d001606c417f830b06c61fbc3ed4005a8de000467a80e3001a06c400187910ac6002c1d28005022e1d6c3e491a1002619148db84308027133425b800d0362000c3dd8041008618141cb8353022a011c37980a6801f0004322869d03c9001600081b1001a03641d280030f22002c1f187cb292a016a001c0010026003c001802d001601a40d8800d01b23664002946e8027000400a800f0006004c016800b00d206c400680d90a2e157492a87fd2402492401782f905da038c08c803707ca053c93d402f8002002c03481b1001a0364858878b01f600bc3cd40378002002c03492010a2e00346ae8119022e03ec182802f874e1cc200ac0010006004c0168043001601a428b800d0aba49543fe92010029003e0008003002600b400580690a2e00342ae92550ffa48040078043002b4b243cd848528de1cc2007c001001e004c005800300d206c400680d90a2e157492a87fd24024b2419685351fca1e2c39880e3074a5342007c001001e06c4001802d000a002c0888c25029e0154034800d01b2145c2ae9255100a489405080cf2e2202a40228015021e00bc001800b022230940f68708802b0004001800b022200b4050971100ae06c400680d90a2e157492a8805244a01a406780a9001e51442338413006e0004001800b02223094009802d00d206c400680d90a2e157492a87fd2402492400a85f903ee0f9436682ec802b00040058517001a157492a814f0ff61f240968637085e1ecc3cd8be30d25003e00081b1000651442be802d000a002c0888c25029e0154007811d028604bc018971100ae0144b66803703f2178426b8703002900de0058517001a157492a800300a2004c0168111184a053c03487fd2402088c96482410c9100b6005811101fd004e00580030222004c05c80368027000c0058111002600dc02a8c248027000400581110362003400180d9047203dc03485170aba49544029225002636340528d91009e033a009c0010362003400180d900160444009823901ee157408a80010362003406c800b022208e4a288069023a00c4b88805700a2060c75085430aa615ac1ab8158802700b4001800b0a2e04440098059184a015401f8001001601a40d8800d01b2145c2ae92550ffa4804924880109da0f9411c80010076002c0888c25029e06bc08680690362003406c85170aba4954402922528a20474097803103ca5c4405b805706aa033c010816f0306013c199809b08ba4ea412085fc80b30004005802d00060034009803b00d206c406c8d99000a050c05d4013800600b401d800b00d204440098c25053900ee23f80208027002c0018069053a053c00980010016000c03481b1001a036428b855d24aa1ff490092490222093c23c80e3031200cc08c82d31546030a009c00b0222000c007803b030e004cb8840558016044402a403b8002002c00180690362003406c811128a2377c02c803b1f56015602a81dd03c65c4401982ec80b3000400580690362003406c8ddf022202e201dc0010362000ca2881af005a0afc00680d90016145c2ae92550ffa49243fc87d1029e405c01d846b00f21dfa01dc00b00d200343be819b0bca23da01bc00b000601a4195402d80020034005800300d206c406c85170aba495440292250ff6180c06a8001001a1a4c00581b104ce1ec43f78318803f02c402c877c8037064404240038002002c28b800d0aba49543fd8603030a000c016801b00321fe40f7804723320c5401b94b1003e1e7c02f8318806f002c28b800d0aba49543fe92010d061a4467a80e32089007e00184130016145c006855d24aa1fec3e484872016180c0c2802d00361fe4a588295003e03a42de401f8dce07bc2a3854d001a043428583cb006e1e1a00dc0190016145c006855d24aa1fec30187f90222061401d94b117c60a543a885d30e62107400d81ef19ea048c03a801e80770004006800b0d26192434182cd0e5d00b60168002806f06c401b402d8002104c0058517001a157492a87fb0f921ecc243900b036200b43a1803784a2034c9e0402da31a002a001c003007601ac1c7853b0016145c006855d24aa1fe406080a92b3e15f4389801b005a01441d280370fd223d438a80010a6e002c28b800d0aba49543fd86030f921ecc3a1848708521c74262406b8076157406f806a8077000c38a807a8007000c2ae819100d607bc023807b08d2002c28b800d0aba49543fc91cd01061df45f187512332008418a933100761db2041c00b0a2e00342ae92550ff6180c3e4872710f20104a3780ae80f700342ae819100d6002c28b92550ff6180c3e4877f10f20104a3781850e85000e000800b0a2e00342ae92550ff2473406f87890f661a4c03594b1071e02143cf80b5016e196439586d90005) (ReplayFast.packedGroup 6 0x6e001804302220314a1b81348017000c0348111097e0e9c97e80d51a2a3c342c680210062113c030400583920322001c00500160c24001831c8017002c013801b005200140588020804f0034005801300b64a640208029234e1494189805510ce09a419980e3005637ec013402b80ba1bb4096400b80260014084800d00f2011c072802700160d0408a832f04721bdc081800100fa0472009c5810011001600285690056015c54c846900c60424009804f00de00b2009c0212626004c054801702520222016c0050056015c13480e3008a219c19985691532018c084802d01f64bec42388492402209c52781170236148c0e4806500ce144c02c805f004e035c10e835300820122015c063000a042401680f90026454c09b8082803304fc1a780c6800b001400c4025800a1c2200cc00f009a00dc00c86cb0da203c4384802701e651bc06882aa8033013401b80190a1e145c013802d1ef6582c3fd91a1017201041554019807e0132003c3d30095000e00681150de6001c381812b28de000c3808041015612dc00c828f014e00bc11c4007822a1c0c00c8115001e003401180350736000c0958701007200940038113006609ea003c019022a003c0068023006a1c0409580030072009402080070176032a003c041014249fc2b4839b00f2006409580f5073e036c1dc802b0392090c70e800702ee092c08382af07020da2015c079023e542422b8007814a001a012c569008209a40ac802101420e7c015836b004a012201cc39b0032000408c811d0796416c2858033051e028406e807f03da1cd2019c033024900d600181090a5a1c040008034804b0d940404023801608e2007c11500060064095800f0e021c0c3798023019e013401d80250e5a1b44038909f0072175c042809b02164282038c0cf01da0be4000811d006a01943ef86fc80731b44026803b019e42541d383250ca202d43a54025801e008c09581150e021c0c37980cf01da000c00c8038804704ac08a87010e061bcc00180190046009403580ed00e200e625b946f19ea03cc0208039027501c609581150046009405980370aba5b1408a800f063e04ac38087030de6008c012806b01da00dc2ae800300321f24048872301fe038401a8071074a02141a88786806b046408e83cb00e6049c01a850a80e30c949198786804b00dc01694850116009a011c0370de6000c0958111254a145c3fd87fd0c0648040128105096e51bc67a80f301c6008c2ca8315009d009601b851700d6009201cc09f03c900966558020803f144403583a700e21c5c0104011a8de33d4079808f03c9003e095811500061bcc3818109001e007c008826925320e6c01c812f039251a4099401180c61c54084802d05f2015c07c91830016009c25b946f19ea03cc0718023062a013c95d8ae301ee48040e48011022d008e016805f004a019c01180411b31007e00780130212003c01680630256045400186f30e06006403a801f00ae219c94c839b066604bcb1f9469108a180c043401f80d200bc05e400f82560454001800f0de61c0c0849299073604bca348095039202fc00f80d900f637d204ac03b00d6025409ac7430e7216f43418069017904be084812f00820724011811380620182042c1e50bae044c042412f823e010416b8022801f1bcc381856902120064134803925320e6c0078125025e20da007c14128de003c1934133830220da098c109073609a400c8669021a4c4c097d37724fe080a076c0ed03c904b69e0946900020942095c6f902290476000812a807b010401e811c816301e492540858bae02c404d80848257046402083cb0195048e1b08188800704f40014007800e000a090d3350005000600081c10005047e001800102fd0476000943a8233000c00081bc82270004190410f82aa000a081c1030005042e0e18002820f21dc001406f800201ba082c001063103fe0dc800281fb190400140f780021802077c003000206b2076c0010352000a074c37b0005039e739800281c3594c00140df88de000a06cc7990005035e228800281ab000466d40d38002204c00140cf8002068c00140cd9eae000a063c59b0005030e0c98002817b49a400140b9ab62000a05ac91d000502c60bc8002815f00040ba8002814b00040b980028147248c001409d889a000a04dc00300024f8a04bd3e50005022682b80028107485c001407ba7d6000a03cc27f000501d632e800280d718ec001406380021eca02fc0010f61016e0008a3680b300043d640278002009a02bc0010f3d01560008872809f00043cd404d80021e42023c00112fd0116000878880871204001403b8912000a01bc491000500be2478002805b00043834029800228ea00dc0011361005e1378002802b1a54001401380021a4a008c06500d20b2a006c001000606a411e400b8006123c23480c900130454002c01700070014005851700061b2c01f4005801a06c4008800500ca00340d8800b084a002430681950041002600080030daa15b400480a10626004c2be8005001a06c43dd84b9002a51241268041032d00560758234802700340d88425000206c400d800d0e961e4400a80128037000400681b10e961e44005860d01f210941c486508027004c3284015ae06008400681b10666109438c80288027081c1b14009800200340d887910c8a))) (q (ReplayFast.packedGroup 4 0x1dc8bf40158002087408e400f80d61c5cb3b9672801b1d9c8d08096800b000c07180fd0009002e00180ad002e00ec683834f0ed6096c0328827108217e400a400780060084005803b0036001c39c800d0dfa49e43fc91cd011218ca006c0030036002c0038739001e1b4400f40078016006c3db84b70056009c37e857b0a36195c007800d023e001c31a4027805600a407580f30016006c3db80212826009c29f876f021a1fac11a402b8016006c37a802b024600a2015c01b0042002c3ab853e805315b400d8021001605640a281410a7e504c37e8657007a50da013c0030ab6105404e401b82120022007c00b000a003c3b74011a3f259ca005c00b001209a40c4856915320d8498980110b1a00740984011800600242b48a990016023401e80c304d204448d493d70a46047c03480b702ca378c6ed8075074e1a0a005c003001600ec035800f0ec603343be400f80061c542b1841501be1f1c090400b822215f400580d3001200142929299234e003c00d85bd096e0d2c03086ed0021006e0018009000a034c00d400f8006002400280690a4a034c00785bd003703a43df8845060213a4073856a801f1f4c2be84b7001e00346c9863505fe0f4c02585d28017002c00280088017002407c857d0ad22a64005801b01c629ac3ac945d0041) (q (ReplayFast.packedGroup 3 0x40028101259e040c9068051002e4eca002c001000a001c08480210026341c3064007800600340104005800600040848021001e1942000c003000e000400d806b09521b14292810f01461dfc005855904d20074002831300ba1d0a005c003000e000425480a30efe01ac37780210032002a002c00504d1000601180030036040c000821d021e00540f980250d96007c2ad802100d61c5c008871e803f001c2124011802220f200dc0090006001c03584a9004215ec08485690a4a1bbc00d8743096e025c0f28833015e024cae580ef0182026404d81390282090403687550ab1006e003810900a61bba00bc52d063e) (ReplayFast.packedGroup 0 0x300d60794000800900f202945b040018036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34865 : (runProg 6 (evenMask 217) (s34865,get4 s34865 0) p34865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h93 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R (R Z7659 u30 30) u64 64),(R u1 Z3 1)⟩,⟨Z1041,Z4994,Z1041,Z1041⟩,⟨Z1880,(R Z5658 u93 93),Z1880,Z1880⟩,⟨(R Z2652 u60 60),Z7099,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z4108,(R Z7788 u30 30),(R Z189 u72 72)⟩,⟨Z1223,(R Z5227 u87 87),Z1223,Z1223⟩,⟨Z2061,Z5770,Z2061,Z2061⟩,⟨Z2844,(R (R Z7297 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z545 107),(R Z4404 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1418,(R Z5335 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3096 124),(R (R Z7373 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z883,Z4632,Z883,Z883⟩,⟨Z1656,Z5469,Z1656,Z1656⟩,⟨Z2435,(R Z6688 u64 64),Z2435,Z2435⟩,⟨Z3519,Z7502,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z7682,(R u65 Z31 65)⟩,⟨Z1126,Z5015,Z1126,Z1126⟩,⟨Z1943,Z5683,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4236,Z7840,(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1304 u90 90),(R Z5260 u93 93),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,Z5802,Z2087,Z2087⟩,⟨Z2873,(R (R Z7317 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z591 u16 16),(R Z4510 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1460 u90 90),Z5375,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2272 107),(R (R Z6280 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨Z970,(R Z4720 u127 127),Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5498 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R Z7535 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7710,(R u65 Z70 65)⟩,⟨Z1151,(R Z5041 u127 127),Z1151,Z1151⟩,⟨(R u70 Z1987 70),(R Z5717 u93 93),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u62 Z2751 62),Z7198,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4288,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1361,Z5281,Z1361,Z1361⟩,⟨Z2170,Z5839,Z2170,Z2170⟩,⟨Z2892,(R (R Z7336 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4537 u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1579,(R Z5407 u127 127),Z1579,Z1579⟩,⟨(R u109 Z2314 109),(R Z6348 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,Z7426,Z3322,Z3322⟩⟩,⟨⟨Z998,Z4940,Z998,Z998⟩,⟨Z1781,(R (R Z5537 u87 87) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6823,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3654,(R Z7588 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4067 u87 87),(R Z7768 u64 64),(R u65 Z130 65)⟩,⟨Z1203,Z5203,Z1203,Z1203⟩,⟨Z2043,(R Z5743 u93 93),Z2043,Z2043⟩,⟨Z2801,(R Z7247 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z455,Z4352,Z455,Z455⟩,⟨Z1394,(R Z5316 u93 93),Z1394,Z1394⟩,⟨(R u43 Z2216 43),(R Z6028 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3018 43),(R (R Z7355 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),Z5446,(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6540,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3437,(R Z7453 u30 30),Z3437,Z3437⟩⟩,⟨⟨Z1021,Z4960,Z1021,Z1021⟩,⟨Z1858,(R (R Z5565 u87 87) u127 127),Z1858,Z1858⟩,⟨Z2574,(R Z6877 u64 64),Z2574,Z2574⟩,⟨Z3710,(R Z7634 u30 30),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7663,(R u65 Z19 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5001 u127 127),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨Z2660,(R Z7137 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R Z193 u72 72),(R Z4198 u87 87),(R (R Z7795 u30 30) u64 64),(R Z193 u72 72)⟩,⟨Z1245,(R (R Z5234 u87 87) u127 127),Z1245,Z1245⟩,⟨(R u8 Z2065 8),(R Z5778 u127 127),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,(R (R Z7301 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z554 107),(R Z4470 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1425 26),Z5353,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2240 107),(R (R Z6254 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3100 124),(R (R Z7377 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1664,Z5475,Z1664,Z1664⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6748 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3543,(R Z7511 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7687 u64 64),(R u1 Z38 1)⟩,⟨Z1132,Z5021,Z1132,Z1132⟩,⟨Z1964,Z5694,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R (R Z7181 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4252 u127 127),(R Z7850 u64 64),Z300⟩,⟨(R u26 Z1310 26),(R Z5264 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2098 u72 72),(R Z5813 u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2877,(R (R Z7321 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z605,(R Z4518 u93 93),Z605,Z605⟩,⟨(R Z1488 u30 30),(R Z5381 u127 127),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6296,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7402 u30 30),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4925,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1743,(R (R Z5521 u87 87) u93 93),Z1743,Z1743⟩,⟨(R u113 Z2512 113),(R Z6784 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,Z7552,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R Z7732 u64 64),(R u1 Z90 1)⟩,⟨Z1155,Z5047,Z1155,Z1155⟩,⟨Z1996,(R Z5721 u93 93),Z1996,Z1996⟩,⟨Z2764,Z7217,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z363 8),(R Z4312 u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1381,Z5287,Z1381,Z1381⟩,⟨Z2178,Z5853,Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4550 u93 93) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1583,(R Z5419 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z7434,Z3339,Z3339⟩⟩,⟨⟨Z1002,Z4944,Z1002,Z1002⟩,⟨Z1807,(R Z5543 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z6839 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,(R Z7597 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4078 u93 93),(R Z7773 u30 30),(R u8 Z159 8)⟩,⟨Z1208,(R Z5211 u93 93),Z1208,Z1208⟩,⟨Z2049,Z5754,Z2049,Z2049⟩,⟨Z2809,(R Z7256 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z486 78),(R Z4376 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1401,Z5320,Z1401,Z1401⟩,⟨(R u43 Z2222 43),Z6148,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R (R Z7359 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4600,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),Z5450,(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6570 u30 30),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3463,(R Z7458 u30 30),Z3463,Z3463⟩⟩,⟨⟨Z1027,(R Z4967 u87 87),Z1027,Z1027⟩,⟨Z1864,(R (R Z5571 u87 87) u127 127),Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R (R Z7055 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3716,(R Z7643 u30 30),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7673,(R u65 Z23 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5005 u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1889,Z5668,Z1889,Z1889⟩,⟨Z2666,Z7149,Z2666,Z2666⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4210 u93 93),Z7804,(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5250,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),Z5789,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2864 u64 64),(R (R Z7305 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z565,Z4480,Z565,Z565⟩,⟨(R u124 Z1446 124),Z5359,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2244 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3104 124),(R (R Z7385 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4676,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1673,Z5481,Z1673,Z1673⟩,⟨(R Z2483 u80 80),(R (R Z6767 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3570,Z7526,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,Z7695,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1137 70),(R Z5028 u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1968 u6 6),(R Z5704 u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2725 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4266,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1317 26),Z5270,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5822 u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R (R Z7327 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z614 u80 80),(R Z4527 u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5389 u127 127),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u45 Z2300 45),(R Z6314 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3236 u64 64),Z7411,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z990,Z4929,Z990,Z990⟩,⟨Z1768,(R Z5527 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z6796,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7568,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R Z7738 u30 30),(R u65 Z115 65)⟩,⟨Z1161,(R Z5194 u87 87),Z1161,Z1161⟩,⟨Z2020,(R Z5728 u93 93),Z2020,Z2020⟩,⟨(R Z2782 u126 126),Z7228,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z4326 u93 93),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1386,Z5298,Z1386,Z1386⟩,⟨Z2202,(R (R Z5966 u16 16) u80 80),Z2202,Z2202⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4558,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1587,(R Z5424 u87 87),Z1587,Z1587⟩,⟨(R u109 Z2324 109),(R Z6460 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7442,Z3395,Z3395⟩⟩,⟨⟨Z1006,Z4948,Z1006,Z1006⟩,⟨(R u107 Z1827 107),(R Z5547 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6849 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3680,(R Z7602 u30 30),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z175,Z4088,(R Z7777 u30 30),Z175⟩,⟨(R u8 Z1213 8),Z5216,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2053 8),(R Z5760 u127 127),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7271 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z500,(R Z4384 u87 87),Z500,Z500⟩,⟨Z1409,(R Z5326 u127 127),Z1409,Z1409⟩,⟨(R u107 Z2226 107),Z6212,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3083 124),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z776,Z4607,Z776,Z776⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5459 u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2382,(R Z6626 u64 64),Z2382,Z2382⟩,⟨Z3488,Z7474,Z3488,Z3488⟩⟩,⟨⟨Z1031,(R Z4971 u87 87),Z1031,Z1031⟩,⟨Z1870,(R Z5577 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,(R Z7651 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,Z7678,(R u65 Z27 65)⟩,⟨Z1102,(R (R Z5011 u93 93) u127 127),Z1102,Z1102⟩,⟨(R u109 Z1924 109),Z5676,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4224,Z7834,(R u65 Z237 65)⟩,⟨(R u26 Z1255 26),Z5254,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2080,Z5796,Z2080,Z2080⟩,⟨Z2868,(R (R Z7310 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z587 u16 16),Z4494,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1456,(R Z5367 u93 93),Z1456,Z1456⟩,⟨(R u43 Z2251 43),(R (R Z6272 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),(R (R Z7390 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z957,(R Z4692 u127 127),Z957,Z957⟩,⟨Z1678,Z5489,Z1678,Z1678⟩,⟨(R u49 Z2490 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3578,(R Z7531 u30 30),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3876,(R Z7701 u30 30),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1141 70),Z5032,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1979 70),(R Z5711 u93 93),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2746,Z7191,Z2746,Z2746⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4274,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),(R Z5276 u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5828,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,(R (R Z7332 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z618,(R Z4533 u93 93),Z618,Z618⟩,⟨Z1575,(R Z5396 u127 127),Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z6330,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3309 124),Z7421,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z994,Z4933,Z994,Z994⟩,⟨Z1775,(R (R Z5533 u87 87) u93 93),Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z6809 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,Z7578,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,Z7755,(R u65 Z125 65)⟩,⟨Z1167,Z5199,Z1167,Z1167⟩,⟨Z2029,(R (R Z5737 u93 93) u127 127),Z2029,Z2029⟩,⟨Z2787,Z7238,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5306 u127 127),Z1390,Z1390⟩,⟨(R u43 Z2210 43),Z5984,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2999,(R (R Z7351 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4568,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1591,(R (R Z5430 u87 87) u127 127),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z6476,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,Z7448,Z3432,Z3432⟩⟩,⟨⟨Z1016,(R Z4955 u93 93),Z1016,Z1016⟩,⟨Z1849,(R (R Z5558 u87 87) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3686,Z7628,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z182,Z4100,(R Z7783 u30 30),Z182⟩,⟨(R u8 Z1218 8),(R Z5223 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2057,Z5764,Z2057,Z2057⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7293 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4400 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R Z5331 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R (R Z6235 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3091 124),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4624,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5465,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6664,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3500,(R Z7488 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1037,(R Z4975 u87 87),Z1037,Z1037⟩,⟨Z1876,(R Z5654 u93 93),Z1876,Z1876⟩,⟨Z2628,(R Z7073 u30 30),Z2628,Z2628⟩,⟨Z3758,(R Z7655 u30 30),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7660,(R u1 Z4 1)⟩,⟨Z1044,Z4996,Z1044,Z1044⟩,⟨Z1881,(R Z5659 u93 93),Z1881,Z1881⟩,⟨(R Z2653 u60 60),(R Z7109 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4118 u127 127),(R (R Z7790 u30 30) u64 64),(R Z190 u72 72)⟩,⟨Z1238,(R Z5229 u87 87),Z1238,Z1238⟩,⟨(R u8 Z2062 8),(R Z5773 u127 127),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z547 107),(R Z4408 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R Z5336 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R (R Z6248 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3097 124),(R (R Z7374 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u26 Z894 26),Z4636,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1658,(R Z5472 u127 127),Z1658,Z1658⟩,⟨(R Z2456 u64 64),Z6690,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3521,(R Z7503 u30 30),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7683,(R u65 Z32 65)⟩,⟨(R u70 Z1127 70),Z5016,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1949,(R Z5686 u127 127),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z7178 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4238,Z7843,(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5261 u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2089,(R Z5806 u127 127),Z2089,Z2089⟩,⟨Z2874,(R (R Z7318 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z593,(R Z4512 u127 127),Z593,Z593⟩,⟨Z1477,Z5376,Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R (R Z6288 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z982,Z4921,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5499,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6779,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7536 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7711 u64 64),(R u65 Z71 65)⟩,⟨Z1152,Z5042,Z1152,Z1152⟩,⟨(R u70 Z1988 70),(R Z5718 u93 93),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u62 Z2752 62),Z7200,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z352 u87 87),Z4294,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1362,(R Z5284 u127 127),Z1362,Z1362⟩,⟨Z2175,Z5843,Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4538 u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1580,Z5408,Z1580,Z1580⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z7429,Z3325,Z3325⟩⟩,⟨⟨Z999,(R Z4941 u93 93),Z999,Z999⟩,⟨Z1782,(R (R Z5538 u87 87) u93 93),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6824,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3656,Z7593,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z139,(R Z4068 u87 87),(R Z7769 u30 30),Z139⟩,⟨(R u8 Z1204 8),(R Z5207 u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2044,(R (R Z5746 u93 93) u127 127),Z2044,Z2044⟩,⟨Z2802,(R Z7248 u30 30),Z2802,Z2802⟩⟩,⟨⟨Z459,(R Z4366 u127 127),Z459,Z459⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨(R u43 Z2217 43),(R (R Z6108 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7356 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4586 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1621 u93 93) u127 127),Z5447,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6548,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3439,(R Z7455 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z1023,Z4961,Z1023,Z1023⟩,⟨Z1859,(R Z5566 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6882 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,Z7635,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,Z7664,(R u65 Z20 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5002 u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1886,Z5665,Z1886,Z1886⟩,⟨(R u124 Z2662 124),(R Z7141 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4200 u87 87),(R (R Z7796 u30 30) u64 64),(R u1 Z206 1)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5247 u93 93),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2066,Z5779,Z2066,Z2066⟩,⟨Z2853,(R (R Z7302 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z556 107),(R Z4472 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1427 26),Z5355,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),(R (R Z6256 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3101 124),(R (R Z7381 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4660,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1666,Z5476,Z1666,Z1666⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3545,(R Z7513 u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R Z7688 u30 30),(R u1 Z39 1)⟩,⟨(R u70 Z1133 70),Z5022,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1965 u6 6),(R Z5697 u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2718 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z304 8),Z4254,(R Z7851 u64 64),(R u8 Z304 8)⟩,⟨(R u26 Z1311 26),(R (R Z5267 u93 93) u127 127),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2099 u72 72),Z5817,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2879,(R (R Z7322 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z607,(R Z4520 u93 93),Z607,Z607⟩,⟨(R Z1489 u30 30),Z5382,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2277 107),Z6302,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3232 u64 64),Z7405,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,(R Z4926 u93 93),Z986,Z986⟩,⟨Z1754,(R Z5522 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6788,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R Z7556 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7733 u30 30),(R u1 Z91 1)⟩,⟨Z1158,(R Z5050 u127 127),Z1158,Z1158⟩,⟨Z2006,(R (R Z5724 u93 93) u127 127),Z2006,Z2006⟩,⟨Z2773,Z7223,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z372 8),(R Z4316 u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1382,Z5288,Z1382,Z1382⟩,⟨Z2180,(R Z5856 u127 127),Z2180,Z2180⟩,⟨Z2946,(R (R Z7341 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4552 u93 93) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1584,(R (R Z5420 u87 87) u93 93),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6454,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R Z7435 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z1003,Z4945,Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R Z5544 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6843,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3674,(R Z7599 u30 30),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4080 u93 93),(R Z7774 u30 30),(R u8 Z160 8)⟩,⟨(R u8 Z1209 8),Z5212,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2050,Z5755,Z2050,Z2050⟩,⟨Z2810,(R Z7257 u30 30),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4378 u87 87) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1404,Z5321,Z1404,Z1404⟩,⟨(R u43 Z2223 43),Z6176,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R (R Z7360 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z773 u80 80),Z4602,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1625,(R Z5453 u127 127),Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z6586 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,(R Z7459 u30 30),Z3464,Z3464⟩⟩,⟨⟨Z1028,(R (R Z4968 u87 87) u93 93),Z1028,Z1028⟩,⟨Z1866,(R Z5572 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,Z7646,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7674,(R u65 Z24 65)⟩,⟨Z1095,(R Z5006 u93 93),Z1095,Z1095⟩,⟨Z1890,(R Z5671 u127 127),Z1890,Z1890⟩,⟨(R u124 Z2671 124),Z7159,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4212 u93 93),(R Z7817 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5251,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2076,Z5791,Z2076,Z2076⟩,⟨(R Z2865 u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z573,Z4484,Z573,Z573⟩,⟨Z1447,(R Z5362 u127 127),Z1447,Z1447⟩,⟨(R u43 Z2246 43),(R (R Z6264 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z934 u90 90),Z4678,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1674 u80 80),Z5483,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2484 u80 80),(R (R Z6769 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,Z7527,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7696 u64 64),(R u65 Z63 65)⟩,⟨(R u70 Z1138 70),Z5029,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1969 u6 6),(R Z5708 u93 93),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2726 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z320,Z4268,Z320,Z320⟩,⟨(R u26 Z1321 26),Z5271,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5823,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2883,(R (R Z7328 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z615,(R Z4528 u93 93),Z615,Z615⟩,⟨Z1572,Z5390,Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z6316 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,Z7412,Z3237,Z3237⟩⟩,⟨⟨Z991,Z4930,Z991,Z991⟩,⟨Z1771,(R Z5528 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z6797 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R Z7569 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R Z7739 u30 30),(R u65 Z116 65)⟩,⟨Z1162,Z5196,Z1162,Z1162⟩,⟨Z2021,(R (R Z5731 u93 93) u127 127),Z2021,Z2021⟩,⟨(R Z2784 u126 126),Z7234,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4328 u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1387,Z5299,Z1387,Z1387⟩,⟨Z2203,Z5970,Z2203,Z2203⟩,⟨(R u124 Z2975 124),(R (R Z7345 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4560,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1588,(R Z5425 u87 87),Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z6466,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3397,(R Z7443 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z1007,(R Z4951 u127 127),Z1007,Z1007⟩,⟨(R u107 Z1828 107),(R (R Z5550 u87 87) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6850 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3682,(R (R Z7604 u30 30) u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z176,Z4090,(R Z7779 u30 30),Z176⟩,⟨(R u8 Z1215 8),Z5217,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2054,Z5761,Z2054,Z2054⟩,⟨(R Z2836 u87 87),Z7276,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4388 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,(R Z5328 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2228 107),Z6228,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3085 124),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5460 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6628 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3489,(R Z7482 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z1032,(R Z4972 u87 87),Z1032,Z1032⟩,⟨Z1873,(R (R Z5580 u87 87) u127 127),Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3738,(R Z7652 u30 30),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,Z7679,(R u65 Z28 65)⟩,⟨Z1108,Z5012,Z1108,Z1108⟩,⟨(R u109 Z1930 109),Z5680,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,(R (R Z7174 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z4228,(R Z7836 u64 64),(R u65 Z239 65)⟩,⟨Z1270,(R Z5257 u127 127),Z1270,Z1270⟩,⟨Z2081,Z5797,Z2081,Z2081⟩,⟨Z2869,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z588 u16 16),Z4496,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1457 124),(R Z5368 u93 93),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2269 107),(R (R Z6274 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z3153 u93 93) u126 126) u127 127)⟩⟩,⟨⟨Z958,Z4696,Z958,Z958⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5490,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R Z7532 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3877,(R Z7702 u30 30),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1143,(R Z5035 u127 127),Z1143,Z1143⟩,⟨Z1981,(R Z5712 u93 93),Z1981,Z1981⟩,⟨(R u62 Z2748 62),Z7192,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z348 u72 72),Z4276,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5277,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5831 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,(R (R Z7333 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u45 Z631 45),(R Z4534 u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,Z5398,Z1576,Z1576⟩,⟨(R u45 Z2311 45),Z6332,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3310,Z7423,Z3310,Z3310⟩⟩,⟨⟨Z995,(R Z4936 u127 127),Z995,Z995⟩,⟨Z1778,(R (R Z5534 u87 87) u93 93),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z6819,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3649,(R Z7579 u30 30),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,Z7759,(R u65 Z126 65)⟩,⟨Z1173,Z5200,Z1173,Z1173⟩,⟨Z2032,(R Z5738 u93 93),Z2032,Z2032⟩,⟨Z2795,(R Z7239 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z440 65),Z4346,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R Z5309 u127 127),Z1391,Z1391⟩,⟨(R u43 Z2212 43),Z6010,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,Z4570,Z724,Z724⟩,⟨Z1592,(R Z5443 u93 93),Z1592,Z1592⟩,⟨(R u45 Z2331 45),Z6478,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,Z7449,Z3433,Z3433⟩⟩,⟨⟨Z1017,Z4956,Z1017,Z1017⟩,⟨Z1850,(R Z5559 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6868 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3688,(R Z7629 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z183,Z4102,(R Z7784 u30 30),Z183⟩,⟨Z1219,(R (R Z5224 u87 87) u93 93),Z1219,Z1219⟩,⟨(R u8 Z2058 8),(R Z5767 u127 127),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2840,(R (R Z7294 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),(R Z4401 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1414 26),(R Z5332 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2233 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3093 124),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4626,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1652,Z5466,Z1652,Z1652⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6674,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩,⟨⟨Z1038,(R (R Z4978 u87 87) u127 127),Z1038,Z1038⟩,⟨Z1877,(R Z5655 u93 93),Z1877,Z1877⟩,⟨Z2647,(R Z7086 u30 30),Z2647,Z2647⟩,⟨Z3759,(R Z7656 u30 30),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,Z7661,(R u1 Z8 1)⟩,⟨Z1045,Z4997,Z1045,Z1045⟩,⟨Z1882,(R (R Z5662 u93 93) u127 127),Z1882,Z1882⟩,⟨(R Z2654 u60 60),(R Z7117 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z191,(R Z4120 u127 127),(R Z7791 u30 30),Z191⟩,⟨Z1240,(R Z5230 u87 87),Z1240,Z1240⟩,⟨Z2063,Z5774,Z2063,Z2063⟩,⟨Z2847,(R (R Z7299 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4418 u87 87) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,(R (R Z5339 u87 87) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2238 107),(R (R Z6252 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3098 124),(R (R Z7375 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z906,(R Z4648 u127 127),Z906,Z906⟩,⟨Z1660,Z5473,Z1660,Z1660⟩,⟨(R Z2457 u16 16),(R Z6700 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3525,Z7507,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7684 u64 64),(R u65 Z34 65)⟩,⟨(R u70 Z1129 70),Z5017,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1955,Z5689,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4240,(R Z7845 u64 64),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1306 u93 93),(R Z5262 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2092,Z5807,Z2092,Z2092⟩,⟨Z2875,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z594,(R Z4514 u93 93),Z594,Z594⟩,⟨Z1483,Z5377,Z1483,Z1483⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7399,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4922,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1731,(R Z5502 u127 127),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6781,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R (R Z7538 u30 30) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z7720,Z88⟩,⟨Z1153,Z5043,Z1153,Z1153⟩,⟨(R u70 Z1989 70),(R Z5719 u93 93),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u62 Z2754 62),(R Z7201 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z359 8),Z4296,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1366,Z5285,Z1366,Z1366⟩,⟨Z2176,(R Z5846 u127 127),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4539 u93 93),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1581,(R Z5411 u127 127),Z1581,Z1581⟩,⟨(R u109 Z2316 109),Z6384,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z7432,Z3328,Z3328⟩⟩,⟨⟨Z1000,Z4942,Z1000,Z1000⟩,⟨Z1784,(R (R (R Z5541 u87 87) u93 93) u127 127),Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6827,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3660,Z7595,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z141,Z4074,(R Z7771 u30 30),Z141⟩,⟨Z1206,(R Z5208 u87 87),Z1206,Z1206⟩,⟨Z2046,(R (R Z5749 u93 93) u127 127),Z2046,Z2046⟩,⟨Z2807,Z7251,Z2807,Z2807⟩⟩,⟨⟨Z463,(R Z4368 u127 127),Z463,Z463⟩,⟨Z1397,Z5318,Z1397,Z1397⟩,⟨(R u43 Z2218 43),Z6122,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7357 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z750,(R Z4588 u127 127),Z750,Z750⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),Z5448,(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u109 Z2356 109),Z6560,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z7456 u30 30),Z3460,Z3460⟩⟩,⟨⟨Z1025,Z4962,Z1025,Z1025⟩,⟨Z1862,(R Z5567 u87 87),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3713,Z7639,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7667,(R u65 Z21 65)⟩,⟨(R Z1091 u87 87),(R Z5003 u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,Z5666,Z1887,Z1887⟩,⟨(R u124 Z2663 124),(R Z7142 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4206,Z7797,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1249 u87 87),Z5248,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u8 Z2067 8),(R Z5782 u127 127),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2856,(R (R Z7303 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z557 107),Z4474,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1430,Z5357,Z1430,Z1430⟩,⟨Z2242,(R (R (R Z6258 u16 16) u30 30) u80 80),Z2242,Z2242⟩,⟨(R u124 Z3102 124),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4672 u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1669,Z5477,Z1669,Z1669⟩,⟨Z2478,(R (R Z6765 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3564,Z7514,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7689,(R u1 Z44 1)⟩,⟨(R u70 Z1135 70),Z5023,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R Z1966 u6 6),Z5698,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2719 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4256,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1315 26),Z5268,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2100 u72 72),Z5818,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2880,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z612 u80 80),(R Z4524 u93 93),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1490 u30 30),Z5384,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6304,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z3234 u64 64),Z7406,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4927,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1755,(R Z5524 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z6792 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R Z7560 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7735 u30 30),(R u1 Z92 1)⟩,⟨Z1159,(R Z5053 u127 127),Z1159,Z1159⟩,⟨Z2017,(R Z5726 u93 93),Z2017,Z2017⟩,⟨Z2776,Z7225,Z2776,Z2776⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4322,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1383,(R Z5291 u127 127),Z1383,Z1383⟩,⟨Z2196,(R Z5859 u127 127),Z2196,Z2196⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u78 Z703 78),Z4554,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1585,(R Z5421 u87 87),Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z6456,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7438,Z3359,Z3359⟩⟩,⟨⟨Z1004,Z4946,Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R Z5545 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,(R Z7600 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z161,Z4082,(R (R Z7775 u30 30) u64 64),Z161⟩,⟨Z1210,Z5213,Z1210,Z1210⟩,⟨Z2051,Z5756,Z2051,Z2051⟩,⟨Z2816,(R Z7263 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4380 u87 87) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1407,Z5322,Z1407,Z1407⟩,⟨(R u43 Z2224 43),Z6196,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3079 124),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1630,(R Z5454 u93 93),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6590 u30 30),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3465,(R (R Z7460 u30 30) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1029,(R Z4969 u87 87),Z1029,Z1029⟩,⟨Z1867,(R Z5573 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3721,Z7647,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7675,(R u65 Z25 65)⟩,⟨Z1096,(R Z5007 u93 93),Z1096,Z1096⟩,⟨(R u45 Z1892 45),Z5672,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),Z7160,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4214,Z7821,(R u65 Z232 65)⟩,⟨(R Z1253 u72 72),Z5252,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2077,Z5792,Z2077,Z2077⟩,⟨(R Z2866 u64 64),(R (R Z7307 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z579,Z4488,Z579,Z579⟩,⟨(R u124 Z1448 124),(R Z5363 u93 93),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2247 43),(R (R Z6266 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7388 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z936,Z4680,Z936,Z936⟩,⟨(R Z1675 u80 80),(R Z5487 u127 127),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2485 u80 80),(R (R (R Z6770 u16 16) u30 30) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3574,Z7529,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7697 u30 30),(R u65 Z64 65)⟩,⟨Z1139,Z5030,Z1139,Z1139⟩,⟨Z1975,(R Z5709 u93 93),Z1975,Z1975⟩,⟨Z2731,Z7189,Z2731,Z2731⟩⟩,⟨⟨Z341,(R Z4270 u93 93),Z341,Z341⟩,⟨(R u26 Z1322 26),Z5272,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5824,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2884,(R (R Z7330 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z616 u80 80),(R Z4530 u93 93),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1573,Z5392,Z1573,Z1573⟩,⟨(R u45 Z2305 45),Z6318,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3307 124),Z7413,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z992,Z4931,Z992,Z992⟩,⟨Z1772,(R (R Z5531 u87 87) u127 127),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,Z7576,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4053,(R (R Z7740 u30 30) u64 64),(R u65 Z117 65)⟩,⟨Z1164,(R Z5197 u93 93),Z1164,Z1164⟩,⟨Z2022,(R Z5732 u93 93),Z2022,Z2022⟩,⟨(R Z2785 u126 126),Z7236,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4330,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1388,(R Z5302 u127 127),Z1388,Z1388⟩,⟨Z2204,Z5972,Z2204,Z2204⟩,⟨(R u124 Z2986 124),(R (R Z7346 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z716 78),Z4564,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1589,(R Z5426 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z6468,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3399,(R Z7444 u30 30),Z3399,Z3399⟩⟩,⟨⟨Z1008,(R Z4952 u87 87),Z1008,Z1008⟩,⟨Z1833,(R Z5552 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z6851 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3683,Z7615,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z177,Z4092,(R (R Z7781 u30 30) u64 64),Z177⟩,⟨Z1216,Z5218,Z1216,Z1216⟩,⟨Z2055,Z5762,Z2055,Z2055⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7289 u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4392 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1411,(R (R Z5329 u87 87) u93 93),Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R (R Z6233 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3087 124),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4618 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5463 u93 93) u127 127),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6658,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3496,Z7484,Z3496,Z3496⟩⟩,⟨⟨Z1033,(R Z4973 u87 87),Z1033,Z1033⟩,⟨Z1874,(R (R Z5583 u87 87) u127 127),Z1874,Z1874⟩,⟨(R u113 Z2614 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3739,(R Z7653 u30 30),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,Z7680,(R u65 Z29 65)⟩,⟨Z1122,Z5013,Z1122,Z1122⟩,⟨(R u109 Z1931 109),Z5681,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4230,Z7837,(R u78 (R u70 Z281 70) 78)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5258 u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨Z2870,(R (R Z7312 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z589,Z4498,Z589,Z589⟩,⟨(R u124 Z1458 124),(R (R Z5372 u93 93) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2270 107),(R (R Z6276 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 Z3163 62),(R (R Z7392 u16 16) u80 80),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨Z959,(R Z4706 u127 127),Z959,Z959⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5494,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R Z7533 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3878,(R Z7703 u30 30),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1149,Z5037,Z1149,Z1149⟩,⟨(R u70 Z1982 70),(R Z5713 u93 93),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u62 Z2749 62),(R Z7193 u30 30),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4280,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5278,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5834 u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R (R (R Z7334 u16 16) u30 30) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u45 Z633 45),(R Z4535 u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1577,Z5403,Z1577,Z1577⟩,⟨(R u45 Z2312 45),Z6344,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7424,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z996,Z4937,Z996,Z996⟩,⟨Z1779,(R (R Z5535 u87 87) u93 93),Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R Z6820 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3652,Z7580,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R Z7762 u64 64),(R u65 Z127 65)⟩,⟨Z1201,Z5201,Z1201,Z1201⟩,⟨Z2035,(R Z5739 u93 93),Z2035,Z2035⟩,⟨Z2796,Z7242,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z4348,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R Z5313 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2213 43),Z6012,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3015 43),(R (R (R Z7353 u16 16) u30 30) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,Z5444,Z1604,Z1604⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6502,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3434,Z7451,Z3434,Z3434⟩⟩,⟨⟨Z1018,Z4957,Z1018,Z1018⟩,⟨Z1853,(R Z5560 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,(R Z7632 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z187,Z4104,(R Z7785 u30 30),Z187⟩,⟨(R u8 Z1220 8),(R Z5225 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2059 8),Z5768,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2841,(R (R Z7295 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),(R Z4402 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1415 26),(R Z5333 u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2234 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3094 124),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4628,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1653,Z5467,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6678,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3506,(R Z7492 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z1039,(R Z4991 u93 93),Z1039,Z1039⟩,⟨Z1878,(R Z5656 u93 93),Z1878,Z1878⟩,⟨(R Z2650 u60 60),Z7087,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3760,(R Z7657 u30 30),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7662,(R u1 Z18 1)⟩,⟨Z1065,Z4998,Z1065,Z1065⟩,⟨Z1884,Z5663,Z1884,Z1884⟩,⟨(R u124 Z2659 124),Z7129,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z192 u72 72),Z4192,(R (R Z7793 u30 30) u64 64),(R Z192 u72 72)⟩,⟨Z1242,(R Z5231 u87 87),Z1242,Z1242⟩,⟨(R u8 Z2064 8),Z5775,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2850,(R (R Z7300 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4420 u87 87) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1424 26),(R Z5352 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2239 107),(R (R Z6253 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3099 124),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z921,Z4652,Z921,Z921⟩,⟨Z1662,Z5474,Z1662,Z1662⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6732 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3540,Z7510,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7686 u64 64),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),(R Z5020 u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4250 u127 127),(R Z7847 u64 64),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1309 26),(R Z5263 u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2097 u72 72),(R Z5810 u127 127),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2876,(R (R Z7320 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z599,(R Z4516 u93 93),Z599,Z599⟩,⟨(R Z1487 u30 30),Z5378,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2275 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7401,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4923 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1742,(R Z5505 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6783,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R Z7545 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7729 u64 64),(R u1 Z89 1)⟩,⟨Z1154,(R Z5046 u127 127),Z1154,Z1154⟩,⟨Z1990,(R Z5720 u93 93),Z1990,Z1990⟩,⟨Z2757,Z7215,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z360 8),(R Z4310 u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1371,Z5286,Z1371,Z1371⟩,⟨Z2177,(R Z5849 u127 127),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4540 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z5414 u127 127),Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R Z6416 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z7433 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1001,Z4943,Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R Z5542 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z6828 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3671,(R Z7596 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4076,(R Z7772 u30 30),(R u8 Z158 8)⟩,⟨(R u8 Z1207 8),Z5210,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2048,Z5753,Z2048,Z2048⟩,⟨Z2808,Z7255,Z2808,Z2808⟩⟩,⟨⟨(R u26 Z475 26),(R Z4374 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1399,Z5319,Z1399,Z1399⟩,⟨(R u43 Z2221 43),Z6140,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7358 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z767,Z4596,Z767,Z767⟩,⟨(R (R Z1623 u87 87) u127 127),Z5449,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),Z6564,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R Z7457 u30 30),Z3462,Z3462⟩⟩,⟨⟨Z1026,(R Z4965 u127 127),Z1026,Z1026⟩,⟨Z1863,(R Z5568 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2586 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3715,(R Z7642 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7668,(R u65 Z22 65)⟩,⟨(R Z1093 u93 93),(R Z5004 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1888,Z5667,Z1888,Z1888⟩,⟨(R u124 Z2665 124),(R (R Z7144 u30 30) u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4208,(R Z7802 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5249,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u8 Z2068 8),(R Z5785 u127 127),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2859,(R (R Z7304 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z558 107),Z4476,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,Z5358,Z1445,Z1445⟩,⟨(R u43 Z2243 43),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3103 124),(R (R Z7384 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z932,Z4674,Z932,Z932⟩,⟨(R Z1672 u80 80),(R Z5480 u127 127),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2482,(R (R Z6766 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3569,(R Z7522 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7691,(R u1 Z45 1)⟩,⟨Z1136,Z5024,Z1136,Z1136⟩,⟨(R Z1967 u6 6),(R Z5701 u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2720 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4258 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1316 26),Z5269,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2101 u72 72),Z5819,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2881,(R (R Z7325 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z613 u80 80),(R Z4525 u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u78 Z1559 78),Z5385,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2299 45),Z6312,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3235 u64 64),(R Z7410 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z989,Z4928,Z989,Z989⟩,⟨Z1756,(R Z5526 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6794,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7567,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3918 u87 87),(R Z7736 u30 30),(R u1 Z100 1)⟩,⟨Z1160,Z5193,Z1160,Z1160⟩,⟨Z2018,(R Z5727 u93 93),Z2018,Z2018⟩,⟨(R Z2781 u126 126),(R Z7226 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4324,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1385,(R Z5297 u127 127),Z1385,Z1385⟩,⟨Z2201,(R Z5865 u127 127),Z2201,Z2201⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7343 u16 16) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4556,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1586,(R Z5423 u87 87),Z1586,Z1586⟩,⟨(R u109 Z2323 109),(R Z6458 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,Z7440,Z3392,Z3392⟩⟩,⟨⟨Z1005,Z4947,Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R Z5546 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6848 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,(R Z7601 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,Z4084,(R Z7776 u30 30),Z165⟩,⟨(R u8 Z1211 8),Z5214,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2052,Z5757,Z2052,Z2052⟩,⟨(R Z2834 u127 127),(R (R Z7264 u30 30) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4382 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,Z5323,Z1408,Z1408⟩,⟨(R u43 Z2225 43),Z6202,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3082 124),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4605,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5458 u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6622,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3467,(R Z7467 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1030,(R Z4970 u87 87),Z1030,Z1030⟩,⟨Z1869,(R (R Z5576 u87 87) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,Z7648,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R Z7677 u64 64),(R u65 Z26 65)⟩,⟨Z1099,(R Z5008 u93 93),Z1099,Z1099⟩,⟨(R u109 Z1918 109),Z5675,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z7166 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z4216,Z7833,(R u65 Z233 65)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨Z2078,(R Z5795 u127 127),Z2078,Z2078⟩,⟨Z2867,(R (R Z7308 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1449 124),(R Z5365 u93 93),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2249 43),(R (R Z6270 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7389 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z941,(R Z4690 u127 127),Z941,Z941⟩,⟨(R Z1677 u80 80),Z5488,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R Z2486 u80 80),(R (R Z6772 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3575,(R Z7530 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7699 u30 30),(R u65 Z65 65)⟩,⟨(R u70 Z1140 70),Z5031,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1976 70),(R Z5710 u93 93),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2734,Z7190,Z2734,Z2734⟩⟩,⟨⟨Z344,(R Z4272 u93 93),Z344,Z344⟩,⟨(R u26 Z1323 26),Z5273,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5827 u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z617 u80 80),(R Z4532 u93 93),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1574,Z5393,Z1574,Z1574⟩,⟨(R u45 Z2309 45),Z6328,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3308 124),(R Z7414 u30 30),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z993,Z4932,Z993,Z993⟩,⟨Z1774,(R (R Z5532 u87 87) u93 93),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z6805 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R Z7577 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,Z7754,(R u65 Z118 65)⟩,⟨Z1165,Z5198,Z1165,Z1165⟩,⟨Z2028,(R Z5733 u93 93),Z2028,Z2028⟩,⟨(R Z2786 u126 126),(R Z7237 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z429,Z4332,Z429,Z429⟩,⟨Z1389,Z5303,Z1389,Z1389⟩,⟨Z2206,Z5982,Z2206,Z2206⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7349 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4566,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1590,(R Z5427 u87 87),Z1590,Z1590⟩,⟨Z2329,Z6474,Z2329,Z2329⟩,⟨Z3401,Z7447,Z3401,Z3401⟩⟩,⟨⟨Z1009,Z4954,Z1009,Z1009⟩,⟨Z1837,(R Z5554 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z6853 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,Z7620,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z181,Z4096,(R Z7782 u30 30),Z181⟩,⟨(R u8 Z1217 8),(R Z5221 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2056 8),Z5763,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7292 u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z512,(R Z4398 u87 87),Z512,Z512⟩,⟨Z1412,(R Z5330 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3089 124),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4620 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5464,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6660,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3498,(R Z7485 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1035,(R Z4974 u87 87),Z1035,Z1035⟩,⟨Z1875,(R Z5653 u93 93),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R Z7654 u30 30),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7681 u64 64),(R u65 Z30 65)⟩,⟨(R u70 Z1124 70),Z5014,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1939,Z5682,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4232,Z7838,(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5259 u93 93),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2086,(R Z5801 u127 127),Z2086,Z2086⟩,⟨Z2872,(R (R Z7315 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z590 u16 16),Z4500,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1459 124),Z5374,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6278 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7393 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z960,(R Z4708 u127 127),Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5495,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,(R Z7534 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R (R Z7704 u30 30) u64 64),(R u65 Z69 65)⟩,⟨Z1150,Z5038,Z1150,Z1150⟩,⟨(R u70 Z1985 70),(R (R Z5716 u93 93) u127 127),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2750,Z7196,Z2750,Z2750⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4282,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨Z2155,Z5838,Z2155,Z2155⟩,⟨Z2890,(R (R Z7335 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u45 Z634 45),(R Z4536 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,Z5404,Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R Z6346 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R Z7425 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z997,(R Z4938 u87 87),Z997,Z997⟩,⟨Z1780,(R (R Z5536 u87 87) u93 93),Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6822,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3653,Z7584,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4065 u87 87),(R Z7765 u64 64),(R u65 Z128 65)⟩,⟨Z1202,Z5202,Z1202,Z1202⟩,⟨Z2041,(R (R Z5742 u93 93) u127 127),Z2041,Z2041⟩,⟨Z2797,Z7246,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),Z4350,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5315,Z1393,Z1393⟩,⟨(R u43 Z2214 43),(R Z6026 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),(R (R Z7354 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4574,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5445,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 Z2334 45),Z6504,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R Z7452 u64 64),Z3436,Z3436⟩⟩,⟨⟨Z1020,Z4958,Z1020,Z1020⟩,⟨Z1856,(R Z5561 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6873 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,Z7633,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4106,(R (R Z7786 u30 30) u64 64),(R Z188 u72 72)⟩,⟨(R u8 Z1221 8),(R Z5226 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2060,Z5769,Z2060,Z2060⟩,⟨Z2843,(R (R Z7296 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z542 107),(R Z4403 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1416 26),(R Z5334 u87 87),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2235 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3095 124),(R (R Z7372 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4630,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1655,Z5468,Z1655,Z1655⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6686 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3517,Z7501,Z3517,Z3517⟩⟩,⟨⟨Z1040,Z4992,Z1040,Z1040⟩,⟨Z1879,(R Z5657 u93 93),Z1879,Z1879⟩,⟨Z2651,(R Z7098 u30 30),Z2651,Z2651⟩,⟨Z3761,(R Z7658 u30 30),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34865 ok34865)
