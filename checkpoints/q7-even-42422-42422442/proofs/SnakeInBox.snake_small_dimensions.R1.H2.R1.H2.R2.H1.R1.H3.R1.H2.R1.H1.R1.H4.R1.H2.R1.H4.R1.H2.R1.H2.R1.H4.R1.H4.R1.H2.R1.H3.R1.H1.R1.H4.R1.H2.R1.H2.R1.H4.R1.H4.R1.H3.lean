import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s19682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927841590339813430) (lf 57349) (lf 57349)) (node (lf 16040468623) (lf 1098966279539032078) (lf 16040468623) (lf 16040468623)) (lf 1744981) (lf 140753999134952)) (node (node (lf 11476787339) (lf 954873085050912840) (lf 11476787339) (lf 11476787339)) (node (lf 34638307680295) (lf 828755800662409258) (lf 34638307680295) (lf 34638307680295)) (lf 1040479) (lf 3309873)) (node (node (lf 101165808386184) (lf 17181696160) (lf 101165808386184) (lf 101165808386184)) (node (lf 1614019) (lf 7674674287159932289060) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 107213927727134)) (node (node (lf 8486322021408760414342) (lf 1152999579059339272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285802504266) (lf 7674728341350577111096) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1974385) (lf 1080976073842098252))) (node (node (node (lf 7158066364012550996100) (lf 139650863038590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176328683662) (lf 765699907515662356) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 103367511432038938879508502) (lf 14093884496544902529118)) (node (node (lf 13892837519) (lf 1144037463540351072) (lf 13892837519) (lf 13892837519)) (node (lf 9076653868811560468630) (lf 1044932980823097394) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9445746397716005126304) (lf 3391829)) (node (node (lf 1810593) (lf 140752454975524) (lf 1810593) (lf 1810593)) (node (lf 8412670170696942895236) (lf 1153055656032239652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175145129) (lf 12483657891)) (node (node (lf 57728185999397) (lf 7674584199774221926408) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967755) (lf 8781695128555888640080) (lf 131405666967755) (lf 131405666967755)) (lf 132507192107217) (lf 927836091842150430))) (node (node (node (lf 13221798021) (lf 105565600006198) (lf 13221798021) (lf 13221798021)) (node (lf 133602945163411) (lf 8707655917696434176020) (lf 133602945163411) (lf 133602945163411)) (lf 761883) (lf 1157564758318907584)) (node (node (lf 7748434236364146507923) (lf 950356287525617672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1071971071261786192) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1990819) (lf 3228003)) (node (node (lf 12953329823) (lf 950357389721616432) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 1153049059096592422) (lf 57729796874249) (lf 57729796874249)) (lf 7584194637) (lf 105565331415094)) (node (node (lf 128104984289445) (lf 7674638242969750470664) (lf 128104984289445) (lf 128104984289445)) (lf 6510223439) (lf 16577896691) (lf 1008911880251244574))) (node (node (node (lf 4899282953) (lf 109964049203272) (lf 4899282953) (lf 4899282953)) (node (lf 7852154901) (lf 747687708834709540) (lf 7852154901) (lf 7852154901)) (lf 2056347) (lf 3522847)) (node (node (lf 10671546503) (lf 1004403881905946644) (lf 10671546503) (lf 10671546503)) (node (lf 105015911309471) (lf 8560036937906308562980) (lf 105015911309471) (lf 105015911309471)) (lf 16443547845) (lf 3187075)) (node (node (lf 774711505958748292) (lf 950373882933149752) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1044945627757707400) (lf 8707908134668730171440) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13503521126143666995278) (lf 109964049014856)) (node (node (lf 15772115115) (lf 1153035862943596552) (lf 15772115115) (lf 15772115115)) (lf 132506252353743) (lf 2023607) (lf 918839888374759464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886425772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819193999) (lf 7674638246268285353998) (lf 12819193999) (lf 12819193999)) (lf 102762974726248130400632852) (lf 140753864818872)) (node (node (lf 1417349) (lf 927853686309896268) (lf 1417349) (lf 1417349)) (node (lf 101717107957927) (lf 801737501433020464) (lf 101717107957927) (lf 101717107957927)) (lf 2089183) (lf 3547567)) (node (node (lf 1269907) (lf 1004399484933111844) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 1153022670682914852) (lf 46734412161093) (lf 46734412161093)) (lf 13282160193960349040712) (lf 105564056305694)) (node (node (lf 22542605918217) (lf 747685508200841224) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 1153055657374416952) (lf 13758980293) (lf 13758980293)) (lf 62129856913489) (lf 1144027568137027662))) (node (node (node (lf 4630585349) (lf 1008918478260535372) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 936836693356052500) (lf 11879686313) (lf 11879686313)) (lf 1827015) (lf 141304358953151)) (node (node (lf 5436219407) (lf 8855355999663247949896) (lf 5436219407) (lf 5436219407)) (node (lf 12953526455) (lf 936849888300892216) (lf 12953526455) (lf 12953526455)) (lf 1925349) (lf 3359063)) (node (node (lf 10551960982613777399830) (lf 950367284655325222) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302181895) (lf 7674638259462424887334) (lf 5302181895) (lf 5302181895)) (lf 7315742763) (lf 12886310979)) (node (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 1153052360450097232) (lf 113813078204559) (lf 113813078204559)) (lf 132507057856721) (lf 1144008873956327454))) (node (node (node (lf 2617368583) (lf 1080966177365033014) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177395601554) (lf 9002812830075578630164) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 104576584825608356753915930) (lf 3293443)) (node (node (lf 1220741) (lf 1044957718224109576) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 1071984265401319528) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3211625)) (node (node (lf 303139) (lf 1044951123838697520) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 7674674293757002055728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 130307900154029) (lf 1008913531129298998)) (node (node (lf 101716705222793) (lf 7674647250169005228040) (lf 101716705222793) (lf 101716705222793)) (lf 62128917192781) (lf 9224480056519836713138) (lf 819749701456150568))) (node (node (node (lf 110512261111943) (lf 123158188736608) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825508373) (lf 936838893184614436) (lf 3825508373) (lf 3825508373)) (lf 794717) (lf 3309861)) (node (node (lf 12416376981) (lf 122606553661476) (lf 12416376981) (lf 12416376981)) (node (lf 12819292319) (lf 1153014974101405732) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 1044951125986181200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181279307) (lf 1153051258790969392) (lf 7181279307) (lf 7181279307)) (lf 16175194347) (lf 113262583898190)) (node (node (lf 15906218155) (lf 1153051256106614792) (lf 15906218155) (lf 15906218155)) (lf 132506252353737) (lf 17114783927) (lf 1080969474960392232)))) (node (node (node (node (lf 1335429) (lf 131953878990960) (lf 1335429) (lf 1335429)) (node (lf 16040583335) (lf 8707800029585975410702) (lf 16040583335) (lf 16040583335)) (lf 990909030104334484) (lf 17114816747)) (node (node (lf 1171471) (lf 1144026468424073292) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1044931881311469616) (lf 135802102669479) (lf 135802102669479)) (lf 12986944728738600517712) (lf 3375437)) (node (node (lf 12550660251) (lf 950363985986175012) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 1153025969217847332) (lf 125907840344261) (lf 125907840344261)) (lf 16175145191) (lf 927848736225869854)) (node (node (lf 57727649128487) (lf 936836692550746120) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480325) (lf 1153051259730493502) (lf 15906480325) (lf 15906480325)) (lf 62129722695729) (lf 774711505487986718))) (node (node (node (lf 10000343173) (lf 1008919577772163150) (lf 10000343173) (lf 10000343173)) (node (lf 16174686377) (lf 140748226986004) (lf 16174686377) (lf 16174686377)) (lf 1630359) (lf 9445881518900173848766)) (node (node (lf 149538950479886) (lf 8855365009061525962828) (lf 149538950479886) (lf 149538950479886)) (node (lf 12953526441) (lf 1098979474886524984) (lf 12953526441) (lf 12953526441)) (lf 1925351) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 950356289807319082) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 8560118003799113007142) (lf 15503843527) (lf 15503843527)) (lf 15906726091) (lf 116559776604244)) (node (node (lf 92919941079177) (lf 8560036922513145774088) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 1153052362060709992) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419117745) (lf 954865386187816990))) (node (node (node (lf 13355786375) (lf 927847088569040950) (lf 13355786375) (lf 13355786375)) (node (lf 3825623077) (lf 1153022669609173012) (lf 3825623077) (lf 3825623077)) (lf 1810587) (lf 3375377)) (node (node (lf 3691241495) (lf 122606285078542) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405471) (lf 1099008062188847212) (lf 106115691405471) (lf 106115691405471)) (lf 6778560549) (lf 3342703)) (node (node (lf 1351843) (lf 140752455073840) (lf 1351843) (lf 1351843)) (node (lf 114912455614601) (lf 7674728336952530599984) (lf 114912455614601) (lf 114912455614601)) (lf 130307497500845) (lf 12886425763)) (node (node (lf 8560118009301034107016) (lf 1153022668803866632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6510223433) (lf 16443662549) (lf 927836092513239080))) (node (node (node (lf 900812293645844612) (lf 1008918479200059468) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 958501) (lf 792724804620124198) (lf 958501) (lf 958501)) (lf 15101305045) (lf 3227943)) (node (node (lf 10805747849) (lf 122607895838776) (lf 10805747849) (lf 10805747849)) (node (lf 141300197630113) (lf 8560081973902582349860) (lf 141300197630113) (lf 141300197630113)) (lf 16040927463) (lf 3383707)) (node (node (lf 10847144904496058220550) (lf 140752455336016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 1153022671622438962) (lf 13893197963) (lf 13893197963)) (lf 17114734831) (lf 123158187999267)) (node (node (lf 1062946280693907620) (lf 747685508603494414) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1080987069898670280) (lf 16577896633) (lf 7600977385056530694184)))) (node (node (node (node (lf 1335431) (lf 113262583971918) (lf 1335431) (lf 1335431)) (node (lf 1071961176731369638) (lf 1153052356020912142) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 974937) (lf 1144052310303654074)) (node (node (lf 10671480971) (lf 1008922877649223764) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 140749300826160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 141302345375905) (lf 3359055)) (node (node (lf 1319067) (lf 1044951123033391140) (lf 1319067) (lf 1319067)) (node (lf 117111747289221) (lf 8781695104366632828964) (lf 117111747289221) (lf 117111747289221)) (lf 16175145189) (lf 105564391890984)) (node (node (lf 31339370061861) (lf 6125057697579801018376) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465414) (lf 1153035866970128452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488242360368) (lf 102266125402142))) (node (node (node (lf 1351813) (lf 1144030865128407124) (lf 1351813) (lf 1351813)) (node (lf 1080969475564863656) (lf 7674584206371291693076) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 5973385289) (lf 17249067201)) (node (node (lf 10134659219) (lf 950349690455752712) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 1098986071956291652) (lf 105015911276715) (lf 105015911276715)) (lf 1990891) (lf 3473761)) (node (node (lf 8191210140077751713934) (lf 1044951123436044330) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 8560226090190170095654) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 131954482970736)) (node (node (lf 128105521160359) (lf 1153014972222357512) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465229) (lf 1153055660998295662) (lf 5436465229) (lf 5436465229)) (lf 9445818464106941382832) (lf 900825489194156062))) (node (node (node (lf 11208417415) (lf 8855337975369133785142) (lf 11208417415) (lf 11208417415)) (node (lf 417813) (lf 1153049057888632852) (lf 417813) (lf 417813)) (lf 2056403) (lf 3522833)) (node (node (lf 1237127) (lf 950349691261059092) (lf 1237127) (lf 1237127)) (node (lf 12953575583) (lf 6494001601647080685604) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 3506545)) (node (node (lf 1351717) (lf 140752455090226) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 8707800048277673082928) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 116561320296532)) (node (node (lf 11611234443) (lf 8560226073697495678984) (lf 11611234443) (lf 11611234443)) (lf 123709085573325) (lf 8523800631) (lf 1144008874627416104))) (node (node (node (lf 1269899) (lf 1080987068354396256) (lf 1269899) (lf 1269899)) (node (lf 31339772796967) (lf 1044926383753330726) (lf 31339772796967) (lf 31339772796967)) (lf 1810645) (lf 3244331)) (node (node (lf 87970997764232) (lf 122609506451536) (lf 87970997764232) (lf 87970997764232)) (node (lf 1153027620231053472) (lf 7010564478907416199204) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16577847527) (lf 3506559)) (node (node (lf 15503532199) (lf 140753327874156) (lf 15503532199) (lf 15503532199)) (node (lf 59928820162629) (lf 1153035865762168882) (lf 59928820162629) (lf 59928820162629)) (lf 17114718439) (lf 131954281570416)) (node (node (lf 11879637135) (lf 882793497424855054) (lf 11879637135) (lf 11879637135)) (lf 1745107) (lf 17248985321) (lf 102266796605494))))) (node (node (node (node (node (lf 90117) (lf 954863188104085558) (lf 90117) (lf 90117)) (node (lf 12819194023) (lf 140748226936846) (lf 12819194023) (lf 12819194023)) (lf 64327135043605) (lf 140753999134904)) (node (node (lf 13624500363) (lf 1008916280579457096) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 936842191719497770) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778271) (lf 3424567)) (node (node (lf 2080595987) (lf 1004393987374891044) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 8560118002699601379364) (lf 1630403) (lf 1630403)) (lf 9076870068535266164902) (lf 819744752982736926)) (node (node (lf 1384489) (lf 6493920521460625080328) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504260) (lf 9002947957855609290808) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 62129856946281) (lf 1144026468625399884))) (node (node (node (lf 1089541) (lf 954873083708735560) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 792721505279934484) (lf 1450033) (lf 1450033)) (lf 1728711) (lf 14093884496544902398014)) (node (node (lf 927828394254614662) (lf 1144046259633373296) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515577) (lf 1098976176351641650) (lf 1515577) (lf 1515577)) (lf 876647) (lf 3424597)) (node (node (lf 1810581) (lf 950352991003951142) (lf 1810581) (lf 1810581)) (node (lf 8412670172895966150788) (lf 1153014974235623462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132506789159081) (lf 13087752364)) (node (node (lf 57727112224777) (lf 8560027915313891016712) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967751) (lf 1153049061915164752) (lf 131405666967751) (lf 131405666967751)) (lf 132507192074449) (lf 954857689606422558))) (node (node (node (lf 1105927) (lf 918836590779400246) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 1153018271562596372) (lf 133603213598867) (lf 133603213598867)) (lf 1007691) (lf 3187075)) (node (node (lf 1220629) (lf 1004399483054063624) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1098992669026058320) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1597603) (lf 3309923)) (node (node (lf 1581217) (lf 950360688256548912) (lf 1581217) (lf 1581217)) (node (lf 99135754527527676485877828) (lf 1153035865225297962) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315693645) (lf 107215270101046)) (node (node (lf 101716168319113) (lf 8560081958509419560968) (lf 101716168319113) (lf 101716168319113)) (lf 7583965263) (lf 16846332147) (lf 1080969474289303582))) (node (node (node (lf 9740205152082650513412) (lf 112163072458828) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 466981) (lf 792723705108496420) (lf 466981) (lf 466981)) (lf 9224371956932425629850) (lf 3178789)) (node (node (lf 12282224791) (lf 1004417076045676564) (lf 12282224791) (lf 12282224791)) (node (lf 12819325087) (lf 8781397866791225835556) (lf 12819325087) (lf 12819325087)) (lf 16443547813) (lf 3219847)) (node (node (lf 1026915284316102818) (lf 1044957721445335096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1044949476249747592) (lf 8781695110963702595632) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13503584176538450182222) (lf 109964250579016)) (node (node (lf 11879686315) (lf 8707908112678497615880) (lf 11879686315) (lf 11879686315)) (lf 123709085556937) (lf 17114783987) (lf 927847087629516840)))) (node (node (node (node (lf 1106053) (lf 113262181318734) (lf 1106053) (lf 1106053)) (node (lf 16040583339) (lf 8781505941087655018510) (lf 16040583339) (lf 16040583339)) (lf 102762974726246480931749908) (lf 2056315)) (node (node (lf 1679493) (lf 954875284074168396) (lf 1679493) (lf 1679493)) (node (lf 101717107957911) (lf 828759099197292592) (lf 101717107957911) (lf 101717107957911)) (lf 1826975) (lf 3293509)) (node (node (lf 1269899) (lf 950357388916310052) (lf 1269899) (lf 1269899)) (node (lf 46734412128261) (lf 7674701308757696561188) (lf 46734412128261) (lf 46734412128261)) (lf 13282160193960349040680) (lf 107215269904414)) (node (node (lf 57727112241189) (lf 792721504474628104) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432133) (lf 9002947961154144174142) (lf 14027432133) (lf 14027432133)) (lf 62129856913457) (lf 1080987068958376032))) (node (node (node (lf 4630683653) (lf 1080976072298594380) (lf 4630683653) (lf 4630683653)) (node (lf 12953460909) (lf 1044923084413141012) (lf 12953460909) (lf 12953460909)) (lf 2023647) (lf 140204578889919)) (node (node (lf 5436219401) (lf 8855365006862502707272) (lf 5436219401) (lf 5436219401)) (node (lf 12416639145) (lf 1044936279357980728) (lf 12416639145) (lf 12416639145)) (lf 1990885) (lf 3424599)) (node (node (lf 10551960982613777399822) (lf 950373881725190182) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893181639) (lf 8560081975002093977638) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 13087801516)) (node (node (lf 57728185999369) (lf 6789149491433807593480) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 1153055658985029712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419347153) (lf 864791194616905758))) (node (node (node (lf 9597689991) (lf 1144016572148334646) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376418857106) (lf 1153019371074240532) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1827037) (lf 3350935)) (node (node (lf 1745045) (lf 140751649439752) (lf 1745045) (lf 1745045)) (node (lf 69823216672799) (lf 1099005863165591656) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3228009)) (node (node (lf 319523) (lf 1044957720908464176) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 8560118009296671146032) (lf 114912455614661) (lf 114912455614661)) (lf 132507057823949) (lf 1080963977066709046)) (node (node (lf 8560118009301034123428) (lf 7674674271766769500168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6510223437) (lf 2007157) (lf 102266125484072))) (node (node (node (lf 11342520453) (lf 131954281758832) (lf 11342520453) (lf 11342520453)) (node (lf 7852204069) (lf 1044925284241702948) (lf 7852204069) (lf 7852204069)) (lf 6241820749) (lf 3326245)) (node (node (lf 10805764233) (lf 116010289201200) (lf 10805764233) (lf 10805764233)) (node (lf 17114325175) (lf 6789194542823244169252) (lf 17114325175) (lf 17114325175)) (lf 7449944167) (lf 3441021)) (node (node (lf 56628540153895) (lf 1071972723750453328) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996939) (lf 1153052358302613552) (lf 5167996939) (lf 5167996939)) (lf 132507192058063) (lf 113262785462350)) (node (node (lf 11879686309) (lf 1153055654153191432) (lf 11879686309) (lf 11879686309)) (lf 1008921229322191048) (lf 16577781943) (lf 1144019869743693864)))) (node (node (node (node (lf 1597573) (lf 139650460385406) (lf 1597573) (lf 1597573)) (node (lf 16040386703) (lf 8781587005880947834894) (lf 16040386703) (lf 16040386703)) (lf 1098999269653364884) (lf 17114816699)) (node (node (lf 2080497675) (lf 1008919579114340430) (lf 2080497675) (lf 2080497675)) (node (lf 105015642841255) (lf 1062946279820984368) (lf 105015642841255) (lf 105015642841255)) (lf 1585320401457348696) (lf 3391821)) (node (node (lf 12550627475) (lf 1004407181514620964) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 8560226089090658467876) (lf 125908377215173) (lf 125908377215173)) (lf 132506789404841) (lf 1008913529518686238)) (node (node (lf 31338833174537) (lf 1044923083607834632) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 1153052359242137662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722499121) (lf 864783498035396638))) (node (node (node (lf 11074084997) (lf 1144027566593523790) (lf 11074084997) (lf 11074084997)) (node (lf 16174817457) (lf 6567779561946705330196) (lf 16174817457) (lf 16174817457)) (lf 2023575) (lf 9408965512754617893054)) (node (node (lf 1225023082331226120) (lf 8855446073854818779212) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953526441) (lf 936853186835775550) (lf 12953526441) (lf 12953526441)) (lf 1990887) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 950357389318963242) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 8781478932684030279718) (lf 13893165191) (lf 13893165191)) (lf 15906726059) (lf 116561320181844)) (node (node (lf 128104447402149) (lf 8781397851398063046664) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 1153055660595642472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818464107210014896) (lf 1008908581716361246))) (node (node (node (lf 10134610055) (lf 954868686333313078) (lf 10134610055) (lf 10134610055)) (node (lf 3825623061) (lf 7674701299961603538964) (lf 3825623061) (lf 3825623061)) (lf 2056415) (lf 3408145)) (node (node (lf 3691175943) (lf 140752454795278) (lf 3691175943) (lf 3691175943)) (node (lf 140200686117051) (lf 140753327358060) (lf 140200686117051) (lf 140200686117051)) (lf 15906709733) (lf 3375473)) (node (node (lf 1368227) (lf 950363986925699122) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 8560172052492199690288) (lf 128106595147913) (lf 128106595147913)) (lf 1080994218402152652) (lf 13087801530)) (node (node (lf 163834346430498) (lf 7674701293364533772296) (lf 163834346430498) (lf 163834346430498)) (lf 7583965257) (lf 16443547861) (lf 954857690277511208))) (node (node (node (lf 1138699) (lf 1144026468021420108) (lf 1138699) (lf 1138699)) (node (lf 958485) (lf 801732003874881574) (lf 958485) (lf 958485)) (lf 15101305037) (lf 3326247)) (node (node (lf 12416458901) (lf 116011228725310) (lf 12416458901) (lf 12416458901)) (node (lf 869299194036617376) (lf 8707655926492527198244) (lf 869299194036617376) (lf 869299194036617376)) (lf 16577798375) (lf 3408255)) (node (node (lf 88859811120682653817520134) (lf 140753059340392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 7674701316454277955634) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194319) (lf 123158188548192)) (node (node (lf 11879669927) (lf 792721504877281294) (lf 11879669927) (lf 11879669927)) (lf 1080987069898653896) (lf 17249001705) (lf 8265060171711282511912)))) (node (node (node (node (lf 1597575) (lf 116561118855252) (lf 1597575) (lf 1597575)) (node (lf 1071953479747289230) (lf 1153055654555844622) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 729111) (lf 958573)) (node (node (lf 13892706443) (lf 1080980471687282772) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 828760198708920370) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1153045214564942032) (lf 3457359)) (node (node (lf 1269909) (lf 1044957720103157796) (lf 1269909) (lf 1269909)) (node (lf 8412670172896167502018) (lf 1153049058962374692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789388457) (lf 918826693899681832)) (node (node (lf 26940786647049) (lf 6493992579054663139336) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 8707908145663846449220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577312604388730732592) (lf 105564660285470))) (node (node (node (lf 1613957) (lf 1080987067414872160) (lf 1613957) (lf 1613957)) (node (lf 7717969971) (lf 9002749779680795328532) (lf 7717969971) (lf 7717969971)) (lf 6510288969) (lf 17248952545)) (node (node (lf 10403094675) (lf 1004392885984198664) (lf 10403094675) (lf 10403094675)) (node (lf 138001528610995) (lf 140750643003460) (lf 138001528610995) (lf 138001528610995)) (lf 1925315) (lf 3490145)) (node (node (lf 1319071) (lf 1062965521945559082) (lf 1319071) (lf 1319071)) (node (lf 57729796874309) (lf 1153035864956862502) (lf 57729796874309) (lf 57729796874309)) (lf 15772246187) (lf 139649520787582)) (node (node (lf 128104447402121) (lf 6789194527430081380360) (lf 128104447402121) (lf 128104447402121)) (lf 53331750412361) (lf 9445818463007429755056) (lf 918839887703670814))) (node (node (node (lf 13356032135) (lf 8855355989767643299894) (lf 13356032135) (lf 13356032135)) (node (lf 958515) (lf 1153051256911921172) (lf 958515) (lf 958515)) (lf 1728667) (lf 3359007)) (node (node (lf 1499287) (lf 1004392886789505044) (lf 1499287) (lf 1499287)) (node (lf 17114341567) (lf 6789149506826970382372) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 3424627)) (node (node (lf 10773348921001831055364) (lf 950363987328352312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035209) (lf 8781587024572645507120) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574799) (lf 123158390063200)) (node (node (lf 15772000427) (lf 8707800026287440527368) (lf 15772000427) (lf 15772000427)) (lf 132505178595533) (lf 2023667) (lf 864791195287994408))) (node (node (node (lf 1400971) (lf 1144037463137697888) (lf 1400971) (lf 1400971)) (node (lf 31339772796951) (lf 1071947981517602854) (lf 31339772796951) (lf 31339772796951)) (lf 1810637) (lf 3326251)) (node (node (lf 101165808402580) (lf 127557510103144) (lf 101165808402580) (lf 101165808402580)) (node (lf 9445602264933327044768) (lf 9002812838871671652388) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040911047) (lf 12886237251)) (node (node (lf 12282290311) (lf 140753462091886) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 1153049059901898802) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911055) (lf 131954483134576)) (node (node (lf 16040468647) (lf 936836692953399310) (lf 16040468647) (lf 16040468647)) (lf 1728707) (lf 17248985273) (lf 105565331488822))))) (node (node (node (node (node (lf 90119) (lf 1008906383632629814) (lf 90119) (lf 90119)) (node (lf 11476983951) (lf 1153011674090078222) (lf 11476983951) (lf 11476983951)) (lf 102762974726248130400632900) (lf 135256306679992)) (node (node (lf 1417355) (lf 1080973874617516104) (lf 1417355) (lf 1417355)) (node (lf 93696104730989123407757334) (lf 1044928582776586282) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1843423) (lf 3506487)) (node (node (lf 2080595979) (lf 950352990869733412) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 8781478931584518651940) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 878301993499017246)) (node (node (lf 26940786663461) (lf 7674512142180183867400) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432139) (lf 1153035866164822072) (lf 14027432139) (lf 14027432139)) (lf 62129856946257) (lf 954876383787122766))) (node (node (node (lf 1409359877) (lf 1144024268058640456) (lf 1409359877) (lf 1409359877)) (node (lf 7583703081) (lf 801728704534691860) (lf 7583703081) (lf 7583703081)) (lf 2023635) (lf 14093884496544365527102)) (node (node (lf 3288457225) (lf 7600977402648716738632) (lf 3288457225) (lf 3288457225)) (node (lf 3825655849) (lf 140749435043890) (lf 3825655849) (lf 3825655849)) (lf 106994141370981130044981282) (lf 3473749)) (node (node (lf 120957017735316) (lf 950356289538883622) (lf 120957017735316) (lf 120957017735316)) (node (lf 1630279) (lf 6789194543922755797030) (lf 1630279) (lf 1630279)) (lf 15638012073) (lf 12886310947)) (node (node (lf 31339370061833) (lf 8781388844198808289288) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858267791) (lf 8781713142954398154832) (lf 114912858267791) (lf 114912858267791)) (lf 132507191877809) (lf 1008900885134966814))) (node (node (node (lf 1006706695) (lf 954865387798429750) (lf 1006706695) (lf 1006706695)) (node (lf 837769598262853778) (lf 6789203541226405904404) (lf 837769598262853778) (lf 837769598262853778)) (lf 614427) (lf 3219847)) (node (node (lf 1220755) (lf 1004403881100640264) (lf 1220755) (lf 1220755)) (node (lf 1126002723126591642) (lf 140751448309840) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8929278100447367282850) (lf 3342691)) (node (node (lf 1843361) (lf 1004403883784994864) (lf 1843361) (lf 1843361)) (node (lf 99135164195684672269221896) (lf 1153049059365027882) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507057873101) (lf 918841538581725238)) (node (node (lf 128105521160357) (lf 9002803816279254106120) (lf 128105521160357) (lf 128105521160357)) (lf 53331750395977) (lf 16443662515) (lf 1144019869072605214))) (node (node (node (lf 11342520455) (lf 113262584086606) (lf 11342520455) (lf 11342520455)) (node (lf 466965) (lf 801730904363253796) (lf 466965) (lf 466965)) (lf 6510321749) (lf 3195173)) (node (node (lf 12282159239) (lf 140751649538068) (lf 12282159239) (lf 12282159239)) (node (lf 17114325179) (lf 1153012775078117412) (lf 17114325179) (lf 17114325179)) (lf 15369543845) (lf 3375485)) (node (node (lf 8412490009117514285188) (lf 950373883738456132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249731208) (lf 1153049059767681072) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140203907735787) (lf 112163072270412)) (node (node (lf 11611234469) (lf 8781695088973470040072) (lf 11611234469) (lf 11611234469)) (lf 132505178579145) (lf 16577880247) (lf 954868685393788968)))) (node (node (node (node (lf 1138821) (lf 116560716202068) (lf 1138821) (lf 1138821)) (node (lf 16040419471) (lf 1153025967741452302) (lf 16040419471) (lf 16040419471)) (lf 134704470204565) (lf 1040507)) (node (node (lf 1679533) (lf 1008918479602712652) (lf 1679533) (lf 1679533)) (node (lf 105015777091751) (lf 882802294725836848) (lf 105015777091751) (lf 105015777091751)) (lf 1843297) (lf 3408201)) (node (node (lf 1532059) (lf 1004400584444756004) (lf 1532059) (lf 1532059)) (node (lf 97926681079912863791333380) (lf 8560145024297365651492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 108807456308923179341512744) (lf 900827138461597726)) (node (node (lf 31339370061863) (lf 801728703729385480) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832771277) (lf 1153035866567475262) (lf 14832771277) (lf 14832771277)) (lf 62129856716849) (lf 1144037463741677664))) (node (node (node (lf 4630814725) (lf 1144026467081896012) (lf 4630814725) (lf 4630814725)) (node (lf 16174686381) (lf 1062937482922655764) (lf 16174686381) (lf 16174686381)) (lf 1826967) (lf 9445881521099734106334)) (node (node (lf 149538950201352) (lf 8855446071655795523656) (lf 149538950201352) (lf 149538950201352)) (node (lf 12416639145) (lf 1062950677867495480) (lf 12416639145) (lf 12416639145)) (lf 1876163) (lf 3473751)) (node (node (lf 10551960982613777367054) (lf 1044957720237375526) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503794375) (lf 1153018272770555942) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 109964250415176)) (node (node (lf 97318121824421) (lf 7010510420318724866056) (lf 97318121824421) (lf 97318121824421)) (node (lf 8191291231262545068174) (lf 8781713156148537688168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419314385) (lf 105565599809566))) (node (node (node (lf 10134560903) (lf 900825490804768822) (lf 10134560903) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 7674674278363839266836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1810635) (lf 3178761)) (node (node (lf 14295408773) (lf 140752454746120) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 140753058922600) (lf 106115691405495) (lf 106115691405495)) (lf 7047258149) (lf 3309929)) (node (node (lf 352291) (lf 1098994319367241776) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 8707691961886615994416) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823917) (lf 1080971125167358006)) (node (node (lf 8560118005452542083208) (lf 8560117987306438590472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7583965261) (lf 7852564565) (lf 105564660367400))) (node (node (node (lf 13490004101) (lf 139650863153278) (lf 13490004101) (lf 13490004101)) (node (lf 7852204053) (lf 1098968479770247204) (lf 7852204053) (lf 7852204053)) (lf 761941) (lf 3162407)) (node (node (lf 12416458903) (lf 122607358967856) (lf 12416458903) (lf 12416458903)) (node (lf 17114325151) (lf 7010555471708161441828) (lf 17114325151) (lf 17114325151)) (lf 7047274535) (lf 3506557)) (node (node (lf 10846928731713944436742) (lf 1099000918584492112) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893214411) (lf 1153055656837546032) (lf 13893214411) (lf 13893214411)) (lf 16175194343) (lf 116561118781524)) (node (node (lf 15906250925) (lf 1153002877996924942) (lf 15906250925) (lf 15906250925)) (lf 1080978823360118984) (lf 17249001717) (lf 7527172394363048755240)))) (node (node (node (node (lf 1138823) (lf 109964049088584) (lf 1138823) (lf 1138823)) (node (lf 16040583311) (lf 1153035863346249742) (lf 16040583311) (lf 16040583311)) (lf 1098995421161226388) (lf 16846315707)) (node (node (lf 2080497671) (lf 1080977173152399438) (lf 2080497671) (lf 2080497671)) (node (lf 135801968418983) (lf 1071953479075741744) (lf 135801968418983) (lf 135801968418983)) (lf 1585320401457348688) (lf 3457357)) (node (node (lf 12550627467) (lf 950373881590972452) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 1153035864822644772) (lf 117111478853765) (lf 117111478853765)) (lf 15638257865) (lf 1080971123556745246)) (node (node (lf 57728185999399) (lf 1098966279136378888) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 1153055657777070142) (lf 1695823) (lf 1695823)) (lf 62129454063665) (lf 8264898036627138740254))) (node (node (node (lf 13221568645) (lf 1008922876307046484) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833321) (lf 6789140490831622602772) (lf 132503030833321) (lf 132503030833321)) (lf 1108007568218308758) (lf 17249067249)) (node (node (lf 149538950479880) (lf 8855446074954330406990) (lf 149538950479880) (lf 149538950479880)) (node (lf 1581241) (lf 936856485370658884) (lf 1581241) (lf 1581241)) (lf 1892547) (lf 3408225)) (node (node (lf 8191210140627843104910) (lf 950360687853895722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503777927) (lf 8560145025396877279270) (lf 15503777927) (lf 15503777927)) (lf 16846282987) (lf 123156846370912)) (node (node (lf 97318121824393) (lf 1153012773199069192) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 1153052362329145452) (lf 1712209) (lf 1712209)) (lf 8892402629997261095088) (lf 1080966175754420254))) (node (node (node (lf 11208351879) (lf 1008911881861857334) (lf 11208351879) (lf 11208351879)) (node (lf 7852204083) (lf 1153025968144105492) (lf 7852204083) (lf 7852204083)) (lf 1826971) (lf 3457297)) (node (node (lf 1237139) (lf 116009215361044) (lf 1237139) (lf 1237139)) (node (lf 12953575607) (lf 140753461575790) (lf 12953575607) (lf 12953575607)) (lf 16443580645) (lf 3457393)) (node (node (lf 1400995) (lf 1004407182454145074) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1153029268558086192) (lf 128107132035269) (lf 128107132035269)) (lf 1080994218401956012) (lf 109964250529864)) (node (node (lf 1342130965958639626) (lf 8560145008904202862600) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 7584096337) (lf 134706416615636) (lf 1008900885806055464))) (node (node (node (lf 2885804043) (lf 1080980471284629588) (lf 2885804043) (lf 2885804043)) (node (lf 7852040213) (lf 828753601639153702) (lf 7852040213) (lf 7852040213)) (lf 1843421) (lf 3162411)) (node (node (lf 12416360585) (lf 122608298491966) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231119024) (lf 1153018272636338212) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15638257863) (lf 3441023)) (node (node (lf 12282306727) (lf 140753059438696) (lf 12282306727) (lf 12282306727)) (node (lf 1679437) (lf 9002866889763781591090) (lf 1679437) (lf 1679437)) (lf 17114718443) (lf 123158187999299)) (node (node (lf 11879669903) (lf 801728704132038670) (lf 11879669903) (lf 11879669903)) (lf 696403) (lf 17249001657) (lf 8265069178910537269288)))) (node (node (node (node (lf 1597579) (lf 123158188621920) (lf 1597579) (lf 1597579)) (node (lf 1071961176731369614) (lf 738678309751390228) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 974919) (lf 1711434936395595868)) (node (node (lf 10671480967) (lf 1144030866470584404) (lf 10671480967) (lf 10671480967)) (node (lf 9076626847213796245654) (lf 882803394237464626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1013431976714698912) (lf 3539279)) (node (node (lf 1319061) (lf 1099000915631702052) (lf 1319061) (lf 1319061)) (node (lf 7822338331541218279556) (lf 1153051257985663012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241481) (lf 1008898686447255592)) (node (node (lf 57727649128485) (lf 6789140484234552836104) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 1153051260133146692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192107241) (lf 900814494077878302))) (node (node (node (lf 11074183301) (lf 1144037462198173792) (lf 11074183301) (lf 11074183301)) (node (lf 102816619585683) (lf 1153011674492731412) (lf 102816619585683) (lf 102816619585683)) (lf 761931) (lf 17248952513)) (node (node (lf 12013707411) (lf 1004393985495842824) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 1044949473497514064) (lf 855786745484361882) (lf 855786745484361882)) (lf 1925283) (lf 3514795)) (node (node (lf 12953329823) (lf 1098994318964588586) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 8707908129171172032550) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 139651064365182)) (node (node (lf 101716705222821) (lf 7010555456314998652936) (lf 101716705222821) (lf 101716705222821)) (lf 5436465225) (lf 1990771) (lf 927847086958428190))) (node (node (node (lf 7305658333200028598407) (lf 8855392018564662329398) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3422855189) (lf 1153052356423565332) (lf 3422855189) (lf 3422855189)) (lf 2056395) (lf 3473695)) (node (node (lf 10671546515) (lf 950352989795991572) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 7010510435711887654948) (lf 140200686117023) (lf 140200686117023)) (lf 15906676933) (lf 3252619)) (node (node (lf 95119098552453) (lf 1004407182856798264) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747652) (lf 9002947953457562779696) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826438324303) (lf 131954483085424)) (node (node (lf 129205167038635) (lf 8781587002582412951560) (lf 129205167038635) (lf 129205167038635)) (lf 123709085573321) (lf 2089207) (lf 105565599891496))) (node (node (node (lf 1663115) (lf 1144046259230720112) (lf 1663115) (lf 1663115)) (node (lf 34638441930791) (lf 1098969579281874982) (lf 34638441930791) (lf 34638441930791)) (lf 794719) (lf 3178801)) (node (node (lf 101165137297544) (lf 127558315409512) (lf 101165137297544) (lf 101165137297544)) (node (lf 1153027619828400288) (lf 1153019372147982372) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16040911015) (lf 878294296917508126)) (node (node (lf 15503646887) (lf 720654014831771656) (lf 15503646887) (lf 15503646887)) (node (lf 12249052440094493458500) (lf 1153055656971763762) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 17114718415) (lf 139650862964862)) (node (node (lf 12819243151) (lf 1044923084010487822) (lf 12819243151) (lf 12819243151)) (lf 1990867) (lf 16443580601) (lf 900819992575541302))))) (node (node (node (node (node (lf 548871) (lf 1080963977670688822) (lf 548871) (lf 548871)) (node (lf 16040419495) (lf 1153014972625010702) (lf 16040419495) (lf 16040419495)) (lf 102762089264516544363790356) (lf 140753999036600)) (node (node (lf 1679499) (lf 1144024269400817736) (lf 1679499) (lf 1679499)) (node (lf 105015777091763) (lf 1098971778305130538) (lf 105015777091763) (lf 105015777091763)) (lf 1827023) (lf 3350935)) (node (node (lf 1302683) (lf 950356289404665892) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 9002839860469435924516) (lf 1613893) (lf 1613893)) (lf 62129453998121) (lf 107214867251230)) (node (node (lf 31338833174565) (lf 738678308946083848) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 1153051259327840312) (lf 130305886871749) (lf 130305886871749)) (lf 62129856946225) (lf 1008919579315667022))) (node (node (node (lf 2483101701) (lf 954875282731991116) (lf 2483101701) (lf 2483101701)) (node (lf 167133284016168) (lf 828750302298963988) (lf 167133284016168) (lf 167133284016168)) (lf 1728663) (lf 14093884494345342271550)) (node (node (lf 5435940873) (lf 8265060189303468556360) (lf 5435940873) (lf 5435940873)) (node (lf 12953526455) (lf 882806692772347960) (lf 12953526455) (lf 12953526455)) (lf 1892581) (lf 3490133)) (node (node (lf 10551960965571011592206) (lf 1004399485067329574) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302198343) (lf 7010555472807673069606) (lf 5302198343) (lf 5302198343)) (lf 8855486620552901755048) (lf 12886311075)) (node (node (lf 57728186064937) (lf 1153011673687425032) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 1153051260938453072) (lf 131405666967695) (lf 131405666967695)) (lf 141303419347177) (lf 1080958479173025822))) (node (node (node (lf 2617319431) (lf 1008908583326974006) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 7010564470111323176980) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1007643) (lf 3252619)) (node (node (lf 14295408787) (lf 1044951121154342920) (lf 14295408787) (lf 14295408787)) (node (lf 9224227823600260169882) (lf 1062977066146562152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876069) (lf 3178857)) (node (node (lf 15101075617) (lf 950373882396278832) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 1153051258388316202) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507057873069) (lf 927848737836482614)) (node (node (lf 128104447385737) (lf 1153018270757289992) (lf 128104447385737) (lf 128104447385737)) (lf 5436448841) (lf 16846315699) (lf 8855355976573503766558))) (node (node (node (lf 13490004103) (lf 116561118969940) (lf 13490004103) (lf 13490004103)) (node (lf 958521) (lf 828752502127525924) (lf 958521) (lf 958521)) (lf 6510321741) (lf 3227941)) (node (node (lf 10805764245) (lf 116009483894820) (lf 10805764245) (lf 10805764245)) (node (lf 140200551866527) (lf 9002776810074652622884) (lf 140200551866527) (lf 140200551866527)) (lf 9003074085041038983332) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 140751649931332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 8781713125362212110384) (lf 5302231115) (lf 5302231115)) (lf 132507192090831) (lf 112163273834572)) (node (node (lf 130303739125925) (lf 1153049057083326472) (lf 130303739125925) (lf 130303739125925)) (lf 132506252353741) (lf 17114783975) (lf 1008911880922333224)))) (node (node (node (node (lf 1204357) (lf 123157785968736) (lf 1204357) (lf 1204357)) (node (lf 12819161231) (lf 1153029266276384782) (lf 12819161231) (lf 12819161231)) (lf 1098999269653364932) (lf 17114816755)) (node (node (lf 112161729888388) (lf 1080976073640771660) (lf 112161729888388) (lf 112161729888388)) (node (lf 101717107859607) (lf 936845490254381104) (lf 101717107859607) (lf 101717107859607)) (lf 12986944728738600517712) (lf 3424585)) (node (node (lf 10671579283) (lf 1004403882979688484) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 9002866882067200196644) (lf 117111747322053) (lf 117111747322053)) (lf 13282128667113555558440) (lf 918841536971112478)) (node (node (lf 26940786663433) (lf 828750301493657608) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513101) (lf 1153049060707205182) (lf 15906513101) (lf 15906513101)) (lf 62129722695761) (lf 1144046259834699888))) (node (node (node (lf 1122437) (lf 954876382243618894) (lf 1122437) (lf 1122437)) (node (lf 12953460905) (lf 1098966279941685268) (lf 12953460905) (lf 12953460905)) (lf 2023623) (lf 9445881521099733975230)) (node (node (lf 1225023082331226120) (lf 8265069198701746569292) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1515703) (lf 1071957877122252856) (lf 1515703) (lf 1515703)) (lf 1876131) (lf 3490139)) (node (node (lf 88521357582479) (lf 140752454991910) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 7674674288259443916838) (lf 13490512007) (lf 13490512007)) (lf 16846266603) (lf 112163273670732)) (node (node (lf 101716168335525) (lf 7674593206973476683784) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297806) (lf 1153051262549065832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419314353) (lf 918836589168787486))) (node (node (node (lf 11208302727) (lf 918839889314283574) (lf 11208302727) (lf 11208302727)) (node (lf 466995) (lf 9002839851673342902292) (lf 466995) (lf 466995)) (lf 2056413) (lf 3293449)) (node (node (lf 1237015) (lf 87970460360718) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 1071986464424575084) (lf 12953575611) (lf 12953575611)) (lf 7315693605) (lf 3342697)) (node (node (lf 417827) (lf 140751649767472) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1153022671488221232) (lf 110514274869385) (lf 110514274869385)) (lf 132507057627309) (lf 1144021519950659638)) (node (node (lf 8560118009301034123400) (lf 8781478916191355863048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 62128917192777) (lf 958549) (lf 918828893258481704))) (node (node (node (lf 13490266249) (lf 954875283671515212) (lf 13490266249) (lf 13490266249)) (node (lf 303125) (lf 140748495519780) (lf 303125) (lf 303125)) (lf 761933) (lf 3211559)) (node (node (lf 12416376969) (lf 116010826072120) (lf 12416376969) (lf 12416376969)) (node (lf 9371810785588751548574) (lf 7674638258362913259556) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7449927719) (lf 3359103)) (node (node (lf 10847144912192706764834) (lf 140751650029648) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772278987) (lf 9002839868166017318962) (lf 15772278987) (lf 15772278987)) (lf 140203907735759) (lf 116561320345684)) (node (node (lf 15906218149) (lf 738678309348737038) (lf 15906218149) (lf 15906218149)) (lf 1080987069898670284) (lf 16577896681) (lf 8265042157312772997160)))) (node (node (node (node (lf 1204359) (lf 112163072344140) (lf 1204359) (lf 1204359)) (node (lf 855780697633505422) (lf 1153049057485979662) (lf 855780697633505422) (lf 855780697633505422)) (lf 729159) (lf 16846250171)) (node (node (lf 5301854223) (lf 1144027567935701070) (lf 5301854223) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 1098975076840013872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457315920) (lf 3490125)) (node (node (lf 10805797013) (lf 1004417077119418404) (lf 10805797013) (lf 10805797013)) (node (lf 125907571875973) (lf 8707908128071660404772) (lf 125907571875973) (lf 125907571875973)) (lf 15638257833) (lf 1144021518340046878)) (node (node (lf 57727112241161) (lf 140748226887688) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 8707800059272789360708) (lf 61028331806735) (lf 61028331806735)) (lf 13577312605488510795824) (lf 819749700785061918))) (node (node (node (lf 1220741) (lf 1080980470345105492) (lf 1220741) (lf 1220741)) (node (lf 132504104607917) (lf 7010501419716539875348) (lf 132504104607917) (lf 132504104607917)) (lf 6510288981) (lf 17249067233)) (node (node (lf 1204243) (lf 116009215262728) (lf 1204243) (lf 1204243)) (node (lf 1515689) (lf 1062957274937262148) (lf 1515689) (lf 1515689)) (lf 1892515) (lf 3440993)) (node (node (lf 8191210140627843072142) (lf 950367284923760682) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 1153025969352065062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943819) (lf 123158389948512)) (node (node (lf 101716168335497) (lf 7674611221371986198536) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412365) (lf 1153055660864077932) (lf 53331750412365) (lf 53331750412365)) (lf 9445818464107209818288) (lf 1144016570537721886))) (node (node (node (lf 13355835527) (lf 1080969475899916342) (lf 13355835527) (lf 13355835527)) (node (lf 417829) (lf 1153035863748902932) (lf 417829) (lf 417829)) (lf 1728715) (lf 3490065)) (node (node (lf 1302679) (lf 122606285127700) (lf 1302679) (lf 1302679)) (node (lf 106115691372703) (lf 140753864228980) (lf 106115691372703) (lf 106115691372703)) (lf 15638241477) (lf 3482023)) (node (node (lf 1466531) (lf 1099000916571226162) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 8560226095687728234544) (lf 114912455598217) (lf 114912455598217)) (lf 1080994217999302828) (lf 112163273785420)) (node (node (lf 12550774955) (lf 1153025967338799112) (lf 12550774955) (lf 12550774955)) (lf 114912858317001) (lf 2023543) (lf 1080958479844114472))) (node (node (node (lf 1171595) (lf 1144030866067931220) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 936839992696242214) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3195179)) (node (node (lf 12416458889) (lf 116012436684880) (lf 12416458889) (lf 12416458889)) (node (lf 1153027620231119008) (lf 6789203550022498926628) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15638257831) (lf 3473791)) (node (node (lf 11342766215) (lf 140753327775852) (lf 11342766215) (lf 11342766215)) (node (lf 59928551710789) (lf 1153025970157371442) (lf 59928551710789) (lf 59928551710789)) (lf 16040943823) (lf 123158390112352)) (node (node (lf 12819243175) (lf 828750301896310798) (lf 12819243175) (lf 12819243175)) (lf 942163) (lf 16577798329) (lf 8265096200508301541416)))) (node (node (node (node (lf 1597587) (lf 131954281644144) (lf 1597587) (lf 1597587)) (node (lf 1071961176731336846) (lf 747685509006147604) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 581655) (lf 2089087)) (node (node (lf 13892706439) (lf 1080987068757049440) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 936846589766008882) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564941984) (lf 3375445)) (node (node (lf 14832378005) (lf 140751649669156) (lf 14832378005) (lf 14832378005)) (node (lf 8412634141899923931268) (lf 1153052357497307172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175145161) (lf 107214598930486)) (node (node (lf 31338833158153) (lf 7010501413119470108680) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 8707908152260916215888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 141303419363565) (lf 918828892587393054))) (node (node (node (lf 13221666949) (lf 1144046258291196016) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 8560081965106489327636) (lf 133603213631667) (lf 133603213631667)) (lf 1007709) (lf 17248821441)) (node (node (lf 12013723795) (lf 950352988990685192) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 1062963872007028816) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1990851) (lf 3539297)) (node (node (lf 15100813471) (lf 140751649718314) (lf 15100813471) (lf 15100813471)) (node (lf 57729259970569) (lf 8781695105466144456742) (lf 57729259970569) (lf 57729259970569)) (lf 7584194661) (lf 107214867447862)) (node (node (lf 97318121808009) (lf 7231916385199915925512) (lf 97318121808009) (lf 97318121808009)) (lf 62128917192783) (lf 111830139851395719213236274) (lf 954868684722700318))) (node (node (node (lf 1122313) (lf 8855446061760190873654) (lf 1122313) (lf 1122313)) (node (lf 7852154917) (lf 1153055654958497812) (lf 7852154917) (lf 7852154917)) (lf 1663131) (lf 3490079)) (node (node (lf 12282159251) (lf 950357387842568212) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 7674593222366639472676) (lf 12819325111) (lf 12819325111)) (lf 15906676901) (lf 3449251)) (node (node (lf 125905692598437) (lf 950367285863284792) (lf 125905692598437) (lf 125905692598437)) (node (lf 936859236700815496) (lf 1153035865627951152) (lf 936859236700815496) (lf 936859236700815496)) (lf 69826438291535) (lf 139651064479870)) (node (node (lf 12550758539) (lf 9002947931467330224136) (lf 12550758539) (lf 12550758539)) (lf 132505178595529) (lf 2023655) (lf 900825489865244712))) (node (node (node (lf 10403045515) (lf 918844288031883336) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930775) (lf 140748629737510) (lf 34638441930775) (lf 34638441930775)) (lf 778319) (lf 3211569)) (node (node (lf 101165808402568) (lf 134155385176180) (lf 101165808402568) (lf 101165808402568)) (node (lf 565315) (lf 7010591500505180471332) (lf 565315) (lf 565315)) (lf 16577781927) (lf 94568940027934)) (node (node (lf 15503515783) (lf 7674485120582419595272) (lf 15503515783) (lf 15503515783)) (node (lf 12249124497688531386436) (lf 1153025970560024632) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9372026984762366017742) (lf 139651064529022)) (node (node (lf 16040583345) (lf 1071944681774759950) (lf 16040583345) (lf 16040583345)) (lf 1728659) (lf 17248886969) (lf 918834391085056054))))))
set_option maxRecDepth 524288 in
private def p19682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6a621c2cb188531261388afc8d071b7c3414c458bbe176c2624c4398621f643738c43188a307a623c475082531166158c3c988730c43ec84810dce111c5e1865b18792f2624580d705c62f224e4c48b05c627223e9c5cf0fa530be15a87cc85bb122416e8bc48cb730bc32d46118c22183c2624c4187fa183c2e44c3f864a10d2209c3f90825103e187840e987b2f1c3e98c3987f211e461c4c3b87f2103a35dc6bd0d7530e60658412986f02f41224c35865e10d22b2c5190ac930ce2ac85988af3030c06587d307ea10dc20445758aea15e426246e78dce1f64618c7cd05a61f2a617c6f10d650b5e24582d701c604ca373c6e70f95309e0a2847502491b9e3e681430dcd1f3e28f86068dcf051c3ea82b50dcd051e24281468dcf309c3e9846d021a0fd42e58437185e18f45e387d70d6a183437486a10dce102430e80c30a82049423d87ce985f0b3c17b4c2d8c1a2f1c60f8c2b8d6630a637886ee984f11e40868c1b02861f3260fc4810bb20b2c3114c1d83c2131231fc2e101c62f320a3c1470c7d306e0658124983303240628020980f121423a849e97cf1ba4373463f88ea18fc24f468d86921a84374868c93b70ad44ed46a38dbe1a8a5e0c3f5086e10244efcbdb178d2776172862e85a7184c2ee84890c720b4c31749db8282274e06b80fa8acb17742448511098a18442b2862c9397036c07d453587f2174c29a84c48cbf1af432f49c981ae2f322abc4850aad056e016815a936f11e4208447788ee0c3c20849a18a0213fc21a466d82a61404336416f84fa13bc0b740079396001c13189a082c3055c0b049af8a5601d603a81d4930b0a5421a416f8292061c0b748a5800e301c452497f9812198a370c1570b8a092236ec1570b8e0922345c6b10d151b2e0a786628d8b13cc26246c1865e008233bc157002e092233ac52b177d19c62c085528cdf2f9c293466d80b60602206c03f0819045636e86ca8227045408980208c8b13ac2c5850a86470c041c8832289b305445e0416782a213640b3464389be0ab60a8816684db13dc0c0805900b617cc21a41af80ae10d20b4c3010645058e271804982a2058a003c049000d058605e8bfc829f1b84336404982a2052c0a6814f135e26dc4e48161035e272c0b4826504ce26144ef80bd009105a60a589af02c206bc4e5814f139205441568985007a05a4271826713bd05860a689b703a6058413689de800f001c0a8864309be07bc0b14643800e074c33a45bd82a20104272816684db054412d82731392261401e80bd02ce12ac0eb824a83a70544271803902cd01260eb8bfc800f16f44e48007049e272a003c5bd139219c400381e704da27040e289d913b6164426481af135e13b40c186c104da27040e289d913b6164426481af135e13b40c1828113a63074321866d041205c4024897e800f19c40e289d9035e26bc27685bd1392060c4db8c1903a608ec33b86450cde05c400386c513b6132432546c583de19c601c86708d8305bc60f866c8ce316f44e4815102d2138c12d89de8c8f191c338464b980a14a433d84a50c961b122dec1511836261401e85bd02d2137c2718675984e276a2decc1b130a02f401e818302a230a44db8c2b0cea272c0d781c5183226bc4ec827703a613b45de86770cf212fc2de85c50c2a191432389df0cde1b04265817117ee001c021897f094a0084295811513ba0854161467583de19d2608c5530cfb14bc29884628ceb30a44db81d30cea190c33e89db030609b44e0826713be089c2c88c1113b130ae6148c1b130a02f40a88bfd048a277c13b8c1904ce272a60cc9b703063062614cc1b130a02f40a881e713b6075c5fe8c278c36277a612c227184719b4370867c855b09944e5827313be0ab4610c15109c617140b4800f0491306e1328c1b1395307e3218c1d8d8e142a60dc27313be17ec4f04c19835e07144d789d909da05bc33786450cee074e0e9852903de276a608c5f913c1301629481d284db05440f58bfb139630144c2826d13be138c6084c178cde1b8c33b416182a200e40b04c15821a0b02609c15102d1304601c8168981f0c0402084e5063d30360a5816e9817054426c816298131b8433a4c07823a2642602c03d03d62fec4e5815102d212ac26c84e313be09544e48bbd180717843024c01865e0d8a5ffc47908252ff62e2824a97f700e40de8bf982a205820b2c151008213940b246678dba199a2abc471093915562aa84a90aad2fde0a6804902e12fd632888ab8de2196a452c9a104de26121dec3bd114a22a41dc88aa914b0f341e188a4877b0f4c1e383bd11612fc65f88bb297e7011c276817097e32edc2c18bb897df0fe421a4bed832206144d14beb890a18ec24f4be9820e04c25e9c48717a52f9e1a6843497cb14d42bf4be3858a2f8630b861509891036180840d09c20c8a29bc15109ca05a229ac5370a6a118a5efc36f08c614d41d94bdd8212042c0104bdb8d6a2f6637486a097af0dc41d9462b891210d4315846297ab121c195836d07ae0eb25e9c32b07612f461b68392979f0abc07f42bf8c46197c35e86f8857b0afc23082bc821f03740878138979b04440994bcb885e01bc1b04bc982762f125e3c47d086e11942494bc5820e04ca5e1c0d1025101e603c807d08c52f0601e8168977f05340e94bbd817a09225ddc14902b5) (ReplayFast.packedGroup 6 0x3f2136c81d103e0f54452872704da0adc16b8239044a103a136c641091232ec65e80fd0a2a0b5c11c80db01b20604112826d03262ca2340c0c30d010e261fc8463082200ec1c48ca08d1b0c24235868d080d331e2088cc580760c7a661c5c717051a26344861c998311d45f54cbf80ee023a64ec47902490ba61ef8c9c8267041c07182e9026532f62928cbb8c1218142ee864099730e0465bc4430c3932d601d8168991710c4219836119161812340c5cf0811002611380090d0132ce04b864a99630bb4657c6130c5d32b634d865c986b014c61a4cab84e22c72654c60d0c41329e222837c994b110c3104ca383be0b0a650c079011d2f0e4558c290f971f2c5e146498122025c324456786de159c1d54c9f8122025c40c836d0afa0eba29fc53f0c3932261658c89183d327619583ac9937021c0104c998bae177464c4c93864a0cac6494c9985322082645c5cb1915325e193839a992b017c0564c9398e22062648c0350639323e1718808991b02440564c8b860e1012361c0e50d85322637c865f0259321e31d849a97b72f6c2024c8597b21ad42494c838612101c1bd8c818d2a1a9263fc40717b21ad42484c7d81ba008263dc60d0901165e2a0859698f304344044c778a0a181263ac4e1063d31ce23a849c98e30d9c1cd4c6f888a0e6a636c4cd177531362488bdb081130162fd8412894b00242524bf389ae0c7a5f6c175053d2f7e1b383988de30b2414c46e986560d72371c3ad10311b7e192841d064e188440c855907611b6e018803508211b5e07286d180a210d2367c47109351b0e06f80208d231a6434845358ba214d2325c47f0de105360a6864a8acb18d42b246bd890e2f7a29bc0390a6d1ac623e8c4c82b713440ad4075829601d2357c18f17d9188e0cb8bf2892f0534602412b890604aa0b6c14b02d90c3623e849682e3052c0b841d5829a075217fc2ff06190e6e23f839a88130fd4204440587ea1012205c3f50815125623e84948903120431141278906049a096c4830259189624086248c431204310439f88fe0e7a1ccc47f07310e7623f839c88931af422446578d7a195a332c6e30cc91a5636b86948cab1b5c32a45bf8dbe16fa355c6df0d551a4e37486928d0f1a1c36846ad8d0e1b3a327c6b10c9d16fe36d85be894b1b0c25244498d5e1122210c6ad08411aae355842082e7052c0b9448f88fa123a094c0d1090604a2248c47d092130de2e280bf051609225fec10702762fa606b81328c4f120431349cb855e272a5ebc157186d26de1fc89b6935f05344d74bcf89162fa25e2c15717f92ef62438bd686370c0418d432186020c822e4c3fd0b9103061ff80c08303054c0c044a1890a128224fc485093d1276242849c8937121424d441187f2104220ac3f908290dce1828372863b0c0418e431f86020c7a1d6c48707590cde1818336875f121c1d743ab890e0eaa1d8c48707610ece24383b28c671224319462d891218b2125c157049509360ab824c8493055c124424582ae0912123c157048d2e0e0ab8bbc9703036c5e74137891604da5aec48b178904c624581308267122c0994135891604d2317c4890c5d18c62448630821f122c08749618042306406a80f8881f207c5ae85cf1036103c40b85550a822d6209cc48b027109b64b08b8304da100c5978b81031205945804c6b865a10d2630c3c90a822e9a378c127088a0e6a354c36706f51a8635a86e90d421acc37886a907ea101421085cb0bb231843004c69890e0cac21a4c6787822062632c0fb020210cc02f86050a0a0d224eec4890bba2772631c35308690f8e242847307c61272630c6351041317e184881698bb18dc41046978d7a1a5a344c6890dd9313e2428c4e98b7177431a8c598912277630989dc85cf035c173449388fa124a347c6df0d1d1bbe37884810dde188a620c5e1055e181a61ec3ff086930c62f484890ab20bac319440787ea101a617c061016930ae1938346983b025c40c4c1b8bba180a5ffc05f044a02ca324cbd51031002600486b10c912f360c28a8a9787120c1658bc28d4f036c3fd46898d7a1a9a32cc6890cb12c9e4f289a5031626ca34cc6f10d312bb63008c410ac9103e1fc840e88ef0fe423b46d58dae1b524dec4330c051f662ef85110c011e464de8b2703122bb215fc481057d0a6623e84690c1a1e4214bc29708660a6215fc2bf02511f5e06589ca8c7f122c31f47d587ea0c2420247d388f2306a3e8c6f10d5210822f1c5e30bce13123e6c3f917fd1f2e2238c1e8f93095c533469b8dae1a6a3c8c6231856124a173c48b05ce2f3216bc2d70faa051c3e642d78f9a050c16b46e797c230722bcc2cd05e50b5e61887d90dce11a461e86b30de21bbc30682d70f22307c3e486b50dd21a84617857913950b5e37387cb0f9a30f435986f10dde30c43ec860d0c7a1f5c09e87d10f92041c16b448f88760f3c247457981961f4c2bc4c5787fa118a60ec2df05820b0c11f8c1c988701e40104bc188ca173c5e047cb8f9a050c61786e70f96314c3e447cb8f961e443e681470faa30c462187d88f971f3406b82d10f9531562428475028a127a629c5e10c0531463068c1e989f11cc1f3849a8fa3122c24085d90c461884164855b0f961f4408880a102690b4624582d0989b10ec1e8849085a30b445e646618d121982625c5e105be)) (q (ReplayFast.packedGroup 6 0x323c1e88bc70d7e196435a8bd90b02119421b87290e4e1c94395813b0f36319c30286070b9618d42048405104200ac1848c2d102e1fec06d8c1d00be01940358087016a02b40108093012a02dc0044393903a206c13688150d42323c1e88bc70d7e196435b868f0d6a2f64232843705ae018409d879b18ce32ec07585cf081210141838c5f102a0b5c030847b197a0d1c19283271032121c1ed836d086a0e4c4b785a712d132f640a82d700c20994137808b016a01c45fc8191009e2b6a65dc0fd01b61fec61688210c6a0a944e84c8f87a22f1c35a8bd90d661a644558465086e0adc07b80ed055e0b5c3fd80610276173c3cd840518ce034461683091042205c244863513c2232c1ed843510320c946594c3d8bba18b24e2cc8f17f91a8640f881d103611941368815091e1ad45ec86a1086e327c1848817138a30c63cd80d70e4e1cac3408bcf197603ec02582b7011601c24e2c81d04da205440f83cf0d42206c232848f0d6a2f6421b86b70d1e327c18488170d721b5435f86590e4e1cac34089c5187a32ec15b805f18620b5a64fc5cf0809172611f85c8991b10c407e4c338bb231ea350c81d04da205440f83cf103610dc23284910d6a2f6434086a0972f02440528c3307651a8609d879b103a09b440a881f079e206c21b846509221ae436a86bf0cb21adc34786a100be03ac07b8c3105ae01ac61e88170aaa0fcc18e854106122e5a61ec7270e561a8440d881d086e09b440a881f079e119424886b70d1e1afc32c86b90daa017c61882d700ca01ac6338c3d07e2121c6468505068e0c9464f4c8d86da121c23d87270e562f743038641191a327e21a83ff19353236243842308c631e63098808987b207440d843718ce09b440a881f079e119424886b70d1e1c9c3958c790a0a0d1c1928327010e20640108487187931e640e843718ce119424886bf0cb2181c3208c9f015930c6283822506920d1c059859906120c9419380910ab2205c40c836d07651a8640e881f04da20541e7881b086e119424886b50d261a8440b854106120e0a350c81b103a10dc1368815103e0f3c23284910d6e1a3c35089c5183b0adc07e49c588f620741368815103e0f3c40d843708ca124435986991156109c21680db0ff620246168c791042184c231836d07e2206464f832718611a8616b82390a0e089403083491306271c4e184030bf2271223ec4e502d1103e04780ad00fa01dc350426d8e4e1cac40e826d081e019c40d8465086e11f43408c1917b21ad440e8465086e021c40b83cb092111f640e826d183a103c40d847d102e0f2c036806700de017c28f8cbd07be20641b389cb0ff6119421b84910d7e1964664879b01ae32345e74cc9886e119424886b30d3222ac6338c2d01a2025c410812d073a18d416485590c6132f64e5881707960b5c65e835d02ca05a42538181193132f64e583cb05ae19b45fc8c99957a29dc0c58a68983b103c40d847d102e0f2c2328437027603dc248879b0d661a64649843708ca124435f86590d6a2f6402f851f18ce18142e58405060e0d741ef8c1d015911f6393872b00da019c5ee847b024a147c23e46498912208223ec13b0f36192407b83e500be119421b8c670c0a172c24986b50d7e2f6432c8405060e0d7423e80ac98cf17842ee8c990ff60b2c4104c01886603fa5ffc69b0d711b8e20f839a8d43025c371447d8656319a207c81b08ca10dc3508c01102e103c3408bd90d6a11f41da849088fb205c40d8465086e147c1b1832b10320edc248440f88ca10dc23e80f901ae1e6c5ff83b5081e12425ffc0f908622ffa600c81b0d421c9c39583e51976147c06280c91802326a350c465086e11f409d879b0d42205c1e584910d6a2f64340840e99270cac60e8c92881f1ad45ec86b30d32147c20783df1032025c2e78c93080a0c1c1b046a187ca1a841e0881906562ffe28f83628d4304ec3cd83e508ca10dc23e84910d6a2f64340840f8d6a2f6428f840f06c60d94157842f064a0c1c3fd80d10d4109b640d826d103a207c1ea8465086e124435a86bf0d262f645f386590d022ffc1ea87270e5632ec02f806f05ae089405a4cbb81f2022c043896181b22582618cca110420e7c3258c3101a21fea136c26d103532862ad8c3f873e0e7420f8445888a049a136c81d103e0f5421b846509221ad45f3869304da2ffe40b85410b9e32e24a6c4430701147619583ee84db207440f83d5086e119424886bf0cb204ec3cd864904da01bc5ff82d684db207409d879b0c9210dc232881f07aa124435a8bd90d02147440c83d7065609b41af8307080d147640e881f07aa10dc23284910d6a2f64359869911561c9c3958c3f0b9e10141838c8b104217744a68ca101fa181c067851d0a2a04b430882c90c5d328615785fd0ff60d8406883250c95322e61486990c1a156c310841d073d30fe40e881f07aa10dc23284910d6a2f643208c8b129b177440e881f07aa10dc23284910d721b54359869911561c9c395894d197632f407e85050a3a145416b80cf0c220894096859905921564319494d8bba122440f82b7055e03b416b82390ff6089406885cf129a30fc325426d903a04ec3cd864908f610dc232881f07aa124435a8bd90d0209b450a85cf080a0c1c1af8087065e0cac051426d903a119421b826d191717ec2fc840f9916) (q (ReplayFast.packedGroup 6 0xdc61b8802098ff14c41b94c7d8182008263cc03700761042633c2c319860af2480c039120119ae356866a8cb710c41b041298cb604a262fc4cd17761b2c0b849c598be09644e24c5f944a09bc53242998bb20a621c9c4650725317612d828281bb03745ae4c51874e0fba624c3b718630d9c1ce4c1b801e1b82609c1d705792f460708c7c948f095c52342f9859e0be25cbc2d9026d2d3e16d8630969b043409249c584ae28724acc0a51401255e01e891d89c6304a27ac03f02d113ce27a84f3086924362328408903f1a4c1c04817902e096c6244817902e2c8240ec81d103d1bbe3778490903b096c40e490189be07bc609481f903e2a8a203c309080d20862e28b82903f095c536481d84e2299240dc81b12ae09c4486481b84b6095c48e48199242095c4ac481784ae2df240ac1d7058520260eb82c48ff7077426247cb86560f7c1b14315862a03344db46a78552178435346ef8dde1aca3cdc51f06b908fe11f85d48e570aa4629472781020082375cbc30d651b8e2b886308167018405946df8c7a0aa435146a78c7a1f3a351c233059e0bd234bc4650921196e32d8bc68d2313c4308468582f6008232fc6850d06197c37a87ca8d0318e460d4445812e11141ce44718a4a181a0f0c1e105850f6604b80ac869311ec231434583362d3a03ec5210c1101ae26e831e801301f4065806b001201f41a284710822104c270849f0aae331c1ab85fb02010cde19b8434868b0024035807d063311c42ab838b082101f60358009180e0c6403e881710360d14061846b00d6002423a849d0b9e0ed41a4881907ba0f8440a881f087215042048c830d46110c375861c869301ac0048475093a173c23583d9081610241848417069220521ecc36700d6002423a849d076a1a7c34c83d90a82207c1f4881507cf025c64b43d98d4a1a54035800908ea12741da8380868b206c03e881708d601ac0048475093a0d1420b8439102a0f741a48818868b01ac0048475093a0ed440d85cf00fa205c235834510320f741f08815103e0c242a0840519020e0a1a2c00908ea206c03e881708d60d9c1a2434986ce0ed400483e9103e025c2a0839b0d220e021a2c06b001212741da8beb139618dc40f87fb1042150462883810d2e1be203ec07d063327143cd407d80fa206c004806b08e612741ec8819012e11b41f1881507ce207c21c83b50d021a7c6458c5c80fb206c035800907c62054239849d07b22064193847f08720fd403e879b0263041c092407d80d600244e586370ff620840688c510bb21aac37a406b828a0022015c6e3024d002601580090e4e1cac098807d019611e41a184110826138415b810101f601ac06a8c9b063d04c60158009019611e403e8131020203ec36d80d900e104c603e800908f2032c209802b07f204c41a480ef00e201442f885fb120210d2098c479082610442708319198d01f600484790196104401587270e560c5403e810100ce0d1203ec009019611dc40b847908220c54015881d0e4e1cac1a4806706ae0d3c0778bdd0796023c03e807702620eb43cd8819081f025c4fd43498012032c01587270e5603e406c834597ba1f4a0b2c6130c6500ae0b283490a420adc004802b1042183440e8469081e205421d84930d7e196435b868f0d6630a4065847902761044209879b060e138462883d10ff6036c60e805f00d60d1418f838b015a024436f4649885e0d8a1a4c81d08d2059400483f905ae032c23c813b08221e6c183840f102a10ec1e886b100c21acc35b8c290d1e0d141a48325064e14143248c67103200ac2438821086a3144353440f8012032c23b881702761e6c40e83cb08d21254359869919261afc32c8c2908f2104418a81650a3e1924015882118a21fec06d80fd00be0d5c207464982761e6c23c80cb08260fe407682af0be21fec21a8c510c910e2606d80fe86f70cac1d5434380ca036407c41658012032c0b242398a8232dc1bd41658012059440481cd821a32720b2c00908f2104c2e8841109c20c1c1c4881d103e11a4393872b02761e6c1ea84950d661adc35c88ab0d1e1b540b282b7039a205421d8c670c0e141428b834306921314192841f064e017c40c8c1d06de2e5c06d812d0ff6202416482cb17c218bc41041cd856e14940e64165903e0b5c0b28239044a290c1378af487130024065864118f2207c004847908220c1c20985fb0bf2073440a881d08760f3c234848f0d6e1a3c52082d715e6138432084890e4e1cac663838901162f72579c06501b23072520c50700c20d220e6c00908f2104c20884e1103e1c9c3958477062a205c2aa8c130a8229040378c1d191a07440e680d901aa0d8c0fc802107de07ec5de4a4185ae207c11c822515e629041348b4c92df00ec18e4729886603ea136c521056e181a004c81d04da0022392c465086e0f141848c7e8d43148415b860884db030c40d8465086e09b41c9cc85081109b62e7881a812b026404e8020801309b440a881d1036119421b8009102e0f1418484910d6a2f6464f400984da205440e83d100121a841368095103902de23d8bdd0249025640d843708ca124435a8bd9102a272c3fd8c31086e119424886b30d3222ac61680d1104218d456283db10320c9c659409387b62f42004c81d04da2054350881b00120e4a015c6350bba181a004c5210306) (ReplayFast.packedGroup 6 0x19840934d69834629ba6b3c04b004108e6237823897eb2fd40954c71895a008239cc69317ce1ce2352c541107d15d62a0880680f301e41b942eb8aea0baa187c30f164d1a7e07f80fb053e05ec678449388d2124a1d1c3a308691a561db8c7086fb1a7c3528c290d2a0df42404d6583ca34f218dc4dd0635358e16f8814870307c429e83808a7714ec1b94d618ab205921f3c3c706ce0f9a10bc0a3042d1b0618186c08933284c24c89fe8bd3344401d835e85d717a417586328dc717a417586e29abf15cc2da4bf597ea02c26aecb2114be09745be4b0784de2c1a6adc457076535664d081809a93129c6a44b19897e12ec1828b1886fb110c1be4bed97da03140ba829f052e17941254bed81b61ca45f642b181962c9c0a182b1020201bc01a8d1c88fb010423e465f807a0ab2141c65f05960a0a6abc0bd049535561ab86db063d354e08d84628707095c583437f86fe10f41c14d519a9a137423186170aa52fce1aa8bf289b3139426c4d4b8566352a6a7c10d0c260b0a6a6c4dd0a62154a6a5c22f05e5352625885529917265c6458a989a8f186c5d746198b8618626a2c0970735350e0bd829e9a83138465a4d3f895612e42a94c8d876e323269ec07b011d34ee27182ac9a730ccc1d94d3783ae087269ac48706562fba699c1d7043134c62b983b09a5f027c0104d2d84de2c52695c26f14dd34a62a384c49a4f0b6c3714685843e1a1410e474d85b60bda070c10716ba04d403b80e08e971d2c3a680208a3b0d8428e83648ddf18343774bdb878a0c245ed84909a4b0af414482189a470ebc1d9832b07e50bd611582f4929b10fc4a640cd818e033401045138a26146c3084d2185ca184c40ac10d1029347e18183fb086934765938c751871346e06a80c09a332e7c0c04d1781b2017268ac15702a60a72689c32f00b934461b1835f1a17135c0b44c8988f232225dec04b005e01c2382c09b17791c0e38187050041340606c806701f132265938c3909c231e418f4c818a821e9a203c46b080d038607080b9004131360688c888d1b10e43464b9f82a634024ddc1a1137516fe2328c4c87ef0fdc2df41bf89122e7a0adc033037d05260a4815a85a3035c16846258ab63204312437187620ebc19983709973041c09d8124996f123c1e786b90daa166a168c14105a10eee1dd83270731274e09d89d297430d9c6654b9f87f60c0c2ee843485fb18f417e473988de32e2397c72f0a821ce259fcbe70c392c9e23c8cb6935326a4593819703462b8a58cc61908c51a0615a868093cb01bc68749b1973e2d5c2c38ba09353279459f818916311abe4d48d0b0d5e2b840cd89b09a1f0c0418183609a1b0fec18185f10869326e24483fb060617a464d4d0b9352270c578818916551e6e18083030f3534260e08c0a9a0f0fec18185e11937036c21a4979856a03ea470c09713e9236e46d826311c1252e3b383090edd24b631a8c3c923733242a9852f0c591a2623686890811165e1e685968dd30f7c37448d382ea0b7c14f47db815202ac4698cd111991e4e3f5879305961f6a191c03b09ba0c8a481c56d0ad21312464c487090a326a45ec487090a25c464d89788c47055c0aa82c48297052c31148bb917a240c48d8197117522f649688bd03162322496c189034624b2484c909129533de335850a99e70824162492f830a066c0ce892f119a25d41468ceb837633da4a2c45508a62052487c1db03b23404675818092132424464819b123524260ce8cf2918b13f40c043bf86ce18341df48c3918a243c484819f1185243e0d28199117523164a2890f03362312682c35b00e1340e668821c9a0312d40bf80209297242446181a3129533fe27b818099fb013c025821a8d0b07643424cfb812e234267cc489091633a64208ce910d933de27b8cf5809e0602679c1a91175249e6798927118606244844cf399e606140c788ba99e722f40cd890299e300c40384cef99de33c4481819d125933c60c88185123533be484894b0316249a676c1790395202622a84530912122c40482ee99d7006c2624ce985961eb266dc04719b5339e023817299a3121c2458cd099cb0e3c6284cd180ee3342671c52b03a933862c584eb0a19337e15c82ee99bb013c0104cdb89de05c266cc581199115262a484c499af01dc0514cd58d661a5e21b869699a71f9c3f183b70fc1334602580a292ff25fc0ea496399a2258c4a2819d121d3346668894b03422422668c199034e246a4ddc19d034626ea667c02717753336607831f006a0742522cccd148a09bc57b4ccd84b2095c51a4ccb864e0eec1cd4cc98a5a154a2b5c56b06620eaa663c3250ab20eca1ecc3b907b102ee26984db0c0101fe05d807f0041330e21d830c877f0efc2ad8cbd0c42106420e849117fe0e6265ec6f70df21a6c35d8399082e124265dc03509ae0d6418f41e783ce012265bc0cb082132ce6598b0315c2064c4d14cb39966061c0cf89b0996727340c48b30992f1b5435c49a9935206740c881a9133126a664b81a3031626a264bcc971335327e4c98a79031229aa64eca6514e6062c5504c9b871e0fba626c4371899325e0cb8ad8837f06fc5fc404989be0122649c39d191f10f42484c8d88ce1242645c0a51405321601e80410821320e23c8c3a8dd71bac249481f903e1ad2640c4430731114622784510585)))) (q (q (ReplayFast.packedGroup 6 0x2f2e2198bcb00de103407e4b31890e10d23e4c7c915352c96598819d16491a4621c84088c63177431886910c5d36b62ee8dad0c0d373e530819d14f1373601f831c9b9703d420683609b93035c09d8bcf177a03e268ec0e908690be611982f8852310d41488d588a1300cc5fc4115822a1422366c03b0f9a05a2327c6cd0c9e018a65cc42f0c0132962ed8248822b045433c48d381b6234a59ccd1d06392bb60a28c7293b32f4421a496f819603f24a1c5dd15d925062ee86351b5a1802492c479019632e242fc943128209e449243bb994a0eea42ec5dd1961216e29283628e970ce418483c70e952166279852690af035c6e381fd17f9106e20d885690930b245fe4807894e13c42ea860088372764424885d10be216c20d8859061212341f983cb02861d2e4b78ab48837217c42d83cb109221743a580c308351d2e0a18d01100e0214044874b01aa25e242fc85f10930734424485f90ba11ec0a1814710be2f0459c884897ef258407f49d9828e217a251c15702a60a5a03ac14f18122fdc251807482b3056456f819713b105660ac81a313b1371e09d8bce9b8b134c2a94b138bc20abc5894dc3812a082406e4dc187fa092a34fc0db0d3d36fe0278cf09b7b028c10d4dbb92961d8a368c0d90da136e60c080ef134136de0a981550435310e06a8c429a8f10e43444b079a8e2eca51aca3504e62c1a57bc27115ed36d612d83829b6702f45c182cd049511c615b84709b6306e467f4ce781da10d2365c02719ce1b2c5dd46d38ab60f0c30685970da6321e34c8c2917be107431040e1806e0382395c2a7028615e211fc5e1059a0ad406d829b0e56310426a823e96ff2dfc13182651622197c52a413785b204f4179407f80fe04da1f0c3e1190d31662ee863718b136be23a813f093d36b62b2860f125936ae31b8c5485db0bb45fe42e185c22ff26d4c2d917f932d606c806701fd152e2a584c491eb134c30446318bba18c2147c28f144e099c517428f84ca09cc5584261851e19ca12ec25d04c229b2479c8f511e610d257dc4d71969293e52782ac949313dc339c66d0302016421a41d583aa09bc1388257149107560ea825904e62bea0eaca3304b628ea002c6730cf605c400281d494971b04010806706bd0736065814303990a0e2ec828284d3292c134825d16e1292e528825114952cb60c4819b1659147628e83f29b4f369c51e825915f9369e13782571495369619683609b470074009808e9b231384662436f86de0eca5dac58b0b222ed26c5c2cf1b15207e1b383b70a82207c24a4d8f9b1e364216ec14101ae0b7203fc2b501fe03ec025803100fd31c60a88c71055936866d08b650b122d7a6d0c58d0b162e8a5cbc0d702822e5a6cfc5c5048d024e23d809281c304740704d9d899213b41a0858f0a192dbe1e08d4c87070e0c57d826316dd0e0e12783829b3723dc47c84629b33178446947d782860a9c3eb4d9788ea126a208c4110ba9365601981669b272bac581819115b536465318a67034e29aa09ac1070269363e6c7819d03322aaa6c7ca9103422a2a142c5d90509363611689030b65362e11582f29a6b119c1e5849487331b4c36c86990d761254186843d082e0e621cec3f9073915ae6348d35073b0ff42ea4127878215ac359839d024d19761e08d850cba04ae359812a9b13184c3164a4f801e002c12484b3030128d65278271146936062ee863504d92ce60618b4c8e83156c4ff45bf8e820bae06d85e105d5106e2e785be85d70abc68a412d8c220baa095c12d0256106c59c4b139882180c26a8cf28ad71a64455856a8cbb1974589869b082e0e7a093c495061a10f40934d4d88d21252656c3c1083f107c3598cac921b10dc4864c8f886e323a2e4c5e50b910e1e1c38d4c880f10e4203490f82a6243a693c5dd0c72349a1cdc43b07a2025c1cd4cf38b8a175215fc0d1057d33561e08d8519a932b604b83c11b020c34220843d082e04ac6568d44858333cc16041278836049a1cec4410929049e04b8127073905962be8164888b025c1e08d81092a0b24359863311561a642ac84449b0f10dc1328267072535ee5e18d7a87370c9c1cd4d858782107a661c3d11985360e0618bc09b030f0424a841f0d65324e0a18c929aff15ec1d9464b8782025c21d86b1064e1acc1cd86990c95059617281649afb171427185d4996f141c65b4d7b8d6612526bcc4db0ba931be133861c8c4f0ffc1fe82488c4b189c20e862497ab2f5410083d6857f176415f441f8d3222ac04b812d0256107c6374d658072359243ac3d510e935de1ea830c9a5f0f441ea888491a70aac4694ca1847a346a649c08d00110ebe1b683ae991f1194202444387fe0ff4126402b8782025c34c88ab088e110c0154c3f812e32822b3c61b174d026e04d8d2e888b159c1e084448ad7025c61f4567883e0e7a1ebc36d07ae0dea1cdc65d11561a6c3598c8f0735024e1ed836d0ad6121c195856718ae152c188809298af13145f08c56967311042484b138cba22ac34d86b3192527664ec8b1303122ce2621c42701b2310a651c113194600826bac4dd02d1188e086862298eb29bc0c28a7e8827104463a84129a6f0b7c69b4d73807a2fe264bcc970b31336e0c78cda9ae303343e64d6f82ae055415e4d6d807a34ea6b5c21d0d3b01540c0466189ba136c61d41278d3a) (ReplayFast.packedGroup 6 0x33e0678147037e04f438541bf84f60bc414081bf0efd0bc630f80cf027a0e4c25d801d096a006c14082f10c761dec2bf855b0146025c1e1849885e331540674281828e033a13dc0cf028e1d4a0dfcc59019f033c3ad81bf0f1a0b4c3bb41bf819e04f4389875b072612ec00e84b50036187c3bb81bf04f615fc14080970146286450582cb0e9227fc1788d370e6d0a060678777059e1d6a13dc0cf0eee1d6c31e82b50d4506fe06787770eb604f41c9801d003615642ad878b059e06fc11980a3043d04f6067813d17921d6a09ec13f139218da088c3b708ce106420e849117fe2f7a071c1a70342266a067c0cf0726007400d80e30146044413d813d0ab20a040938706850315641c983c10502177431a8caf059219743878c3117fe2dba140c55907260f04093870f0e2e1834126413d827a0a043838717058f177431a8d88850332b416482810ea60024690877e850308cc693821d0ebe075c39e413d84f60f04306813d083e353462682c90d661a6414083e7058e08b410e81d70eaa1cfc353875285030a043ab42c787ce1cb438f86a700110a063a286df0ecd04f609e870684f70f0404b870f0e0e316c38b860d049a156409ecda3045a04f2126c46706ce32f464386210d661064248413d83ae004c00f801d003634dc10e8703059230cc37c86bb16dd04ae35f865901590446095848d07de006c00e80a307260f0425d84ad0aa6044409e85dd0c260934508827b0e2a1e04233844484f70f0413d841f024e0b246b0427b8a821c3a126c0970e1504f625684bb0aa612341f7801b003a028c1c983c1049a19046308a15012e1c52095c48d07de006c00e80a307260f0425d84b502220b4c2bf813d012e1c3c38a812b0e2d04f625684bb0aa60f045088a130e5e04f438a878f0f0218342078a15189a0bc469b841a827b161c1158a08822312b425d85530eae1c1c3ae80970a822842071c0cf0726038c08887570eba04ac3b5875e822312b425d80e30aa612341f78393078204f431f8abf0e5e09ec08886411589044608882c684f7186c6c58ac50bf62b0a09ec13d01c611a41c98767103e1dea126c7810c820bd43c140e39b520e4c3a98bdb08d20f0425a801b092a1acc34c8c2901c61d0c3b3877f1866183464382c9001215640eb822d043a08640488181174214844f28762837f18f425a801b0d461b7c15981808257119c1df40cf992609341c983c10256004c00f801d0036033c04b81bf0e060a0438683270e2a09ec13f870a864f10ec6bb86b30d3230a419383490e2d0c9e2ec83ba85030e4c0678097049a006c09583c1037e12ec25a879b0f0e1c5437e8181044a0d2438b857f0ab60e6453d8599032a09ec557427f846618f4577427b856a1c2a0dfc013095a178468382af01b62e046cc82df0d3e23c447c835b0dfa23f415681a111d1033e00d801d049a028c1c9812b11a2341c0678349037e1d3c4688d071406049c2ad87430c7a106a0dfc0cf0036007412680a311a2341c1c983c113f6123425a81bf07e21e1c0c089f1083e0b2c13e877f056a27da0dfca03078218f420f82cb0efd033e00d801d049a028c4688d07060227e400984bf003e1c0c06781bf1a3e09fc140879b0f121c344fe833f12fa01c415b89f704f609244fa40cf8036007412680a311a2341c00f80130e0604ac06783490503006c00e80a3119e0e4c23f87170bb209fc3cd870d064e10ec21087d10d361acc665843d0d6109fe38b8393097612d438a857f0e8109365e4812b872604ac3ae827f0eaa1e1c1e08d4d0d6612fc25a801f003a006c312875f0ed6326c0518707049a1cfc0c080971b0a324c470828113e1189634c88ab187e18944248706873f156c2ec862084ff1d741c9827f0d66330a13fc32707821a6413f839f15ee1d4a13fc091012e1c1c5cb875282571e6c3aa875307260f04180801d00360ad46d48b270286028c383875919f6025c09584651a0e27dc325827f0e7d1e6e1f2879a95ef15642ad8af70ebd0eee2ad83ba9857141c61542c783ae0b9430984bf003e0b1a5edc5dd0c6a32c21a4c61309120c141fd810d06910b1e12482c6881f0ee42074b4f886e2f6a17ac393097612d42c0855b0afe0fbc5d442db85b60bd257bc5dd0c722d3a1c1c38315ee276e133838291ff17e46d347898026006c2fb85210a3e01c407f478780de1494687439b8c7a0ad41cd462f83fe18ba31bc48b07f611d40838daf0c6e2c623c2c63b18a91dae06b81be8e8f18ec6274711821a0bba1c9c76b07261d1c6e98785097e12b42ea85cf1a0e050c47f4681838e36521c9c393028e1e1a1c9c3930f12374c25f84ad0baa1a021c9cdd30f0a10dc2e78c2d07261c4406189da9ba70c0459340e38bc2122c0718d1e9a5311642298434893711cc24d46878a9a34a233dc6870cf537460e18d3a96730e2c59c45638a56158a6e6c44d076524362e7890c8927124c20c8c7a9b93061c5a54ca38c46328a173c13b05cd08fe31e823e93a7372415b89d287130a9c1c446e38c6a1b8a312cc290d32156c1e18624906331bc55646d38da620c26e3c14700112d2606b8dc6965f37346488100923b321448e4b2982a605440e54aef859e0bea348c46d0d210e6e11982d505f504ae04b839b1b0a04aa56fcadf16922cbc0c28b0095bf2ca4577818d15bd2ca60c381991651)) (q (ReplayFast.packedGroup 6 0xf4c2d248dd878e0f2c3f748d381ea181a26cc4cd034633dc26c48d186c20faa285c4ed0a15233e0758434900f174430144f9896613e440348bf917e01046d28033117d231e24589d8917f34ec3ec48b997a22f3a09ccbd1027101e609080790c4922a6361829c914f0234605485b807202345fc41af8146216c0d7488b884a1164316486f8da201c242dc053014521266128cda8ff713dc3fd4291809e00bc148431f86720c7a417c66b19c11896090811908c505c61ea87f4800300040b841bb809e06ec413414f833a133427686250d8e1b240a7866502e200045dd429181de01c41a88290904f00bc68245c987961722286c4ed0a1a1ab40024115822a338a410c97f0291207e26e8cc48ff717dc33947d586720faa3e8c8a1059621523e4c20d0b6517ae41d8541105114de0c78ae48a1314245fc803d020109a629b8268877f17ac1df478f910a0c2444742bf85960afa17ecbe10f1d08de11b82fc8f3705e437e478f8ff60b0a126c3b704991e2e01d8b3886e30eac1b842a38546276a130c42704c11e260cb8d9c89b3009c26c474b88021d2a3c1c6351b591e0631a89428ef710b4621477782aa370a3b5c9a10df91d7e1168d3282b305644524741874a10d2387c303060a1c3a330c1d70e810e661db8399189116be1fc866118210eb62fe85b887332ffc24a42eb875a033a0eec2af05d617842a583990c0a146428885af0b4e13140ee874e8ebb0abc06d8c4a8eb71a1c6c647598bbe176c3434713885e14843898bca8dd3147c37447578866180227dc4fb17c91d562f088d28ea731dc2cd4551859231ea14dc5e101b60abc589829a8a9315442a447419ad634ca11ac2350e8115965388a91032e262a1c6c2af019e18d42ee84890a3e17f42b2894307fa0cdc1224385870a0e34231474f82ce07c219bc01701aa0cda3a4c1d303e11d163088c3c8e83153428d85ba8e7f07b4569472f81b203fa396c59115791c7e69183ee8e2f0f246a642db8c720b6a38ac6090bb617522a5c2af18a515162a2854a8e270f94037885a8e1f0ecc067470d8bba18ca385c86f11161c2c15a8d8b104d16662cc8b8504c6099458a8d6d14ad1c2e0a1888a8e0f062c4d547038c1a176406882cb183e1bcc37a8be70d0618746378c5c82cf00e40b3450f82ae05440ea426b8a1e2dc457e826b16f9143e2878b0904be2e2237ec2a104310d161a28b0915ea06944d34345868a27440cc89c6868b067c1a243ab86060c141d580ce887311ac21c44f18b6e13c42dd42a18ae6033c481424184820a8236fcc7515311b7606d8bec80ff0b6403f4269923a30ea129c26904a628f2365c5e1053d1b165638ab706762afa358c10d05851a9e4c3818b13111a8e1ea859a8cbb1a14351865d18360a3a351c6851b662084255865f0c7d128634284a10c7e058432544a189421a16351824f0d0a098c1338a651ada2a8a351ca9b0f92096412d8a271ada2ac2342ca9b04ca289232ec28f1a76192a327c4af09821752326c2bd0dba0b0a325c64b14ce09bc513464b84c6099450e463f8c7e09c41338a668c7f2ac41318a6c894312841478bc5001e34ea250c03d1aae12ac156414188ea128206bc0d7033e069457840d79696066c581407f8282035c03f8be88c43035c09d80f8825704ac34b440388061872249cc290d76124a2adc5850b1a2a4a287c25104aa2c82053c0a7015202ac4be40a79316029c4f944d9899a068c5dd44cb8c1a313218dc15302aa0862129cb0904a62bf213cc6610aa50706007807081e703cc60241bd87fe37020d6c837105e156c41c417386ae32420b1c163033a066c4634163917206a448c415b87f2108c6ba831b006a0d8a014c5a11991009622d845907fa0ffc01482c3058a092413b8293050e248c0128931126a06343108905120224ec0ad868112721644276827a82b7109c07e811d01fd00a61fe83ff049624cc1278029056e24d2031c1c502cd00a6310890504b2096c46e8d6d12790096310890503d61884482802902c6056c45f8621120a00a44ab88dd004a060c0d681bd0382248c49a8939008e13b42658937067e018c326814f02e609dc13c8c211265132e3108537120900a60ad8621120a24f431f864b030606b40e089231272132c26c893909da22fc023893700520cfc327850e8c9718846b989048c7f1884482863f17f624d231fc15b084e0a8c07e415b8c4224140ad862103d6241231bc5ab0aa51896266818b09da1432310c271127a098c49a85fb127d179601783fb07fe01dc6b345c987a20f54454443988721f522d2c3cd07aa229a1d4c48708460ea42314599970a099c5d543839b6a0e0a28bca3504ca098c1338a3a892f13bc365416d82da305c24b44cf8bca1b1225ac5a518a1098621982608933119c5a7447f806637420f7c1eb1a1101260f780488107020c29d443d9b6e1a12210c3c3187d107e16f8d2485070344141441d8bbe145c303440f82860a9c17943bf82fa0a7a1ddc5fb18710e6630a85c8872711ec23c816886b72ebc58e81a313d101ae01d839106c601aa1a4c4cf17750c9e581819715b50bd619382f51b2606340ca8af0864f0c9c592819903422caa193cadb15b2069c57042f5830a062c6e442f1897212a42ea4281899e333a036c06d01f109ee1138c23181906fe5d18ba70b062ea209ec3fb1631) (q (ReplayFast.packedGroup 6 0x50c004409385be0efc373407f8012050c03f82a701b6073407d407f826a021c21b84650dd608cc11781ad0d721b5435a8be70d6630a409a85d9015e01fc04384650dfe1c043068c3319520b242ac8093056a32d413f82f30f4e088c1cf87a106560f5c382879f1832320439481b50c3908ce16880ae845f04d4057807f010e30b4168879c835b2f1c0434093810e30b41ea83cb07820b4408687a10dfe1e7438087a701261e7a09ac087178e01fc3fe80af010e119435986b511561a645f382d10f2e0b3c30682b504fe0bcc20d842110022f543ff85550aea20c2057c7f9010e30b46d4879880ff01fc16b822f035a021c23284370ff2352c16c86eb0f3101fe11781ad026a1fe40438465086e1c8c390807f0dd602ba117c135010e119424782cf0d7e19646a582d7044a08ca0d6c1ad045e088c1548578845f08bc16b808708ca04d424786bf0cb208ce04383cf185d08be0d682b3045e15e2057c08708ca123c35f86590d6e1a3c1e78437044a141c520855f0b9a018418487a10ab20d1c3cf832506da02bc1d941ad826a021c232848f0d7e19641e782ab05ae08946174135826a06b4043846507a235ec04383d10672100431e82b5158a08cc11f83db165e2aec184839b0ffd08fe17c880a846732b416482fa835b021c21b83d11b520e6c3cb85d90c7a0ad417b82c9035904d609a81cd9b06021a09ac087086e119409a882b078a0c2424c84910b961adc34782b518c904d623d8b4d1021021e6e3808681bb037404a81348117212429b4087901e00241198805059e0b443d281cd0062050c39a873708da0b4c15a883d05ee08fc381863d0e5e17ac0458086847f0b2c16b8509054a0a0c12b8afe846700240a1810d0e6a1cdc39582cd01b6088c119822f107608fc0bd81f31a9e0af41618451107a0a5422c8b4d17020324678808718d21b4c414423f81b60a9c36541b58b96186c3a941ad88d21bba018c0311b8e20d2018c0310f4604ec406803113921e8a018c80d0a1620e401888030012050c23482b505961ccc39882991af610ec4118cb507961c2c23d8b4d006e021a018c009055e036c40685e10a161ccc11f8143071225e4166872b106e00c4062829f036a07ec0278ca308b234a434f8c6906a20f540d68ac08a170024169880c85ab088c16a8406894b0654285449393ce06245a044478b12161458b8b3d0312278a21fcda116d62ec42ca8ba8881f103c5ab8b610b0a2d8a207c40f0b1e16245b3440f894a2d62203c9b10b1a164c5d642d58b1616545d242ab85aa0aaa1bec0910bbd0b6e54581a9131d0afe234860d09261872158c37d080d093e522826304ca093c51942398b7a321469d8c3a846f10fc15f41378b9204da115c72f183104de2d288ad078e22ca094c12904560b542074129828e04a409b82b50286362c4234137825204dc15a8239046e106a11cc3d50c1a11a415a8d4d0d6a2f9c4bf8143011a210c2508541056218742e78844826f04a416d82b50286362c4254129826e0ad411b8129056a08e404684470286362c3d94447856a24dc43c88f510e108e609482db056a050c6c5887a82530ad411b8137088e25fc094814304710c5618a87d284730ad411582f3059230cc37c86bb0de61974046861717ce1a4c61c8b270b960c1c11c465d811a185c34b87b0888f25fc09482db1b521eda094c2b5025208de0a18236825325fc11582db011a11a415a814305e60b242238129185a21d46bd4129825221da223c2b502860bcc158865c825311a40948bc710fa21cc22386b50a82173c59f497f856a24de0a18d8a826f0ad4115813685630234158485987062f5c28b47158e2a181a3adc26514bd1cbe032872e8e971d2c2e9875a85b70ad416d46ab8d5621623dac46708ca1c2a057c091015d1ebe1378a62862b032c18a893684731ed411c87ae926f34045ee46178796185a49ac937126a261c0d48a6a92fb287c0c88a2a8a6f25fc4be8b2d0a6d262631380a3035e005c652497f92fa269c0c289b492fb271c5968af492af06444c44935926e06740cd899291eb150449a47c79a5628c2350c52d0afd070600b81c08c2f0f543e345df87aa089403085070bbe331c1a345cd844a177a059c225016514fe2e6853e8abf018461540d38abe034a238c4710c2e1a82424c5ff0d5d1aae2f98c628bbf123c1e78507192d15760198c70894b160c5ad43298bbe31aa069c55d094a034c19486aa8ff7063c4244291836e0a420dcc1b90ff5207e6aa817280eb062403a48078bb623d23a5c5db100d098621682608dbb0e4440f438d8a220e3221ec70f08790cde1ff833685570aac36e471386ea1d2a30bc2b70e250e662338398892f062424b40958142033c04a41e18c2e07824a1c3c111110bee11982fa927f07f410a85b489271b9424986ec927b0f441e5887e9277062c4da48a99a2a337445446578cae02d249cc0970f5524de4c58a910346298a49ac46f0e0524ce0a28b809263262c546833f1521248e0428bdd023a31f23e7c0b7188a1f3a48ec04f1b7124661dc83cb1125241605f824492071f443e048f58ba21802388c1070e210bae181830505d502de26d88f4810f021c60c80b68f130f2c3f045618cf61582335c063001636c2140c2810cd61e22331c33907e501d603a8663050123860198d3a8c5f17743178c3c8b4b) (ReplayFast.packedGroup 6 0xc646c8422f918a08ba049c1231aa5004e00980928457004c115431580260c521a3c0130e95026e009809a825b004c096430f802622a2184c01312450c1600987ce8607004c4634301802622e209cc01302710bf6009874485f7004c17e42f980261d6217bc0130a91077600981dc85e7004c2a242eb80263112174c013099d0b76009868685af004c31842d380261e0a168c01317ed0b3e0098bd0859b004c3bb42b5802635c2159c01312810ac600987808557004c3bd42a98026328a153c0131b190a8e0098a4a853f004c62b40e18026038214cc01312c10a560098512819b004c066428580261b0a089c013022509fe0098c1884d7004c29a42698026178a12ec0130c2109560098bdc84a7004c5f0423f80262f8a11dc01309890086009802084672424339422f99fe16ca0ebc1d70011073620d8541109d06b619c852682d7136c679414d80262f445ae41358856180a068c4b9136e1752059c915122e118a00ec0b3003a0ee41e088b281670f0c1e683d5115d007645a83cb1161004600881ad002213040a884af02ae032c2ea8382802305ac061801d0252034400f80cb0eca0044257876d02d210dc2e78499121a1d845ec86e90d6a32343b4401d8252034400e80c301962f043b6401d81a204a43bc81cd056e12f400884af026a02cc00e85ff0bfa05342e7876d08ee10543b2855317e6318200ec12901a20adc0e6813501661de438c84bd02a212bc00e84770eca154c2a083bb06b500762608151095e055c00e40b38ef2088c38c8469091a05440a984b7095e1d84293843b079e123c65b81590d6e1afc2a0868f0cb21d941f880b306da0df209ac0d102520adc0088019045e01c407b80ef0ef20adc38c815102a6055c1ea81350bea17fc64e8c9904ba235c1a888d5086908be07780d1091a04a43bc82b7098212f425785fb0be21754117856b08ee0fbc3b2855318c108be008801900e107360a88157039a17fc2fe8816839b04a40a98151056e1c6435780f502d705440ab813e829b05440ab8d5c826b05440ab8a6f154a097c56b40d182521dcc6d58129026a050c0e681f10ea2215c08686230c1604a438486fb02aa05440ab81450b7e1e143e980d118661de4327876d0de61bd415183830b9e11b45f3868305060adc381853f050a095c11d871902d605345734229845200220f8c1290ef907360aa815705920af40dac1290ea1050e0948772826b04a409a8772827f369c2fd81d4826b04d40aa815108ea04f409f811d0a1e130425e84af0baa10442fd83910dba1b3c1f48552827f11d425e84af093a04fc24f4135826a05440aa813d02ae0e0c0d6811d028506b60a88157049d04d609484c102a212bc0ab813504d6094c06585d4826b05540a88153026a190417a85a70279050e25e84af18aa193c2ab813f871e18da09ec1f1001104d60a881530e3a190429081ca825304a40044131810a0022067c0d90bda17ec36880fe815f205400440ad88ea04fc098408f80260554393408793662ccc0cf8ae280ff11d41f040319a420022009c013003f0234004401d8baa0752009c301164e12fc25685d50025006e2e78498802712fc06784871a0e007c12483fb060612b40188013056e03a432f84350bea205a009c031019e121c08e84bf1a0e007c124801d0026023c0948301164e006c1c18c710f0e36ec0434031897e033c2438d07003e092403f80310e1e02441d583b5003a004c0478301164e0c141fd801b03aa31c43c382b7051e051409081190c4a0fcc3058d810a42181409e84330bae304c07e82c900be02b4328865518521ae4240806d0f1901fe009801f098602545a44031803a004c0678573090e341c25f801f0036092401882eb00fe0adc63880af03aa033c24383010bf634342fe8c5501de1472057c0cf090e0c041fd830301d203d421a85f50bee315428e407f80620bac1da84bf019e121c683801f049215f42b9801d0026023c0948301164e12ec256801b00fe04340eb8c130aa60b240ff81f118e21e1c1f98c2701861dfc3a1876f0ec61d9c2ec846d12960ac2043ca9d154e095455c407f819e15f41808b27090e12fc256807f08ea051409e85d502360a3a03fc0cf090e341c01882eb097e007c124857307e61e1c00e801f0036004c638824f023a1282018c4bf019e121c683801f049215f42b9801d0026023c0948301164e12ec2568201074e08541068aed0c8217542a9808704d600c4674807e810f004c00f801d00360adc63881f080ff12fc06784871a0e007c1248013003a006c1c18c710f0e04dc5c5825b16e501b63da84948063079415e4009801200c403f806d05a2204a036c2dd006300c4004863902860ad43a64031815e01fc0d681b5105a1ad45ec808700da209409a8c89006104d621c82730e4901b603f87a9035a06d441686b517ce1a4c39d873d010e0c5401881cd178204d403f81ad0d6a1cf439d83150062204c0868125089e11345ec8087086e20b423385cf080a0c1c0368cbf1a7a0ba4161883305923352036c06d005e00e4218865b06be16b43e341b59926021c0da803108f6360c03f8125021a204a0dac47b00fe032c409810d192604920d6c07f010e2f1c69a8cc3006220b41878824826b021c234807f107e1a941e4837f129a100a03fc009056a01fc018847904d202bc065864a815f))))) (q (q (q (ReplayFast.packedGroup 6 0x5166bd8441046d042e244848b19f20bbc12840ff8312273a072c4d70cdd033e134863281330a1c66f40958022008437085e101c902161f7801d158901960328b0f04b62be2032c27104ae2dd202dc15102aa04f201bc4910a150056098801500b62bb401b82af18aa17d40868c2708ea051406480e900222fac242827f03ae007c04a80ce80b736ac01b82af18aa17d404c810d184e031423a814501920214074801117d6121402d401581fe0054085806481ff00dc0088c550bea14b40a280ff01120a6207fc011028a00dc62a85f50a5a03e413f80c9055e02646d582ef19d211d45f58aed003e0c3c47940cf861e0b143138434812b00dc6d582af0e22309c074814518aa17ec2fa85ff056e11d45f58aed1a5204c406280c9002209fc3608335061e1e2c129885b071e139a042c011090a01dc04d8989035e1164160405b98ce077c13f805b08b2189c60a405b886a0ccc02d833517ca08840f1821e80cb309c06280c9087900de6d580110632051401b85350186109c07f853900ca019c06781bd018a005404a805f010a1ee444088870b9e11b430686890c3a1c0c20c86e5109a30a42f085510d3d021623a814517d602141128aed076a141c2cd86570db106f63f587e50fbe18342e78d46819f051421380ff0a72019423a8beb010a033c2a0801f0fc1033e0678145084e03fc29c804f00ce019401b8535018a11d45f5808518aa1214112801f037a0bb40e6885f0da217cc2a0887f0a0e0a945a540cf95da004429c8015028a109c07f80670f1600dc29a80c5012a012c0288065023611d45f58c551b5612140f681e303d6007c0de83ed05da11dc36880cf0d7a17cc27382ea88ef115c22c83b3058a07fc67484768a73051401b8535018a10f600884ac884f051401b8535002212142138433026210f229ac011028a11d409280fb01b20952296c14508ea121407a802f096e0492187c01706661b041f642418bea30020dec1451396031415785e11266036c296801108ea2fac2428131048208ac0de830e8a5b036c15780c901f5149e04d8d3900410c5661c8b27062a364228ec12518f209521b8c09b06e10b961728d4e8a2f0a1c14482208a271fbc1e587ec8a1f222404b87ba872f0e5c2b0450d963a09c45db429f82a62e7c14f449189222cd40c489d48923068c248450b8a162c320cbc19714c1142e56e8197133d142658d8ae5032e269a267c7890fcd131600882eb0c0106560ca81ab1331129635684a4898724e442844c18982237c137890a8983096412b88d8897f14e4296813c8977012c01044b788b61b4412a44ad82620082251c7e5044a226a1c1c517017a0e0a201c28919e9073e24781ce851710d4145890482ff05fc28140e38356038a09bc3b5003a2f4c09b4101884e108c1ff8402806f00bc01b8100876f0edc35444a18ba630e224fc08318fe04f2135c47904d509060eb824081a312a406841b7855e06da0b2c515117d03960728164892b168467243bb82520eea247c153091d055e0ab85c504750e360c8850c861300441c642fb81120c220dbc1b7123908c66b782fa82bf08b40ba82310dfa0b740af813c8633051418c4491831626b2118c4b3094e08c43cd440380ba0082120c2df0946059420182bc814f029c54789fb014a2642040c08102aa023c1428240891f01dc02a80208903044c162425192262554128895c88ef254c4ad82511221097612e863288cb06644e1444595ea290c13a8b6c882b035c20a81a315d510f6064827f0da20b4221dc97b0b1625d21d1c487074510ae48b88e304ea25b2210cce905de2e2c52982751615101e203821c84bf2e54588825f16ed10560d480d6882333a45ca8b1104ea2952207cb15175609d452b440586da1dac16e424b87960f3416c41bd837a2f1412584050c05101e146821a880b181425586aa85a715c416940c181820082201c23d00410b5620782d50b22101a1fdc2eb17dd0d6e281823a81c3277c64740ad81c202b21a3c35b068e0fc6094889a868f187c24687d70c82032c59380db18820abc07e801f197505865eb81610a9500261a3800887d3304c00443098612002217dc2fb00110f86330800887bb1d7c00442f985f2002217bc2f7001107760ee800887b71cfc00443d78e9e00221e7c749001108d611a800885bb0b74004438187020022153c2a700110f1621e80088777202400443ab921e00221cdc945001105760ae800883cb079400441eb83d600220f6c1ed001107a60f480088113022400441e383c600220edc1db001107660ec80088713151c004422d845a00221bec54f0011057e0af800886db1534004435b85b202160428c5481c30b8c07042d98252227a04ac09506010b2e6b1800882cb0b7c6a1408d8252021444f82d90c8211a42ee886b0c2611140b28894810b04a400882d908ea2bb40a28dab06320ed4451889b0b9e11b4042841b10d60b2c6198703021a1bcc37b812517b21a6c061840b08121a4420b888507c60f74447889506ee3512042c1450632226c57683b5090a0abc2f089331396017c0618009010a023413f822b111e05cc36b8cb5009e1fa4442878f0d1a257c0ca892885db1b8412484ab0966176c293860485b302745fe82d9013a0d6c176864086b7026404ec1290f8502665a480ad01320274008827e863330e459380cb062a) (ReplayFast.packedGroup 6 0x3b2001c4cd0c8a1b1c3648c090cca338c0018c6c802b0a2433b8180801b04c4060400b96f6096452c40098022017417c807f002a180402887cb07120c141b6837d001208b405d85811882020431080c90b7a190c0f3816506c2002c006808f0cda36f2064c601073a369c0ab8c3709d20ca44ba892109b22332040c6010022372c06280c902621b0200ac07f00ba0db41c4801105f20df40288009045a02ec04080150ada15cc2d082a102ae365c620808f0466110458a825716f1023e09481570022190c0f38d6d0016003425d8621118a085a00ac05d06da0044040839d00fe0be41be8009045a16e404785c50b86074c0948607188200542598da71032347433981e90246046c10d83a907d5023e02e836d0102175436e8b268103004402e82f90c0201fe03f85fd00ba16a4008851105ba167428f838906fa0144004822d0176012440b85c7055e0ff46cb801101020f841218089026200841b880d906e6023c04989510fb625c2047c0f9081e03b42228079125e1102040c129102e365c1228161002e188420780ed088a060467482ef0336110203fc22d0a3e01742d4837d1b2e0144004859902ce0d14220406585da099c3ad405d845a0024008805100ba0f3c0ec806503b6144428c823b079e00442fe81e501120d6c08e82d080cb04a4116800900ba0f3c0ec81d703b6042c0288011017616cc2b9820d0416081c032807f04da2d2414d8ce91b3e007c0f283eb088e196c689827e80ff0044270838b054e201c6a04065817618641e78011090a3304044810107090176094801500ca08b42d985730216014400480bb025201fc3ab8cb9002202040eb81d9041a082c103805d003e0fac1b085bd0a9609fc2084081827a16f442d88d080ff2d2410a8bfc80cb042c0088009045a147c28c85110b460f5c0ed81d703b20bac11d83fd00ca01fc04080a105710206094822d00120f5c0ec80110a32076c175851104760ff405d810b0b46075c032807f040a082428f82b9090e027c1d281670112023c040838319d20a2c12f407f890a36bc03f81ae80cb04a4004822d0176180c5a4854b19d20bbc10f866b045e0c9c032410b80a20044004822d017616ec27885b70a3e14642b4857305d6042c09483d7041608340ec81d7040e365c00881670112007c6628c8302720a6c674806502c209142108337124e1292085c129045a16dc00485bb07ae082c10681d903ae004428c82070ad213c405d85fd08ea0a5c5bf8ce9011204e2028c1290022002411681cb00a216ec2db851f0a320f5c34085690542075c10582eb07fa00bc00f8cc510de0704593829b048a042c2fe881a80a300240a381cb045a160414e8c390a961f6467a80510b6618242b4857301ea03dc262801f098e0fac0b9833909ce35941598273145a28845158a2304a2287a159cad1150e2a5c53e82511595014611680110a3e14641eb868103b6075c42c82eb0476007c41380ef07fa0fac0288b30853b00240a381cb045a0f3c0eb802f003e0a7428f85190bde0fac1ce848710dd0a76094822d0012238403d8147017600442d98c410f9215cc1058d9f16920fac674806704fe111a136c8071906174c15341cb80220be40e585a90c0e072c1b6801106fa09b416e87d91af211e440f8b2684db072c2d085a906da0e2400882f9045a201c46980ef098a07a4017813102d633f406041cb839609b42ce8c4084db0e2400882f9001208b42dc851f0a221a0416e82af0a96036c23a835b1b7e0a720e5c009045a072c2dc851f19d607a45de821a83970db400882f9001216741508601100e05ac47081cb01ea03dc4e241cb91a6093a004c2b7001104e6083813881830954060400985661484116826d001201f60e5820702790026159856d002201f4290800906310ae600f83ea84db08b413642b38a4208b42d982b704db107405b8521002211c413687150bb62c9c1798ccc856309c41378a5e81db2c841398a3c81773604169822d0c6a177400880bb05661804158856f0a32167415c82d681771b8c169822d002218d42ee85fd0ae20b1c496888b0b66367c230860f017635e417e87d301da0bea169c01105a50ae618482b907ad12ee086823e894b04a466941a1825206841e5894284670ff425982330d5d0626008818889231224445862d0cfa09a217ec5dd0912016417e4447888e28dc12c8af8888f09bc5234295851a0a4c12741599352111c0ac4059866a10d402c850284fb09bc1328b0082db09f40b6400189da199c323800118d9033e28d8295019d11de13f8d1a88eb13540ab446d981e11f43248bee846f109411b444191ba144c1e887f2882b31e41554327802e09120cac195064d073620a81cc864f32cc193870713390c9e0d18326887b084c53f4005899214a40d384ed094a001203bc02f00ee12ea213c42717622ebc2c38b64884f2ed45b485830b222daa01ec03d00c5106625784bd0aa6016a1c2c07b023218941c2853a86b7171447f4147828e005218cc5210e2a138c03e430f8262033428e42ed971209cc528421785de085a0cdc19b030a26b2160cba7174616445af42a58ba21f3214cc4870e81031e06387cc84a314a41c6423788460ff41ad41a1923222320caccb3034206520a6c0890299077e06189d2837b172c0de41cd939a26ec4ce41bd855e300a0c4c29901f1)) (q (ReplayFast.packedGroup 6 0xcfc5ce40b383b6000a042ca63130e02944f74057932a256454b404395322b142ca8acc800712f425f8003026604f42978cfd00ba0ffc29880e3025a12c425c82dd05ee073424584850912232418c8cd1026e072c1bd4003897a12c425c813d05ee0b7425480030236048c021805707fe041c2458c1080af051c001811d024612f425884b9027a0bdc08d808902620b742978531097e149c00e83ef1b35010e25c8003023a12f4258813d05ee0b7429884bf028e1c7c0534003800604f4012c1210271000e09e812d01c614bc29880850006121431284430981000e04284bd096212e409e82f705ba04b4071852f0a6212fc2548043043a1c7c09b81190166022409e813b0556072c07e8489092218942ff802512d6251c0b1800312d1010e09e85310a5e021408c8089026212f425884b905ee0b7409680e3097e12a409d82ab01fa041c02e8527091e010c02b801d07de086405988a50396009c3158491125617fc1d28968820f005c1ff8cd7090e3042042c089026212f425884b9027a0bdc16e8531097e049422d84550212041c29382e5010a0fbc11785dd035e029a172c089025a038c25f837d091e0b9410c437d825a038c25f821d05cb36ac0e54133805e33f412a412d825a04f409c8132810b02242938084826712c425e84b9025a12a425d80e317062d32096c01f05ca04f425c84bd096214f416e812d090a121c117801d117904b625884bd027a14c429784a90976038c313862481c7007c25f84bd02620224071821b043a05ec149805d04aa11da071c4bd027a02242978531097e038c67e85e519a2095431281390cf9038e1c484a9027a0e3c25c84b1097a04b413b852f0a6212fc0718133002e0ffc312848b090e335a099c1190242022402e8371091e015c09983bd003a344424285ae82670464090853d114a02cc0998485045e22f2099c119024218942d7892b12d60c8c24b84d112c9038e1c4813d01120e3c25e852f0a6212fc09980e300ba0dc402b837d11f223dc534809304de28a21bec3bd06fa0072071c01707fe042466b848701c50e261c4813c871f04f41c4813d071e12fc464841d07ca086c209809f07da178461a4413919212f429785310c4a022412a80e287cb04f404488c9071e14c425f841307c9107625e813d011204c41c78531097e0ffc293814707dd104e25e852f0a6205ec247825507fe073631280e38272118a06bc1cd01c6035c23289a288232afc5608587151d103e4f1833d17350fce4c08a0f067e285a1f5cb51067e2d5a1f2c1470e3d0d861b0807e87c70f9403f438d89920e321f0c9f504b628021e7c98d04b626521d4c70d045d0e96276818b18bd0e161428a4886fb0f8c2ab85e886f708bc5c64331889e11840924231821a08c419880af08ba35fa034c06900fd0cae195807e868711e406583430a390b4612582c707aa0b42094c22d1abd0266094809886e704a4481436d82521e4a1adc12909450d16094850e866f04a426743358252130a194c12919d10c9e09487d0863304a467c430f82521de2184c1290fcd0c16094877485fb04a43b842f982521c62179c12911210bbe09487e085db04a444442d782521eea169c129109d0b46094888e858f04a444642c582521d9215cc129112d0ac609487e2854f04a443242a382521ef2150c12910a10a760948892853704a444e42978252219a145c12910a509fe094889884db04a43f2425f82521faa128c1290fb909160948840847f04a44314233825221a2117c1290c81087e09487c0842f04a43d5420b82521efa0f3c1290f59077e09487c4839704a417741c18252228a0dec1291141066e094886c832f04a4435417f825221520b9cc9f0346065a0b5c567175505961c8805a82c304944e28109021a2f1209fc479061d04e623c8123120227140b5810b821629b41398a1c821709c41378a2e81f30d9403f40ed959a2b1419d8aba80b302fc05c805880df01bc03f40c986f601fa04ac4730939023e26f8552810304c424f407f8252051c03f808f08f2220404081df1781023e040813b0252051c03f8081020e04940618bc1124a2202040c08f00620202047c1290f72221c0a3807f011e34bc0a2884d110a020408684690c1a353432086b505be2f9c0f0801f10fe0fcc2a08c610c3a37140de408f811e04a4040810d028e01fc649847b024a030c5e087d31101023e09488870c1a051c3dc807f127a0514426812910fe023c6448880811f051c03f8d350d6a2f9c11684690102173c30e875503ba14f40eb83ce810304a4430407f8252220a02ec089095901660ea85fb049d008600f80090c7608b400881d7027a022409885ab0b4e167c17c80590bf6017461c8bc9064601fc040827f004204fc1ff80bf011e14044d0835d085601c44848440811f020410d85030662335a040c33502fd01fe00481d7045a04f402c85fb0b3e107c02e8c3906460e2400882f906da169c2d581310112043400f863b09760b741298627048600841b882a319fa127c119844100fe0474215807880ff06240918d9a80bb0adc02cc22d03ae04f41c4801105f200242cf836d0b4e16ac0988089021a007c31d860500ba33b409e810d00220e7402e84b31af211e402c8095017e02f4209832918d2258c46d84a504f90166086824f058a0334229805880bb055c11f40518562) (q (ReplayFast.packedGroup 6 0x30e5658ab91586164419d82b280ef2b44362827301f203d45164033807234ec0198ac304b62a7a019c13102a202ac05483cf07c201dc0258108800700cc0c180c300060f5a039c4110ab62a542c98ace8007060c0248003006617fc08a400380e6000c0c38a748187079401980c3030a17fc0c3c073179a299a0c2c1e5022b000c36f40c383ca000c36f803303ca01cc00185ff14e901ce001807314e206645304073831a061c53140618c362b5a001c0330006060c0b340038066054c0c1806111da23ac53181151516067c4c58ceb009e01cc09e800309a600bc17480db00e2030a039c0610066298c08a8a8b033e262c0dd8a8f19d6081c54a81e900e6156c046411581aa018447588ed0066045414481b8822b00cc03088eb11da038414681b880c300cc06a81150312029c675806105120a340704061806613dc06a8183000606140304189806603540c184f7041e1a7407080030512061623a863e822b00cc06a813d0b5208940464073840e080c0f48033040a06ec01783c5006616dc2fc8383051203d40ea403380e600cc033c0d5027900ce0198073022a373c49a8067030607a40c2819d11d2239c017804f02a6017412a80f51a3603bc1448d58830b01cc0c18935006604546e7804f02a6019c47e88fb150a0a4455e818501c2017401580bd08a22d320c2c28d042233d4564820f09d214ac2c689fd072e26ba08ac191030a29aa06ac1d7005501ce06a80730066019c0c181e503110356033803300e6035423f81150316096c550418b8322096c53940738066019c0c1801501aa11fc039811594fa064456540158512005452740738306019c0198039055a129c039801501ab03540d48956802b12ac253801481ab29e40c7899280e700cc033818301ea100c139897c8067019c0c18a9100e61594538818b14c611fc0198a970c86186c549407391d623b40338183022a0354144866d0b7a06dc03940d581aa288c12c8a88822b03543d78a2281ab019c0c180d501ea24d206ac0d505120a341f4802a81ab197c25385bd0cda33d4039c93106c1019e0338a91151606ac039898a80cf060c6c7804900cd01ce6c780731202019a039cd8f0066060c5458d3b04ce2a5a033cd8f030606940d382db0066064453a804f11de23c40da8591099201c403384a7096613a427e89a1155e036c06a8d19075601cc08a8a8080cf060c0d281a705b6064453a804f0302036c07d805b00cd06966c78aab034a06344c98a79009e079c0c080db01f635b41338aca83cf013c47d88fd00b626840edc0d500b906d655681a7158d062603080e100560b7c1dd81530312013c017848108b206da0cdc2d50255062649a80391a760f3c0d48aa104b62b2a030c0e100560b7c1dd8ceb0d0a018445b81b880c3018411280d8825716d404640e1857a00aa06cc3110119030e0ed84348177013c038402b8056051c1194067818a017202fc6d1086a01c4196402b825634d435c86d50796119c1ba80c306ae019c02f81e701b20adc1578251048a05140cd8489017617740468541044a32dc2cd850500560a5c593847909422fbc079831712363182015cd350d6a2f9c35984670b9e038430e830700560d8419582a681b3030c02f896f01fa360c14b40c3836a02d606a80d900b9019e02f806701860224098818880cf007c0da831517820a5a02fc06701ee03c402f8b2708f21b6c2508c93047e207c18f83cb025a01bc11c405f852e173c033805f192608fa02fc0e1060e2f1c35f865906ae017c0f383cb093201bc12880b507b208941538161811a0c440cb4067836a0584033829682c30d0c61c80cb08f208e40b040678b9e2f0406180670257007c11f4067805e2f1c35f86590d6a017c1ab81e7036a0f2c24c83d902561ce403382a70122150412a832b011a04942b98dcc86af2d244928091052e2f1c35f8659003e08fc1e58c95124a0a5c5e386b517b22434061862086970cac1d883478ae60232187c33f06c10b9e1958d3085c3007c18f42d9817602320e0c22d0119065e1a3832b069902b619583b0813b01fc685834a811b065c04e82e1011902760e0809d011a0c3c056822e8383023404e841b038224941f841c1811a36bc16c81c10bb210dc3788bfc813b0b9c046c09d011a27740cb4355885213ea115c2b704550d4e22a84b686a316441c6417380be05ca084c10908ed0a060d18280869f11e428e40018316000219cc467076d041e01d810680e30ce4038432186720c8218ec339063901fe1b1807e869b0d7403f434b86be01fa1a3c3df00fd0d061aa807e867b0d5c03f432f86a201fa196c34f00fd0c661a6807e862f0d2c03f43138a4601fa188c51f00fd0bde189807e85cb0c4403f42dd862e01fa13ec51500fd076e1a9807e839b0d6403f406780ce01fa0d7c32f00fd064e196807e81a71764069409d828e027411781c105b206bc0cb810d032610045e08c2d083609641578b1316e106be16c8197021a361c0c9c3f1068e1f4c20d8c9305a2051208dc11b13c104e62848493034624ea09bc4231ab503fe292807e810f021c07f89a503262c1207fc18701fd04ce24485e7086904b613e812d04c628e2096c27d1499048e1b2807f024604b41f589c0825b0cec1a089be82470d9403f8b5713860cf45a9411b97460cfc5cc4107871605a2071cbaf13d2) (ReplayFast.packedGroup 6 0xc5c1c5803f045a0fbc1d9845d011a008c1a081f7015613741d48b8f1726160c5c840ab814e0c5c1c5803f045a0fbc1d9845d089a04dc1b78487020e30e420a89a1086a170411d4069854a08ea01fc041027a1374059838b0c6e0024034402380820e2c011803f008b00a409e403f804600fc020838b014e0d0419e822d040207ec1f7857d045e009e57489b9168a281c5918027008a0e92044c0af005500fe01f8023859200ac6b7845107360fa4020838b0046043435884590c2a022409e821d0432354401d848f017e1012044c2c90d6211746b783e9071600dc0538317045208b41f783b30142027c02e823d06d900fe0158023059201041c58029027a08043588615045a0fbc11884e1045e029c19e803f00af0474028403f84021ac422e810d03c211441cd83e900822d340988089017a00fc53f899714de280c03a83da80531374014403f83f60a7c26e813c806f029c1a0833d008200fc35781390b6200dc1c583ef0afa08ba01bc0a7067a00fc1a080410d5e04e42d8805703fa00dc0fa8023045d015e0538341067a010401f86af027216c445d8195062e02ac02b81370bea339a061c0a107160fba01fc03f014e0c5c0fb81f303f607e4116801f07de0ecc22e845f010b0b0c0154057803e0fba01fc0a706820cf40208085007e002402080a7067a0c5c1a0890901ae054c061403f8082029c19e83411212035c0a98317011a089402b803f15ea030e2fa80b5086900fe053833d011a089401f80c304de260a061c0a7068200fc0468225034609bc51f408582c6015e4a489070346230201fc0cf023a00fc053833d0082031406183e3081a08b4247808504e2015a061c01f023a029c1a0833d0082030c5668d69132d030e06583ef090e103406280a706820cf4120860501d2030a067c11d014e0d04020833d0155030e01f80a7062e10d422b8131003e08bc1f784f50afa12bc29340ab993e05cc35340a7813a029c61c40a989ba028a053c4e1014700ec170409d803e00ec18e409b887e0232019c033058101f605289e680670f34019404392e225442c6897a8083139402085bd02a2007c23e831f019601bc02140778c0a0c6421a4073897600aa034c01f0aa5014e3ea85ad06c1009601280f8808f00c4015404395e6076c60e402d832601fa012c3d30235006601d82a8802f109c2d9808c802b022400f8c73002a009400c8016804b004400a8025008601740e1802d0bf6042c05e881c8087007c0448c73002a005c09880a700860c4c07c807f065604fc0518323127e0372021c01f18e60b44002403387aa0b1a00bc005002e06bc03480a700fe0c4c04683d50786092c04d88ae802b00946398089003e000c0168005002a010c47688eb00661fcc1e087f100a6005c023809b014d011e63987f307821fc41ea80470119014e1958089003e014a019c01511d623b40028003003e31cc0218025011200b41e583b90fea0cac0198053827e027407785f5086900ce6398003000a0f2c1dc87f50496007c00a8025011200b42ff8033008f012c1734025804a03fc0128c73003e000c00280470fe60f5406c4047800a0c4412540438e3a0f2c38d4025804a007c639800500060cda019c1af002e2a444768005014e03e44c5848f00a601ac538846d15260a0453140258112009400b8069039e029a012c0251652007c019813f08f900ce03780f8804b2ca4639801f000a0744034805d004a29ac5318595011a06841c18197003e04fc6a0402581122ca40e8806904aa017401281e900fa066a012c13d004a04941318257017a2a6a016c005028201cc54c8015015602a44cb8a03005e007c0168acd008600cc0468901046a16e45378047029e10f2016ca990156265c00181c7197629bc55d814909a200b4334868b00ee0bfc189824a80ef0f1c1e882c680e707040a0800500c70f541e68049803e0b1a023c31f01d90016562800514d209c41318ac30bf62aa2011c2c91a9e00aa003c391027900160f58901151e00540118a83157e001c0d881c7038629dc55e8077000a2aa2003c023150614a40038a8f002a057400180a7132208541098ab314ee2efc023867902da191c554814b00c62af2003ca8f002a0574560890100e6066c03181c703660124003402383c62a3c00181e9157e079453480cf00460d24332867f0212083403980c2819f078c54781e903ca0054001810902aa02cc0eb820d040a08241668ac100e6066c53b8ab309de023413d80cf04ee0ca2084c1e3014e0794534826f04c628a407a8aa88187000c11340778b261cb2019c0430b76023200ac003003e005417c803280931fec53b4015802a012409e800303ae0942024c003003e0054639853d03d20124046830905de0cdc38b846714d22a0c35a869307020dfc1b4836b10410126001801f002a0124191802b021a1f4a024cc73066e29a45628ab50b4e167c0a484d1157a20bc56040158006012400a8abf18e60c24024833707aa0f04453808d02520ac200ac1510006005400f803385de1c4c18a826c802b000c00a801f18e6059c19b8abc802b0054001801f03ca01dc541401580060124282819b002a045400f803314ee01de0a38336806704c410980a7009e15740e980c5051d005602480391a7600cc00a81670b7a0ab40f284c700ee042406141158a520d42084c61b00ed)))) (q (q (ReplayFast.packedGroup 6 0xe1a02ec02b0b02354202dc5811a7d01661cd802a809f114401540458c2a00aa021c571011900fe2c0857e8063043401540298b0208ba013c2df00550076171802a800f2d544e3833f16c900160a38001800e08b40468063008e001c116822f000e00140fa81fd004e008c0208b1516762ea45c68b430cea19e4323800102de2e8c5c285fd04e22eaa002c02300520074020800501e203dc096401d80760074008801f1a1602d44b785fd187100a60a38007045a023401183d3079a0f0c1ea80ad003e22ba00ec00703da051c0138007045a0234114802300820564014801d078605c200ec007004608b4046803b003a0e4c01881bf000a007c08e816900fe10c407980fc803b00c40038027004608b40148147007612a425584af09c20b9400e800503c604c4110810100fe10c42178429035e0bec03b80790a2e0aec1234031800e008c116808d07a6001408e80a3013a13843e640298076008c1d880ad075e04c4199831d063e12bc27082b4804f001c0fc8023045a023401383d3015a051c00f801c804f001c0f981f702a600ec1148029009e02ec196802b07360af408982c308b2009c67a80db1309009e0a98026805300ac0038023014e07dc0a98029015601b2014c0070046029c11484d7000a047403f810d02a606bc3368ca100b900560208d2d14ad001e01d80230052005401f8041008a001c4b18cef0022013c00c85fb003e05a409882b4800f008c014819b007e010405980070062056c0b282368063008c02080b30052005400382f5006200fc17585f502ca16e420c403180620054022818300bd00c60208029002a001c17a80ef0089001e01180290336011401f8015030601040598153009e00c4259817d008635640f480070aa616e402c805c8063008c01f80150306011402080b302a60bac02d823b07fa00c421a405b8862108c02f4045804600fc014819b002a060c02080b301ae1abc0a9832303d201ac280866d0476101c2e880c7091d010e02083ff07f20eac04f4031804600fc02080b302a608ec1fe8015030610b421980db0ce500a600f803b004600fc00a8183008202cc65d8169063e0fe413e83110052054c175823b0ba200c404685ff04c2010c072403182a6060c02088c300ee04c41c240298076008c01f831f062205a41fc8cbb0052005402089270a6e022c2f985f900222b7c03b87cd01720dc400e40298076008c01f801503061214014831f06421d1c04a849b07f206b42fc84f301ce311a014c023008202cc01f801104fa08ec01881690aae17440144031863201040598023007e00540c1801105d6121413e823b07fa10d43c2808d039a36ac003849b03b2075c2ff8303070a0a140438adf03960ca42c687908053047462340198b72026a00ac0230032005410c802903d2066a014c0410166008c01f80150636007c57d80a3004609f40228068802b00544928028802b0054014c023007e00ec00f8168802b00a400c8023007e0104059801f014632ec196819b03d2005410d80eb002233441fd402988f20fe400c8023007e0104059801f014601143668015023200c40cd805b027a0c6405a802904120ec468b808305f618ac04c403188f2008c008802904f203cc1d64019804600fc018803b0032080c03a8cfd008202cc1018007027a154c01d831f065a027c1fc81530262033402e813f0d9a0a5407b824f02ae02fc0998021039501d6020802300760064101809f007e001c18f80b300ea04c402286cd010202ae27b802c81030fe40a9823b0102055c2e0817b077619ca040c153019a01740c080df0526030203ac20f0046010401d803f0406001c18f80ad013e0fe40a980b302ea05e40bb823b02620e4c12a80cd01021b342e181570776118a00cc023007e028c00c8045823a005200cc023007e028c00a801f004600fc366816907f2028c00c8041016601140ab8446808b140427f84f7005a066c0f48d03119d00c65fe80410262122c0a98023007e02cc1078203027a001c01b803b01460c04056811d008a01e200cc0190592054c018802a808b007c245815308b21b3401d85c3059e268411d4031808204c40a6801f0916008c01f80b303ae02bc09e821d0aa6116430a812f0809006600c817d02f200c401540198592054c011803f008202cc11d804500ea05d40bb832903ae0af41298243003101d6164825100db094c057404584d2097201fc4dd09ae066a018c03106d900de1fc83228047051c0114029816a25ba011c0d50045009e05a89a0804700dc020838b0052029c01182f7004e07fc0224029845a00fa013c3f907de004424383a10aee15ec11d80e10b8e171404986cc804701041c5803700da008c0538341067a027c11681fb03fe0fbc2be8029045e2cdc0138b91141a275c03a8b1080530e2c014409f864604f2036cc51096a00fe2d0813c806f008c1c58037076a0c1c01f8223045208b405580910186027c05886530caa1a4c35c806d0fe61e543fb8bf508d6329a04fc38b007e08b41f780ab013e029c18b8705067a0fe400880cd0f9a02d414c85f101f902ae00880a7062e0e2c01f822d07de0ecc22e844d06de121c0558107082a0fea055c0ab0442029c18b8041071600fc11683ef076611742268137090e02341a084dd09c20b7405e822f0c520aac21a40bd97e2186c65540ab814e) (ReplayFast.packedGroup 6 0x82c0a2828a802f001c30f809f08de183430e8b910dda0dcc35d8d34802b001c04f8ba68027036c01382af013a152c6208083077e11d2007c07f00460d82006c011016a03ea003c147000a01240218007086e022459380cb00460052003c049008611a418686b3185200c40068079000e021c04080950c1a30cc06082c901220354050810f00d9001e3758006801b00c400080771882152c06d8012800f01d404a40018002051c002c04700510006002800d001e00040f6850c8003003c00680050a1a0014007800101ea0142000c007001e00140008b6d15ea09d454c811d1485000600c80050002005a00cc4dd004602e400c400180c6001400089eb04e2269a000c0250162029400f80011916281450d811d04ea27b2000c495074e36ac000401f97722c7c56a8275023a297200bcbb304e22c6a007c005000e00340f5804112022edc0558c831972003c0e180e306c1003e2e7809a801b0014003853d160e012c0b58023028e0184005c0f70015001e003853d001a019c0e28166801b07bc002800700ae0182004c117023e01aa003c005000e00245db4007800a001c004c06300b601a426985330a5e0044039808b050e2e0c1248051001e0714156400784e209cc58e803d14b50016004800709b602e404b800501a1001e2fd85fd0012001c00680bf028e002a006c0110bfa17ec2e989b700760034170834f035e008c03f400d8ba6046401180a3003a00b4019897104d5001e00480110be2001c4db8479006a0d4c07b8124800f17ec0038009001a0bc406b81c9002217c42fe85fb01ee301c198802f01de18bc1a9812508961b4421a807103260cbc195803f019e00ca006c47f123e09bc472400b81ba0092004c5fb0bfa03d405980d90049001e00385fb0bfa136c05c80190046002426d80970a6214bc1ce809301a100260638950800f17f42fd800700460022003c5fd0bf6001c004cd97003d001e2fd85fd0be2002c09e8017097e001c03d8009001a00fc6d5802a801b17c42fd85fd001a005c07783a2801b253c4b980ad12ed002600884a709f20e744db811d019a301c02683a30055001e00b820d00aa002400b8c8b02320484003836101a60cac6d58098800f001c07183f3015a01f2005c0410bf617f423f80c900aa00e44db8d7d001a00440298007015a002a029c5fd06c210c40d782fa8073301c06e400d8bf617f423f80c900222da45d78053174e008c4db80e31afa0d8401c8431035e0032064c47f0bf617f405980d900ab048c06480f900a6015420740d981b2037604680d281b3047460340d789b6025a064c11b01f1017e26e805f01720322069c02b00460cac1b040a7865600aa009c4d5002500060538000806706fc000401f803e00cc000408d803e0234000402b8002007c01540cf803e0682012c0250001023e000801f011d026e04d80008133026400040c788760002061c6a3000101ae000801f00d503061cf800080d3007c034800080c7000400f8062817f007c6a0405f80be000202ec01f00ba000202dc01f00b6000205ec597000102ee63080008173000400f8cd88167007c20640b18b160002057c225000102b62c88000813f15040004097803e19c40004095803e0bca048c01f05d9022600f870a810f007c16b4079803e0b4a03bc01f058901562c9800080a71654000404b8b1e0002022c3c90001010e1ea8000807f00fc000402980520002010c59b00010076000801f079a0f540a382c68013108c4658967061e25ca000c001003a2ff2000c01f013e000418282c705fa087c24182d9037a11bc3068009064e05fc61985d90de61bd437b86f917b21a6c010827f07ea011438185cf0086150c21c837906160ddc0b08449053a041408180971a8a30c420b840901a609641fb4045803e027c16c81bd18661bcc010827f17b20b1c23783070087173c205826504b20a0a010cb2700820082004c001013e050c0224001803e002416b83cb00022c9c10586970d6630a402381df00860b240138c33042d010e00f800900022c9c10582d70086173c24c81608087007c044860b01aa002402381df05ae0704151824d0ab2014a000c01f05ae0f2c233809f015e0004151855900860d9c0888cbd1952077a004c0771a6a1acc06a8047038200245e1804b01620ae40938d850ab20b24029c219043a015466b404b808e34d4359869907ce0ae40578b270037006c14d40098022011403b8d350d661a6400483e7054202bc593801b0515002600f8011008a01dc69a86b30d3203540e0809f01b2002405883350542049c6c280ad0d2a15641648023064a087403c8059010a014c02580b500de356203bc01f008e0b141798087008b011403b81d30041021e16984cb028a02441a283b507a20d2a022c02701aa021c022809481630584057c09f068e0002042c45908b60212056c6b50d261acc34c83990d2a1564192812b069a14f4183833881572db430d8b68814f1604350408d8b02198a029c0530119027e3c2808c805716041f7402180560084046400980120232047c581011d02763ae802a813716041ad40998b020d5204ac15f0119022e358802a810f0b2c0154013802600aa041c1e10055020642e802a80f300ac1ee808c80ef02340ee802a80eb2774015406d8c9a00aa035c581182101a62c08dc480c716046a4405f8b02)) (q (ReplayFast.packedGroup 3 0xac1ca808d001a34d435c86d5001201d406a809f168e002c12f80af017a030c27586750cf6158a005c0ff0015003e05d8006800b1234002400d811a029a005c06f001d0026003809f0012187c0188147002200a4000801315a60354006806300b602dc062824900e500260a380070062187c014813b0026027c00582c9002a172c000800904ce2e1a004c029016e00a409a8603084a005c4de800901f9005e0788064802b001c306846f013e187415f86e502fe2f0c10f400b8c3e00a400e813b0062004c06a808300b20214027801500ba025c034800b016d0056003809f0c3e00a400a80171722008c1b98b270b9e) (q (ReplayFast.packedGroup 2 0x2bc12f4001895200a44db80010e29003e246802901ae023c028400d800e002c002853d091a01140188009060e008c006829b0d2e1ad402f869306720ae2006c02309ba00dc23c802912e201aa005c0050152001c0018009136e006a001c005026200240f881ed023a000c115825e800b001c2468005001e) (ReplayFast.packedGroup 1 0x10012051c02381bc8003011c00380050a7a123402280090006002c00689b705361a5c35c86d5001e000428280ff0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19682 : (runProg 6 (evenMask 217) (s19682,get4 s19682 0) p19682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5447 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1184 87),(R Z7066 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2155,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u65 Z232 65),(R Z5755 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R Z7322 u16 16),Z1371,Z1371⟩,(R u45 (R u43 Z2394 43) 45),Z3550⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z6292 u16 16) u64 64),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7447,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2617 113),(R Z4196 u22 22)⟩,⟨⟨Z986,(R Z6747 u64 64),Z986,Z986⟩,⟨(R Z1967 u6 6),Z7748,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2840,Z4636⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5472 u22 22) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1200 87),(R Z7175 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2225 43),(R Z3232 u64 64)⟩,⟨⟨(R u87 Z346 87),(R Z5782 u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1412,(R Z7348 u16 16),Z1412,Z1412⟩,Z2485,Z3708⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z6348 u64 64),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1781,(R Z7488 u64 64),Z1781,Z1781⟩,(R u124 Z2672 124),(R (R Z4326 u22 22) u29 29)⟩,⟨⟨Z1004,Z6787,Z1004,Z1004⟩,⟨Z2025,Z7834,Z2025,Z2025⟩,Z2869,(R Z5215 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5653 u29 29) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1296,Z7234,Z1296,Z1296⟩,(R u45 Z2301 45),(R Z3314 u126 126)⟩,⟨⟨Z455,Z5982,Z455,Z455⟩,⟨(R Z1515 u94 94),(R Z7385 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2519 113),Z3769⟩,⟨⟨(R u76 Z809 76),Z6450,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1856,(R Z7560 u64 64),Z1856,Z1856⟩,(R u62 Z2748 62),(R Z4474 u32 32)⟩,⟨⟨Z1028,Z6823,Z1028,Z1028⟩,(R u8 Z2058 8),(R u113 Z2921 113),(R Z5272 u32 32)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5708 u29 29) u32 32),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1317 26),(R Z7293 u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 Z2327 109),Z3467⟩,⟨⟨(R u107 Z556 107),Z6196,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1610,Z7406,Z1610,Z1610⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨(R Z930 u90 90),Z6546,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1887 u108 108),Z7678,(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R Z2810 u23 23),(R Z4554 u32 32)⟩,⟨⟨(R u87 Z1083 87),(R Z6873 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2083,(R u124 (R u107 Z3035 107) 124),(R Z5374 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5454 u22 22) u29 29) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1188 87),Z7112,(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2178,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z5761 u32 32),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1388,(R Z7332 u16 16),Z1388,Z1388⟩,(R u109 (R u107 Z2420 107) 109),Z3620⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6304,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,(R Z7452 u64 64),Z1742,Z1742⟩,(R Z2649 u60 60),(R Z4214 u32 32)⟩,⟨⟨Z992,(R Z6765 u16 16),Z992,Z992⟩,⟨(R u70 Z1976 70),(R Z7768 u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2846,Z4672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5483 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1228 87),(R Z7182 u16 16),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u107 Z2235 107),Z3244⟩,⟨⟨(R u8 Z363 8),Z5792,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u124 Z1446 124),(R Z7356 u16 16),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2507 113),Z3716⟩,⟨⟨(R Z747 u16 16),Z6374,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1802 43),Z7506,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2688 49),(R (R Z4331 u22 22) u32 32)⟩,⟨⟨Z1008,Z6794,Z1008,Z1008⟩,⟨Z2035,(R Z7841 u64 64),Z2035,Z2035⟩,Z2878,(R Z5221 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5659 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u90 90),Z7246,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2312 45),Z3325⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z6012,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1572,(R Z7389 u16 16),Z1572,Z1572⟩,(R u49 Z2523 49),Z3794⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6474,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,Z7646,Z1863,Z1863⟩,Z2770,Z4496⟩,⟨⟨Z1032,Z6833,Z1032,Z1032⟩,Z2063,Z2942,(R Z5315 u22 22)⟩⟩,⟨⟨⟨Z177,(R (R Z5712 u29 29) u32 32),Z177,Z177⟩,⟨(R u26 Z1321 26),(R Z7301 u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u62 (R u45 Z2332 45) 62),Z3495⟩,⟨⟨(R u76 Z594 76),(R Z6236 u16 16),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u87 Z1615 87),(R Z7422 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2575,Z3875⟩,⟨⟨(R Z934 u90 90),Z6654,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u45 Z1898 45),(R Z7684 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u87 Z2817 87),(R Z4562 u32 32)⟩,⟨⟨(R u70 Z1131 70),(R Z6880 u64 64),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2092,(R u107 Z3044 107),(R Z5378 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5460 u22 22) u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1192 87),Z7159,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R Z2203 u108 108),(R u109 Z3145 109)⟩,⟨⟨Z300,(R Z5767 u32 32),Z300,Z300⟩,⟨Z1395,(R Z7338 u16 16),Z1395,Z1395⟩,(R Z2457 u16 16),Z3671⟩,⟨⟨(R u109 Z660 109),Z6318,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,(R Z7467 u64 64),Z1769,Z1769⟩,(R u124 Z2659 124),Z4228⟩,⟨⟨Z996,(R Z6773 u16 16),Z996,Z996⟩,⟨(R u70 Z1988 70),(R Z7814 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2853,(R Z5193 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5489 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1234 87),(R (R Z7187 u16 16) u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u107 Z2239 107),Z3262⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z5819,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u76 Z1456 76),(R Z7360 u16 16),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2511 113),Z3756⟩,⟨⟨Z772,Z6402,Z772,Z772⟩,⟨(R u107 Z1827 107),Z7526,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2713 113),(R Z4346 u22 22)⟩,⟨⟨Z1018,Z6801,Z1018,Z1018⟩,⟨Z2047,(R Z7847 u64 64),Z2047,Z2047⟩,Z2886,(R Z5262 u29 29)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5665 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1309 26),(R Z7256 u64 64),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u109 Z2317 109),Z3392⟩,⟨⟨(R u43 Z531 43),(R Z6108 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1601,(R Z7393 u16 16),Z1601,Z1601⟩,(R u49 Z2532 49),Z3825⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6492 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1870,Z7667,Z1870,Z1870⟩,Z2779,(R (R Z4514 u29 29) u32 32)⟩,⟨⟨Z1041,(R Z6847 u64 64),Z1041,Z1041⟩,(R u8 Z2067 8),(R u124 Z2975 124),(R Z5320 u22 22)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5727 u29 29),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z7308 u16 16),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,(R u109 Z2356 109),Z3501⟩,⟨⟨(R u76 Z602 76),(R Z6256 u16 16),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1671,Z7429,Z1671,Z1671⟩,(R u113 Z2602 113),Z3881⟩,⟨⟨(R Z959 u23 23),(R Z6672 u64 64),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1931 109),(R Z7696 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2822 87),(R Z4569 u32 32)⟩,⟨⟨(R Z1143 u94 94),(R Z7054 u16 16),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R Z2100 u72 72),(R u124 Z3082 124),Z5390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5466 u22 22) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1196 87),(R Z7171 u64 64),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2213 43),(R Z3153 u126 126)⟩,⟨⟨(R u87 Z340 87),(R Z5774 u32 32),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1408,(R (R Z7342 u16 16) u64 64),Z1408,Z1408⟩,Z2481,Z3680⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z6330,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1775,Z7480,Z1775,Z1775⟩,(R u124 Z2665 124),(R Z4274 u32 32)⟩,⟨⟨Z1000,Z6779,Z1000,Z1000⟩,⟨Z2017,(R Z7822 u64 64),Z2017,Z2017⟩,(R Z2865 u64 64),(R (R Z5211 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5498 u22 22),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1253 u72 72),Z7196,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u43 Z2244 43),(R u124 Z3297 124)⟩,⟨⟨(R u65 Z434 65),Z5970,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R Z7381 u16 16),Z1503,Z1503⟩,(R u113 Z2515 113),Z3761⟩,⟨⟨Z776,Z6430,Z776,Z776⟩,⟨Z1837,Z7552,Z1837,Z1837⟩,(R u113 Z2720 113),(R Z4356 u22 22)⟩,⟨⟨Z1024,(R Z6817 u64 64),Z1024,Z1024⟩,⟨(R u8 Z2053 8),(R Z7852 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2891,(R Z5268 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z7286 u64 64),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,(R u109 Z2323 109),Z3399⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z6174,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u87 Z1606 87),Z7399,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2552 113),Z3831⟩,⟨⟨Z883,(R Z6532 u64 64),Z883,Z883⟩,⟨Z1879,Z7674,Z1879,Z1879⟩,Z2787,(R Z4532 u29 29)⟩,⟨⟨(R u87 Z1071 87),Z6869,(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2077,(R u43 Z3018 43),(R Z5326 u22 22)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5743 u29 29),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1362,(R Z7315 u16 16),Z1362,Z1362⟩,(R u109 (R u78 Z2362 78) 109),Z3521⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z6272 u16 16),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1675 u94 94),Z7436,(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u113 Z2612 113),Z3885⟩,⟨⟨(R u87 Z969 87),(R Z6700 u64 64),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1955,(R Z7722 u64 64),Z1955,Z1955⟩,(R u87 Z2831 87),(R Z4574 u32 32)⟩,⟨⟨(R u87 Z1180 87),(R Z7061 u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u124 Z3089 124),(R (R Z5443 u22 22) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5448 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1185 87),(R (R Z7067 u16 16) u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2175,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u65 Z239 65),(R Z5756 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,(R Z7326 u16 16),Z1383,Z1383⟩,(R u45 (R u43 Z2395 43) 45),Z3575⟩,⟨⟨(R u45 Z631 45),Z6296,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7448,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2626,Z4206⟩,⟨⟨Z989,Z6752,Z989,Z989⟩,⟨(R Z1969 u6 6),Z7757,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2841,Z4648⟩⟩,⟨⟨⟨Z35,(R Z5475 u22 22),Z35,Z35⟩,⟨Z1201,(R Z7176 u16 16),Z1201,Z1201⟩,(R u107 Z2232 107),(R Z3234 u64 64)⟩,⟨⟨(R Z348 u72 72),(R Z5785 u32 32),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1413,(R Z7351 u16 16),Z1413,Z1413⟩,(R u49 Z2495 49),Z3710⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z6350,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1782,(R Z7500 u64 64),Z1782,Z1782⟩,Z2673,(R (R Z4328 u22 22) u29 29)⟩,⟨⟨Z1005,Z6788,Z1005,Z1005⟩,⟨Z2028,(R Z7836 u64 64),Z2028,Z2028⟩,Z2872,(R Z5216 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z5655 u29 29),Z88,Z88⟩,⟨Z1299,(R Z7237 u64 64),Z1299,Z1299⟩,(R u45 Z2309 45),Z3318⟩,⟨⟨Z459,Z5984,Z459,Z459⟩,⟨(R Z1516 u94 94),(R Z7386 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2520 113),Z3773⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z6454,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1858,(R Z7622 u64 64),Z1858,Z1858⟩,(R u62 Z2751 62),(R Z4476 u32 32)⟩,⟨⟨Z1029,Z6824,Z1029,Z1029⟩,(R u8 Z2059 8),(R u113 Z2924 113),(R Z5273 u32 32)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5709 u29 29) u32 32),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u30 (R u26 Z1318 26) 30),(R Z7295 u16 16),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,(R u109 Z2328 109),Z3488⟩,⟨⟨(R u107 Z557 107),Z6212,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1612 87),Z7408,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨(R Z931 u90 90),Z6552,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1888 u108 108),Z7679,(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R Z2813 u23 23),(R Z4556 u32 32)⟩,⟨⟨(R u70 Z1124 70),Z6874,(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2086,(R u107 Z3037 107),(R Z5375 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5457 u22 22) u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1189 87),Z7149,(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2180,Z3105⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z5762 u32 32),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1389,(R Z7333 u16 16),Z1389,Z1389⟩,(R u109 (R u107 Z2421 107) 109),Z3639⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6306,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1749,Z7462,Z1749,Z1749⟩,(R Z2650 u60 60),(R Z4216 u32 32)⟩,⟨⟨Z993,(R Z6767 u16 16),Z993,Z993⟩,⟨(R u70 Z1982 70),Z7806,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2847,Z4696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5484 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1229 87),(R Z7183 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u107 Z2236 107),Z3250⟩,⟨⟨(R u8 Z372 8),Z5798,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u76 Z1447 76),(R Z7357 u16 16),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨(R Z748 u16 16),Z6378,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1815 107),Z7507,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),(R (R Z4332 u22 22) u32 32)⟩,⟨⟨Z1009,Z6796,Z1009,Z1009⟩,⟨Z2043,(R Z7842 u64 64),Z2043,Z2043⟩,Z2880,(R Z5248 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5662 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1305 u90 90),(R Z7247 u64 64),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2313 109),Z3328⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z6026 u64 64),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1591,(R Z7390 u16 16),Z1591,Z1591⟩,(R u49 Z2524 49),Z3795⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,Z7647,Z1864,Z1864⟩,Z2772,Z4498⟩,⟨⟨Z1037,Z6842,Z1037,Z1037⟩,(R u8 Z2064 8),Z2946,(R (R Z5316 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5713 u29 29) u32 32),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u26 Z1322 26),(R Z7302 u16 16),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u45 Z2334 45),Z3496⟩,⟨⟨(R u76 Z596 76),(R Z6246 u16 16),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u87 Z1616 87),Z7424,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2576 49),Z3876⟩,⟨⟨Z945,Z6662,Z945,Z945⟩,⟨(R u45 Z1899 45),(R Z7686 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2819,(R Z4564 u32 32)⟩,⟨⟨(R u70 Z1133 70),(R Z6883 u64 64),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R Z2097 u72 72),(R u107 Z3045 107),(R Z5381 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5463 u22 22) u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1193 87),Z7160,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R Z2204 u108 108),(R u109 Z3147 109)⟩,⟨⟨(R u8 Z302 8),(R Z5769 u32 32),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1397,(R Z7339 u16 16),Z1397,Z1397⟩,(R (R Z2458 u16 16) u64 64),Z3672⟩,⟨⟨(R u109 Z663 109),Z6320,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,Z7474,Z1771,Z1771⟩,Z2661,Z4236⟩,⟨⟨Z997,(R Z6774 u16 16),Z997,Z997⟩,⟨Z1990,(R Z7816 u64 64),Z1990,Z1990⟩,Z2856,(R Z5198 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5493 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1236 87),Z7191,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2240 107),Z3263⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5828,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u124 Z1457 124),(R Z7371 u16 16),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2512 113),Z3758⟩,⟨⟨Z773,Z6406,Z773,Z773⟩,⟨(R u107 Z1828 107),Z7528,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113),(R Z4348 u22 22)⟩,⟨⟨Z1019,Z6803,Z1019,Z1019⟩,⟨Z2048,(R Z7848 u64 64),Z2048,Z2048⟩,Z2888,(R Z5263 u29 29)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5666 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1310 26),Z7266,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u109 Z2320 109),Z3393⟩,⟨⟨(R u43 Z532 43),(R Z6168 u64 64),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1602,(R (R Z7394 u16 16) u64 64),Z1602,Z1602⟩,(R u113 Z2549 113),Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6502,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1873,Z7668,Z1873,Z1873⟩,(R Z2781 u126 126),(R (R Z4516 u29 29) u32 32)⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z6857,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R u8 Z2068 8),(R u124 Z2986 124),(R Z5321 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z5731 u29 29),Z194,Z194⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z7309 u16 16),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,(R u109 Z2357 109),Z3506⟩,⟨⟨(R u76 Z603 76),(R Z6262 u16 16),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1672 u94 94),Z7430,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u113 Z2603 113),Z3882⟩,⟨⟨Z960,(R Z6686 u64 64),Z960,Z960⟩,⟨Z1939,Z7706,Z1939,Z1939⟩,(R u87 Z2823 87),(R Z4570 u32 32)⟩,⟨⟨(R u87 Z1175 87),(R Z7056 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R Z2101 u72 72),(R u124 Z3083 124),Z5392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5467 u22 22) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1197 87),(R Z7172 u64 64),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2214 43),(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u87 Z342 87),(R Z5775 u32 32),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1409,(R Z7343 u16 16),Z1409,Z1409⟩,(R Z2482 u108 108),Z3684⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6332,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1778,(R Z7482 u64 64),Z1778,Z1778⟩,Z2667,Z4282⟩,⟨⟨Z1001,Z6781,Z1001,Z1001⟩,⟨Z2018,Z7823,Z2018,Z2018⟩,(R Z2866 u64 64),(R (R Z5212 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5499 u22 22),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u26 Z1258 26),Z7200,(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u43 Z2247 43),(R u124 Z3307 124)⟩,⟨⟨(R u65 Z437 65),Z5972,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1505,(R (R Z7382 u16 16) u64 64),Z1505,Z1505⟩,(R u113 Z2516 113),Z3762⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z6434,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1849,(R Z7556 u64 64),Z1849,Z1849⟩,(R u113 Z2726 113),(R Z4366 u22 22)⟩,⟨⟨Z1025,Z6819,Z1025,Z1025⟩,Z2054,Z2892,(R Z5269 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5683,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z7289 u64 64),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,(R u109 Z2324 109),Z3460⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z6176,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u87 Z1607 87),Z7401,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2553 113),Z3837⟩,⟨⟨(R Z906 u22 22),Z6538,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1882,Z7675,Z1882,Z1882⟩,Z2795,(R Z4536 u29 29)⟩,⟨⟨(R u87 Z1072 87),Z6870,(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2078,(R u124 (R u107 Z3028 107) 124),(R Z5353 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5746 u29 29),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1363,(R Z7317 u16 16),Z1363,Z1363⟩,(R u109 (R u78 Z2364 78) 109),Z3525⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z6274 u16 16),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1676,Z7442,Z1676,Z1676⟩,(R u113 Z2613 113),(R Z3935 u32 32)⟩,⟨⟨(R u87 Z979 87),(R Z6708 u64 64),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1964,(R Z7726 u64 64),Z1964,Z1964⟩,(R u87 Z2832 87),(R Z4576 u32 32)⟩,⟨⟨(R u87 Z1181 87),(R Z7062 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u124 Z3091 124),(R (R Z5444 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5449 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1186 87),(R Z7081 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2176,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5757 u32 32),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1385,(R Z7327 u16 16),Z1385,Z1385⟩,(R u109 (R u107 Z2409 107) 109),Z3578⟩,⟨⟨(R u45 Z633 45),Z6298,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7450,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2628,Z4208⟩,⟨⟨Z990,Z6758,Z990,Z990⟩,⟨(R u70 Z1973 70),(R Z7758 u64 64),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2843,Z4652⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5480 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1220 8),(R Z7177 u16 16),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u107 Z2233 107),(R Z3235 u64 64)⟩,⟨⟨(R u8 Z359 8),Z5789,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1415 26),(R (R Z7352 u16 16) u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u49 Z2505 49),Z3712⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z6354,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1784,Z7502,Z1784,Z1784⟩,(R u124 Z2674 124),(R (R Z4329 u22 22) u32 32)⟩,⟨⟨Z1006,Z6790,Z1006,Z1006⟩,⟨Z2029,Z7837,Z2029,Z2029⟩,Z2876,(R Z5217 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5657 u29 29),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1301 u90 90),Z7238,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 Z2310 45),Z3320⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5992,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R Z1517 u94 94),(R (R Z7387 u16 16) u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2521 113),Z3774⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z6456,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1859,(R Z7626 u64 64),Z1859,Z1859⟩,Z2763,Z4484⟩,⟨⟨Z1030,Z6827,Z1030,Z1030⟩,Z2060,(R u113 Z2928 113),(R Z5276 u32 32)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5710 u29 29) u32 32),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R Z7296 u16 16),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,(R u45 Z2330 45),Z3489⟩,⟨⟨(R u107 Z558 107),(R Z6230 u64 64),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1613 87),(R Z7410 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2558 113),Z3873⟩,⟨⟨Z932,Z6630,Z932,Z932⟩,⟨(R Z1889 u108 108),(R Z7681 u64 64),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2815,(R Z4558 u32 32)⟩,⟨⟨(R u70 Z1127 70),Z6875,(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2087,(R u107 Z3041 107),(R Z5376 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5458 u22 22) u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1190 87),(R Z7151 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2201,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z5763 u32 32),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1391,(R Z7336 u16 16),Z1391,Z1391⟩,Z2435,Z3653⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6308,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1754,Z7463,Z1754,Z1754⟩,Z2651,Z4220⟩,⟨⟨Z994,(R Z6768 u16 16),Z994,Z994⟩,⟨(R u70 Z1984 70),(R Z7807 u64 64),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2850,Z4708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5487 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1231 87),(R Z7184 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2237 107),Z3258⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5807,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u124 Z1448 124),(R Z7358 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2509 113),Z3721⟩,⟨⟨(R Z749 u16 16),Z6384,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1818 107),(R Z7511 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113),(R Z4336 u22 22)⟩,⟨⟨Z1016,Z6798,Z1016,Z1016⟩,⟨Z2044,Z7843,Z2044,Z2044⟩,Z2883,(R (R Z5258 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5663 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1306,Z7251,Z1306,Z1306⟩,(R u109 Z2315 109),Z3351⟩,⟨⟨(R u78 Z503 78),(R Z6028 u64 64),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1599,(R (R Z7391 u16 16) u64 64),Z1599,Z1599⟩,(R u49 Z2526 49),Z3799⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6486,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z7648,Z1866,Z1866⟩,Z2773,Z4500⟩,⟨⟨Z1039,Z6843,Z1039,Z1039⟩,(R u8 Z2065 8),(R u62 Z2963 62),(R (R Z5317 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5716 u29 29) u32 32),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u26 Z1323 26),(R Z7305 u16 16),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u62 (R u45 Z2335 45) 62),Z3498⟩,⟨⟨(R u76 Z597 76),(R Z6248 u16 16),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u87 Z1618 87),Z7426,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2579 49),Z3878⟩,⟨⟨(R Z957 u23 23),Z6668,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1918 109),(R Z7687 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2820 87),(R Z4566 u32 32)⟩,⟨⟨(R u70 Z1137 70),(R Z7052 u64 64),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R Z2098 u72 72),(R u124 Z3079 124),Z5382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5464 u22 22) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1194 87),(R Z7162 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R Z2205 u108 108),(R u109 Z3150 109)⟩,⟨⟨(R u8 Z305 8),(R Z5770 u32 32),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1401,(R Z7340 u16 16),Z1401,Z1401⟩,(R (R Z2459 u16 16) u64 64),Z3675⟩,⟨⟨(R u109 Z664 109),Z6326,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R Z7478 u64 64),Z1772,Z1772⟩,(R u124 Z2662 124),Z4240⟩,⟨⟨Z998,(R Z6777 u16 16),Z998,Z998⟩,⟨Z1996,(R Z7817 u64 64),Z1996,Z1996⟩,Z2859,Z5203⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5494 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1240,Z7192,Z1240,Z1240⟩,(R (R u107 Z2241 107) u108 108),(R u124 Z3295 124)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5843,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z7377 u16 16),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u113 Z2513 113),Z3759⟩,⟨⟨Z774,Z6410,Z774,Z774⟩,⟨(R u107 Z1830 107),Z7541,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2718 113),(R Z4350 u22 22)⟩,⟨⟨Z1021,(R Z6805 u64 64),Z1021,Z1021⟩,⟨Z2049,(R Z7850 u64 64),Z2049,Z2049⟩,Z2889,(R Z5264 u29 29)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5667 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1311 26),(R Z7271 u64 64),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u109 Z2321 109),Z3395⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z6170 u16 16),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u87 Z1603 87),(R (R Z7396 u16 16) u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u113 Z2550 113),Z3829⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6504,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z7672 u64 64),Z1875,Z1875⟩,(R Z2784 u126 126),(R Z4520 u29 29)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6858,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u8 Z2069 8),(R (R Z2997 u90 90) u126 126),(R Z5322 u22 22)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5739 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1327 26),(R Z7310 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 (R u78 Z2359 78) 109),Z3517⟩,⟨⟨(R u76 Z605 76),(R Z6264 u16 16),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1673 u94 94),(R Z7433 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2604 113),Z3883⟩,⟨⟨(R u87 Z967 87),(R Z6688 u64 64),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1943,Z7710,Z1943,Z1943⟩,(R u87 Z2828 87),(R Z4571 u32 32)⟩,⟨⟨(R u87 Z1177 87),(R Z7057 u16 16),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u124 Z3085 124),Z5398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5468 u22 22) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1198 87),(R Z7173 u16 16),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2222 43),(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z5778 u32 32),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1410,(R Z7346 u16 16),Z1410,Z1410⟩,(R Z2483 u108 108),Z3688⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z6344,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1779,(R Z7485 u64 64),Z1779,Z1779⟩,(R u124 Z2668 124),Z4294⟩,⟨⟨Z1002,Z6783,Z1002,Z1002⟩,⟨Z2020,(R Z7829 u64 64),Z2020,Z2020⟩,Z2867,(R Z5213 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5502 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1292,(R Z7201 u64 64),Z1292,Z1292⟩,(R u45 Z2299 45),(R u124 Z3308 124)⟩,⟨⟨(R u65 Z440 65),Z5976,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1513 u94 94),(R Z7383 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2517 113),Z3763⟩,⟨⟨(R u78 Z806 78),Z6442,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1850,Z7557,Z1850,Z1850⟩,Z2734,(R Z4368 u22 22)⟩,⟨⟨Z1026,Z6821,Z1026,Z1026⟩,(R u8 Z2056 8),Z2893,(R Z5270 u32 32)⟩⟩,⟨⟨⟨Z139,Z5694,Z139,Z139⟩,⟨(R u26 Z1315 26),(R Z7291 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 Z2325 109),Z3464⟩,⟨⟨(R u107 Z551 107),Z6182,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,Z7403,Z1608,Z1608⟩,(R u113 Z2554 113),Z3854⟩,⟨⟨Z921,Z6540,Z921,Z921⟩,⟨(R Z1884 u108 108),Z7676,(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2801,(R Z4540 u29 29)⟩,⟨⟨Z1077,Z6871,Z1077,Z1077⟩,Z2080,(R u124 (R u107 Z3031 107) 124),(R (R Z5363 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5749 u29 29),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1365,(R Z7318 u16 16),Z1365,Z1365⟩,(R u45 (R u43 Z2383 43) 45),Z3545⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z6276 u16 16),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1677 u94 94),(R Z7443 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2614 113),Z4192⟩,⟨⟨(R u87 Z980 87),(R Z6732 u16 16),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1965 u6 6),(R Z7732 u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u87 Z2833 87),(R Z4586 u32 32)⟩,⟨⟨(R u87 Z1182 87),(R Z7063 u16 16),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u124 Z3093 124),(R Z5445 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5450 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1187 87),(R Z7106 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2177,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z5760 u32 32),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1387,(R Z7330 u16 16),Z1387,Z1387⟩,(R u109 (R u107 Z2419 107) 109),Z3613⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6302,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1731,Z7451,Z1731,Z1731⟩,Z2647,(R Z4212 u29 29)⟩,⟨⟨Z991,(R Z6764 u16 16),Z991,Z991⟩,⟨Z1975,(R Z7765 u64 64),Z1975,Z1975⟩,Z2844,Z4656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5482 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z7178 u16 16),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,(R u107 Z2234 107),(R Z3236 u64 64)⟩,⟨⟨(R u8 Z360 8),Z5791,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1445 76),(R Z7355 u16 16),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2506 113),Z3713⟩,⟨⟨(R Z746 u16 16),Z6356,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1789 43),Z7504,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2677,(R (R Z4330 u22 22) u32 32)⟩,⟨⟨Z1007,(R Z6792 u64 64),Z1007,Z1007⟩,⟨Z2032,(R Z7839 u64 64),Z2032,Z2032⟩,Z2877,(R Z5218 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5658 u29 29),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1302 u90 90),Z7240,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 Z2311 45),Z3322⟩,⟨⟨(R u78 Z492 78),Z6010,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1518,(R Z7388 u16 16),Z1518,Z1518⟩,Z2522,Z3793⟩,⟨⟨(R u78 Z819 78),Z6470,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1862,(R Z7629 u64 64),Z1862,Z1862⟩,Z2764,Z4488⟩,⟨⟨Z1031,(R Z6828 u64 64),Z1031,Z1031⟩,(R u8 Z2062 8),(R u113 Z2937 113),Z5288⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5711 u29 29) u32 32),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R Z7297 u16 16),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,(R u45 Z2331 45),Z3491⟩,⟨⟨(R u76 Z592 76),(R Z6234 u16 16),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,Z7421,Z1614,Z1614⟩,Z2574,Z3874⟩,⟨⟨(R Z933 u90 90),(R Z6650 u64 64),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),Z7682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2816,(R Z4560 u32 32)⟩,⟨⟨Z1128,(R Z6877 u64 64),Z1128,Z1128⟩,Z2089,(R u107 Z3042 107),(R Z5377 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5459 u22 22) u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1191 87),(R Z7157 u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R Z2202 u108 108),(R u109 Z3143 109)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z5764 u32 32),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1394,(R Z7337 u16 16),Z1394,Z1394⟩,(R Z2456 u64 64),Z3654⟩,⟨⟨(R u109 Z657 109),Z6312,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z7466,Z1768,Z1768⟩,(R Z2652 u60 60),Z4224⟩,⟨⟨Z995,(R Z6769 u16 16),Z995,Z995⟩,⟨(R u70 Z1985 70),(R Z7811 u64 64),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2852,Z4720⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5488 u22 22),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1232 87),(R Z7186 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2238 107),Z3260⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5818,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z7359 u16 16),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u113 Z2510 113),Z3739⟩,⟨⟨Z755,(R Z6400 u64 64),Z755,Z755⟩,⟨(R u107 Z1819 107),Z7525,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2712 113),(R Z4340 u22 22)⟩,⟨⟨Z1017,Z6800,Z1017,Z1017⟩,⟨Z2046,(R Z7845 u64 64),Z2046,Z2046⟩,Z2884,(R Z5260 u29 29)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5664 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 (R u26 Z1308 26) 30),Z7255,(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,(R u109 Z2316 109),Z3357⟩,⟨⟨Z512,(R Z6105 u16 16),Z512,Z512⟩,⟨(R u87 Z1600 87),(R Z7392 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2529 49),Z3800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6490 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R Z7651 u64 64),Z1867,Z1867⟩,Z2776,Z4512⟩,⟨⟨Z1040,Z6845,Z1040,Z1040⟩,Z2066,(R u62 (R u26 Z2965 26) 62),(R Z5319 u22 22)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z5726 u29 29),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u30 (R u26 Z1324 26) 30),(R (R Z7306 u16 16) u64 64),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,(R u62 (R u45 Z2337 45) 62),Z3500⟩,⟨⟨(R u76 Z599 76),(R Z6254 u16 16),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1621,Z7428,Z1621,Z1621⟩,(R u49 Z2588 49),Z3880⟩,⟨⟨(R Z958 u23 23),(R Z6670 u64 64),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1930 109),Z7695,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2821,(R Z4568 u32 32)⟩,⟨⟨(R u70 Z1140 70),(R Z7053 u16 16),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R Z2099 u72 72),(R u124 Z3080 124),Z5385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5465 u22 22) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1195 87),(R Z7166 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u43 Z2212 43),(R u109 Z3151 109)⟩,⟨⟨(R u8 Z309 8),(R Z5773 u32 32),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1407,(R Z7341 u16 16),Z1407,Z1407⟩,(R (R Z2460 u16 16) u64 64),Z3677⟩,⟨⟨(R u78 Z698 78),Z6328,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1773,Z7479,Z1773,Z1773⟩,(R u124 Z2663 124),Z4252⟩,⟨⟨Z999,(R (R Z6778 u16 16) u64 64),Z999,Z999⟩,⟨Z2006,Z7819,Z2006,Z2006⟩,(R Z2864 u64 64),(R Z5210 u22 22)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5495 u22 22),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1242,Z7194,Z1242,Z1242⟩,(R u43 Z2243 43),(R u124 Z3296 124)⟩,⟨⟨Z406,(R Z5966 u16 16),Z406,Z406⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z7379 u16 16),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,(R u113 Z2514 113),Z3760⟩,⟨⟨Z775,Z6422,Z775,Z775⟩,⟨Z1833,(R Z7545 u64 64),Z1833,Z1833⟩,(R u113 Z2719 113),(R Z4352 u22 22)⟩,⟨⟨Z1023,Z6812,Z1023,Z1023⟩,⟨Z2051,(R Z7851 u64 64),Z2051,Z2051⟩,Z2890,(R Z5267 u29 29)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5668 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z7282 u64 64),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,(R u109 Z2322 109),Z3397⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z6172 u16 16),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1604,(R (R Z7397 u16 16) u64 64),Z1604,Z1604⟩,(R u113 Z2551 113),Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z7673,Z1876,Z1876⟩,(R Z2786 u126 126),(R Z4524 u29 29)⟩,⟨⟨(R u87 Z1070 87),(R Z6862 u64 64),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2076,Z2999,(R Z5323 u22 22)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5742 u29 29),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1360,(R Z7314 u16 16),Z1360,Z1360⟩,(R u109 Z2360 109),Z3519⟩,⟨⟨(R u76 Z608 76),(R Z6270 u16 16),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1674 u94 94),Z7434,(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u113 Z2605 113),Z3884⟩,⟨⟨(R u87 Z968 87),(R Z6698 u64 64),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1949,(R Z7711 u64 64),Z1949,Z1949⟩,(R u87 Z2829 87),(R Z4572 u32 32)⟩,⟨⟨(R u87 Z1179 87),(R Z7058 u16 16),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u45 (R u43 Z2114 43) 45),(R u124 Z3087 124),Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5469 u22 22) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1199 87),(R Z7174 u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2223 43),Z3211⟩,⟨⟨(R u87 Z345 87),(R Z5779 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1411,(R Z7347 u16 16),Z1411,Z1411⟩,(R Z2484 u108 108),Z3707⟩,⟨⟨(R u78 Z710 78),(R Z6346 u64 64),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1780,(R Z7487 u64 64),Z1780,Z1780⟩,(R u124 Z2671 124),(R Z4324 u22 22)⟩,⟨⟨Z1003,Z6785,Z1003,Z1003⟩,⟨Z2021,Z7833,Z2021,Z2021⟩,Z2868,(R Z5214 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5505 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1293,Z7233,Z1293,Z1293⟩,(R u45 Z2300 45),(R u124 Z3309 124)⟩,⟨⟨(R u65 Z446 65),Z5978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1514 u94 94),(R Z7384 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2518 113),Z3764⟩,⟨⟨(R u78 Z807 78),(R Z6446 u64 64),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,Z7558,Z1853,Z1853⟩,(R u62 Z2745 62),(R Z4472 u29 29)⟩,⟨⟨Z1027,Z6822,Z1027,Z1027⟩,Z2057,Z2916,(R Z5271 u32 32)⟩⟩,⟨⟨⟨Z141,Z5698,Z141,Z141⟩,⟨(R u26 Z1316 26),(R Z7292 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 Z2326 109),Z3465⟩,⟨⟨(R u107 Z554 107),Z6190,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1609 87),Z7405,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2555 113),Z3861⟩,⟨⟨Z922,Z6542,Z922,Z922⟩,⟨(R Z1885 u108 108),(R Z7677 u64 64),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2804,(R Z4552 u29 29)⟩,⟨⟨(R u87 Z1082 87),Z6872,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2081,(R u124 (R u107 Z3033 107) 124),(R Z5373 u32 32)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5753 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1366,(R (R Z7319 u16 16) u64 64),Z1366,Z1366⟩,(R u45 (R u43 Z2393 43) 45),Z3546⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z6288 u16 16),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7445,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2616 113),(R Z4194 u22 22)⟩,⟨⟨(R u87 Z981 87),Z6742,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1966 u6 6),(R Z7747 u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2834,(R Z4588 u32 32)⟩,⟨⟨(R u87 Z1183 87),(R Z7065 u16 16),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u124 Z3096 124),(R Z5446 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19682 ok19682)
