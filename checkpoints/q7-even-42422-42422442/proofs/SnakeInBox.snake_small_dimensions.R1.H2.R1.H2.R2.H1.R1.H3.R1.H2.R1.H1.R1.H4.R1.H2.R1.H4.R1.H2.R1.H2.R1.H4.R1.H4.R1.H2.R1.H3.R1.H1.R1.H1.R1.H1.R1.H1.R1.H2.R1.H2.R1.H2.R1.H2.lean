import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (node (lf 11611234445) (lf 9298086841542593069086) (lf 11611234445) (lf 11611234445)) (node (lf 186924761907220) (lf 9372026976508780085344) (lf 186924761907220) (lf 186924761907220)) (lf 8121147509)) (node (node (lf 11342651529) (lf 927851487487967304) (lf 11342651529) (lf 11342651529)) (node (lf 9076653868811560468630) (lf 7527082324569524437036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 9002812830075578630164) (lf 1876163) (lf 1876163)) (lf 3244303)) (node (node (lf 83572884127876) (lf 109961363914776) (lf 83572884127876) (lf 83572884127876)) (node (lf 1630403) (lf 131955220676686) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 129753378816036) (lf 136905372803241) (lf 136905372803241)) (lf 3391829)) (node (node (lf 88255274414891845003001860) (lf 7527028273677414498334) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12248998395249496195084) (lf 8855355989767643299894) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1144045712696983758) (lf 734173610880778264))) (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (node (lf 1369155863667114024) (lf 112161460944936) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 794713) (lf 114358336749576) (lf 794713) (lf 794713)) (lf 16980599027)) (node (node (lf 11476787339) (lf 1117015865977405536) (lf 11476787339) (lf 11476787339)) (node (lf 4362412057) (lf 9371864818334892130348) (lf 4362412057) (lf 4362412057)) (node (lf 7315693637) (lf 127554355527716) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 12282159251) (lf 9297969744653746339864) (lf 12282159251) (lf 12282159251)) (node (lf 13893165191) (lf 7527091336166825705524) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 127554758180906) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 819747502366670982) (lf 105563719991326) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 61028197556239) (lf 9150485886046581620800) (lf 61028197556239) (lf 61028197556239)) (lf 132507124990160) (lf 1080971123154092056))) (node (node (node (lf 10000375941) (lf 1008905279020490804) (lf 10000375941) (lf 10000375941)) (node (lf 3557187605) (lf 8855301938875533361192) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454455960) (lf 9002749775282748817420) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1139548161054703836)) (node (node (lf 1216014781350232070) (lf 1144052856904466556) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16913006772) (lf 138550545711156) (lf 16913006772) (lf 16913006772)) (node (lf 7047274535) (lf 107764890763326) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 10671579275) (lf 9371810764144247308312) (lf 10671579275) (lf 10671579275)) (node (lf 114912455598217) (lf 7600977391653600460852) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016824868412175078228012) (lf 127556503011396) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342697)) (node (node (lf 7046766601) (lf 9150395795362336374814) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434573) (lf 9372026958916594040896) (lf 62127843434573) (lf 62127843434573)) (lf 8389566517) (lf 1080971123556745246))) (node (node (node (lf 11208417415) (lf 1135014320695902262) (lf 11208417415) (lf 11208417415)) (node (lf 16443154597) (lf 9298239969427482083368) (lf 16443154597) (lf 16443154597)) (node (lf 193520556769360) (lf 104463537258516) (lf 193520556769360) (lf 193520556769360)) (lf 3227907)) (node (node (lf 3422724115) (lf 7600815246673852039192) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117047) (lf 138551351017536) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129453998121) (lf 1949806) (lf 62129453998121) (lf 62129453998121)) (lf 3408201)) (node (node (lf 104464276209806) (lf 9371873814539030609944) (lf 104464276209806) (lf 104464276209806)) (node (lf 15772262603) (lf 9372080995515052818484) (lf 15772262603) (lf 15772262603)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 1053936882281627786) (lf 8855301933377975222302) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206735) (lf 9372026963314640552008) (lf 15101206735) (lf 15101206735)) (lf 8523817079) (lf 11543085091)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 9371954882630858309662) (lf 15906218149) (lf 15906218149)) (node (lf 974919) (lf 9298276037806919712880) (lf 974919) (lf 974919)) (lf 136905708437736)) (node (node (lf 7379454317793297612932) (lf 1117002671837872200) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120623157) (lf 9371756731943835041836) (lf 8120623157) (lf 8120623157)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (lf 3440925)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063144) (lf 7674647266661679644710) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539285)) (node (node (lf 125906229469349) (lf 9371702681051725103134) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886871693) (lf 9298086854736732602422) (lf 130305886871693) (lf 130305886871693)) (lf 7584211049) (lf 10201096216))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (node (lf 7717969971) (lf 136350717116456) (lf 7717969971) (lf 7717969971)) (node (lf 6510288969) (lf 6272559594774731063308) (lf 6510288969) (lf 6510288969)) (lf 1144052860663513322)) (node (node (lf 1155085) (lf 1135030264486920288) (lf 1155085) (lf 1155085)) (node (lf 11511308763640348606488) (lf 9371954890327439704108) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15906709733) (lf 93469628776486) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 6715326495144419672198) (lf 7527091320773662916632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 107764085456946) (lf 16040943787) (lf 16040943787)) (lf 3473761)) (node (node (lf 1035927981061849222) (lf 123155906297886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920481182758518798) (lf 8855355995265201438784) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 7986896947) (lf 10940039198))) (node (node (node (lf 13221666949) (lf 1135014320561684532) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 7527172394363048755240) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 9002776796880513089548) (lf 2056413) (lf 2056413)) (lf 1720444884832075838)) (node (node (lf 13892706439) (lf 6715326495137909162008) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 114362363281476) (lf 15638257863) (lf 15638257863)) (lf 3359035)) (node (node (lf 2326548) (lf 8855337958876459368472) (lf 2326548) (lf 2326548)) (node (lf 8560262142083443769540) (lf 9371864822732938641460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091621) (lf 127557308317776) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)) (node (node (lf 128104447385737) (lf 7379517371482252951582) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 7600977402648716738632) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576181) (lf 1144021518340046878))) (node (node (node (lf 40134926082057) (lf 900825489529700416) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 123709823844560) (lf 134150351650836) (lf 123709823844560) (lf 123709823844560)) (lf 3514795)) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 139650863194294) (lf 123158724870216) (lf 139650863194294) (lf 139650863194294)) (node (lf 108807751488355205487591464) (lf 6567806592340562624548) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3162443)) (node (node (lf 319523) (lf 9371954879332323426328) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (lf 69826438291535) (lf 3441021)) (node (node (lf 3020251173) (lf 7527172388865490616350) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353741) (lf 8855365009061525962828) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631) (lf 810742501865848876)))) (node (node (node (node (lf 1597573) (lf 13691805772) (lf 1597573) (lf 1597573)) (node (lf 4362444841) (lf 9298275992726942973982) (lf 4362444841) (lf 4362444841)) (node (lf 1777863) (lf 93467615510536) (lf 1777863) (lf 1777863)) (lf 136905574121688)) (node (node (lf 2885804043) (lf 1008918479804039244) (lf 2885804043) (lf 2885804043)) (node (lf 3691323417) (lf 8264961094718503436332) (lf 3691323417) (lf 3691323417)) (node (lf 1925283) (lf 127553281785876) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 2080563207) (lf 6715425574329711493144) (lf 2080563207) (lf 2080563207)) (node (lf 1026930679425286276) (lf 136355548954736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052578913616040) (lf 129753513033766) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 7379472335485979164702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577312605488510992464) (lf 819744752580083736))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (node (lf 133602945163411) (lf 8264952085320225423400) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973286937) (lf 81373255860236) (lf 5973286937) (lf 5973286937)) (lf 208915598884972)) (node (node (lf 11610988683) (lf 1135039060579942512) (lf 11610988683) (lf 11610988683)) (node (lf 172631513350186) (lf 100067638165556) (lf 172631513350186) (lf 172631513350186)) (node (lf 16443613413) (lf 107763548586026) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 119307280490633) (lf 9297978751853001097240) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259970569) (lf 8265006135112823734324) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 134152364916786) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 335911) (lf 139648580960286) (lf 335911) (lf 335911)) (node (lf 1071971074416656582) (lf 8265069192104676802624) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1126035163149394098) (lf 819744752982736926))) (node (node (node (lf 2617319431) (lf 900827140072210486) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 8265060171711282511912) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056347) (lf 129751768203276) (lf 2056347) (lf 2056347)) (lf 140204511772910)) (node (node (lf 14026924173) (lf 8264852997332330070040) (lf 14026924173) (lf 14026924173)) (node (lf 35738356211743) (lf 136351656640566) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911015) (lf 134154378182736) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 157232243326990) (lf 8265060162915189489688) (lf 157232243326990) (lf 157232243326990)) (node (lf 8560262142083443769480) (lf 9150593965840568942644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091565) (lf 129757942218856) (lf 139104396091565) (lf 139104396091565)) (lf 3178869)) (node (node (lf 127554691563656) (lf 8855256897381701435422) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912858317001) (lf 8855365006862502707272) (lf 114912858317001) (lf 114912858317001)) (lf 139104664461493) (lf 1008898681950502947))) (node (node (node (lf 9740205152083657170948) (lf 927847087293972544) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34638307680295) (lf 112161729380396) (lf 34638307680295) (lf 34638307680295)) (node (lf 843877) (lf 8707601874500905631764) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 3556974613) (lf 7527046284777389129752) (lf 3556974613) (lf 3556974613)) (node (lf 139650796011678) (lf 139651399532616) (lf 139650796011678) (lf 139650796011678)) (node (lf 136904835915977) (lf 93469494558756) (lf 136904835915977) (lf 136904835915977)) (lf 3457357)) (node (node (lf 1368227) (lf 9298275989428408090648) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 9371810780636921724982) (lf 59928551710789) (lf 59928551710789)) (lf 140203907735759) (lf 3383707)) (node (node (lf 59926403964965) (lf 9150485867354883948574) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 9372026965513663807564) (lf 15101206729) (lf 15101206729)) (lf 16712130743) (lf 918841537910636588)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (node (lf 167130062749736) (lf 98967321215016) (lf 167130062749736) (lf 167130062749736)) (node (lf 1630359) (lf 8560036922513145774088) (lf 1630359) (lf 1630359)) (lf 1024123)) (node (node (lf 10403029131) (lf 1144026468625399884) (lf 10403029131) (lf 10403029131)) (node (lf 4362510361) (lf 7600959372857044434988) (lf 4362510361) (lf 4362510361)) (node (lf 1876069) (lf 134150351650836) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 10671562903) (lf 7600869289869380583448) (lf 10671562903) (lf 10671562903)) (node (lf 6912811079) (lf 139654620758136) (lf 6912811079) (lf 6912811079)) (node (lf 7449960491) (lf 8707718980185845383210) (lf 7449960491) (lf 7449960491)) (lf 3391835)) (node (node (lf 10847144904496058220550) (lf 9150359766565317345310) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 7527172407557188288576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057856721) (lf 918841536568459288))) (node (node (node (lf 9463472261) (lf 878307492533633076) (lf 9463472261) (lf 9463472261)) (node (lf 1089970077883973778) (lf 9371765736944066543656) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272217) (lf 1146892) (lf 15101272217) (lf 15101272217)) (lf 16980599021)) (node (node (lf 13758734477) (lf 1135043458626453624) (lf 13758734477) (lf 13758734477)) (node (lf 16980123829) (lf 113261777895476) (lf 16980123829) (lf 16980123829)) (node (lf 16443547813) (lf 1392682) (lf 16443547813) (lf 16443547813)) (lf 3211569)) (node (node (lf 972861642219094152) (lf 8265006119719660945432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99135754527527676485877768) (lf 8265042163909842763828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 8560226106682844512324) (lf 62129722466349) (lf 62129722466349)) (lf 3178857)) (node (node (lf 7046766629) (lf 7527082316872943042590) (lf 7046766629) (lf 7046766629)) (node (lf 1071970524325265550) (lf 9371873836529263165504) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8389599349) (lf 900827138461597726))) (node (node (node (lf 9597689991) (lf 1008906378532118582) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 9371864816135868874792) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353229) (lf 93468018163726) (lf 16980353229) (lf 16980353229)) (lf 1148555360443678910)) (node (node (lf 114358739894408) (lf 92369177608216) (lf 114358739894408) (lf 114358739894408)) (node (lf 8523341879) (lf 112163071557696) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243913) (lf 134155988795496) (lf 62129454243913) (lf 62129454243913)) (lf 3227973)) (node (node (lf 105014032031887) (lf 9371864807339775852568) (lf 105014032031887) (lf 105014032031887)) (node (lf 7181295691) (lf 9298239976024551850036) (lf 7181295691) (lf 7181295691)) (node (lf 9298240007368016167116) (lf 134156391448686) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424633)) (node (node (lf 10994736873683535806474) (lf 7379562407478526738462) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085573321) (lf 8855446071655795523656) (lf 123709085573321) (lf 123709085573321)) (lf 1117027414004498612) (lf 1080956280485314600))) (node (node (node (lf 10268778629) (lf 1135014321366990912) (lf 10268778629) (lf 10268778629)) (node (lf 1107989974220161190) (lf 136350985551916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106994141370981130044981282) (lf 6567806583544469602324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 434197) (lf 9371720692151699734552) (lf 434197) (lf 434197)) (node (lf 1597507) (lf 136353133035596) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 8707718976887310499876) (lf 132506789388457) (lf 132506789388457)) (lf 3440975)) (node (node (lf 29140078370853) (lf 6641584558137745408030) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788374758) (lf 3506559)) (node (node (lf 7315234829) (lf 9150503881753393463326) (lf 7315234829) (lf 7315234829)) (node (lf 7852302357) (lf 9298239990318203011150) (lf 7852302357) (lf 7852302357)) (lf 17114783927) (lf 1135014320024813612))))) (node (node (node (node (node (lf 90119) (lf 12215148598) (lf 90119) (lf 90119)) (node (lf 15906218155) (lf 8855446048566051340318) (lf 15906218155) (lf 15906218155)) (node (lf 729159) (lf 9298276029010826690656) (lf 729159) (lf 729159)) (lf 8121131113)) (node (node (lf 13490135177) (lf 1008916280780783688) (lf 13490135177) (lf 13490135177)) (node (lf 4362526773) (lf 8264952087519248678956) (lf 4362526773) (lf 4362526773)) (node (lf 1876131) (lf 97866467393556) (lf 1876131) (lf 1876131)) (lf 3408153)) (node (node (lf 98966248267922) (lf 112160387203096) (lf 98966248267922) (lf 98966248267922)) (node (lf 1663171) (lf 136353267253326) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 130852890460196) (lf 132506789159081) (lf 132506789159081)) (lf 3424597)) (node (node (lf 99517413531813) (lf 8264898036627138740254) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386380) (lf 9298077847537477845046) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1974385) (lf 878288798956634136))) (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 729161) (lf 134149546344456) (lf 729161) (lf 729161)) (lf 16980599019)) (node (node (lf 13624270987) (lf 1135030259721961507) (lf 13624270987) (lf 13624270987)) (node (lf 8120705065) (lf 9150512896649229615148) (lf 8120705065) (lf 8120705065)) (node (lf 7315693605) (lf 129753378816036) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 10671546503) (lf 9371756720948718764056) (lf 10671546503) (lf 10671546503)) (node (lf 8486430125394151096454) (lf 7600878312461798129716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 9003074050948594499626) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 1035927981128999074) (lf 109961766567966) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12322920481182758551622) (lf 9298059838636526469184) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507124957392) (lf 1116999920173121560))) (node (node (node (lf 11074117765) (lf 1008913530995081268) (lf 11074117765) (lf 11074117765)) (node (lf 7852171315) (lf 9150449844055423057960) (lf 7852171315) (lf 7852171315)) (node (lf 1007691) (lf 90169349013516) (lf 1007691) (lf 1007691)) (lf 2089087)) (node (node (lf 10671480971) (lf 6346391613663047041048) (lf 10671480971) (lf 10671480971)) (node (lf 16913006764) (lf 139650057355316) (lf 16913006764) (lf 16913006764)) (node (lf 7449927719) (lf 129755123646526) (lf 7449927719) (lf 7449927719)) (lf 3178809)) (node (node (lf 86871821664394) (lf 7527172385566955733016) (lf 86871821664394) (lf 86871821664394)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 129755526299716) (lf 139104396091627) (lf 139104396091627)) (lf 3178861)) (node (node (lf 92919941079177) (lf 9297969747952281223198) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412361) (lf 9298276011418640646208) (lf 53331750412361) (lf 53331750412361)) (lf 112434676557187077582389300) (lf 1116999920575774750))) (node (node (node (lf 13356032135) (lf 1144014369366392867) (lf 13356032135) (lf 13356032135)) (node (lf 16443154581) (lf 9372026945722454507560) (lf 16443154581) (lf 16443154581)) (node (lf 23623114840) (lf 127553281785876) (lf 23623114840) (lf 23623114840)) (lf 3252619)) (node (node (lf 10134659219) (lf 8264898033328603856920) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117023) (lf 139650862661696) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500509225) (lf 1998964) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 104464276177038) (lf 8855446045267516456984) (lf 104464276177038) (lf 104464276177038)) (node (lf 13758980235) (lf 7379562420672666271798) (lf 13758980235) (lf 13758980235)) (lf 9298240007367613317292) (lf 3375485)) (node (node (lf 1053936882281627786) (lf 9150449838557864919070) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16174948559) (lf 9298276015816687157320) (lf 16174948559) (lf 16174948559)) (lf 8121147447) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 13423108168) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 9150666011339979096094) (lf 130303739076749) (lf 130303739076749)) (node (lf 581655) (lf 9372063014101892137072) (lf 581655) (lf 581655)) (lf 136905708437720)) (node (node (lf 1006739467) (lf 1135017070347386952) (lf 1006739467) (lf 1006739467)) (node (lf 4362526761) (lf 7379517379178834346028) (lf 4362526761) (lf 4362526761)) (node (lf 1892515) (lf 8560226080294565445652) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 2080579607) (lf 136349643374616) (lf 2080579607) (lf 2080579607)) (node (lf 1026932878649893058) (lf 136354475212896) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 107763280150566) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724033677) (lf 9371873831031705026614) (lf 114912724033677) (lf 114912724033677)) (lf 7584211025) (lf 13087473688))) (node (node (node (lf 2483101701) (lf 16643981379) (lf 2483101701) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 138549740404776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120967257) (lf 6567707499954620760076) (lf 8120967257) (lf 8120967257)) (lf 2072701)) (node (node (lf 5167489035) (lf 1144037463741677664) (lf 5167489035) (lf 5167489035)) (node (lf 4228276267) (lf 9150666019036560490540) (lf 4228276267) (lf 4228276267)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 1253401) (lf 7600878297068635340824) (lf 1253401) (lf 1253401)) (node (lf 57729796874311) (lf 9371765743541136310324) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 127555295051826) (lf 16846250155) (lf 16846250155)) (lf 3490145)) (node (node (lf 1384489) (lf 131951999451166) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 9150503900445091135552) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 1144021519816441908) (lf 13221798021) (lf 13221798021)) (node (lf 3557072917) (lf 8265042157312772997160) (lf 3557072917) (lf 3557072917)) (node (lf 1810587) (lf 8707664920497642422284) (lf 1810587) (lf 1810587)) (lf 1720444884563640382)) (node (node (lf 13892837519) (lf 7084261376612771282968) (lf 13892837519) (lf 13892837519)) (node (lf 4362592311) (lf 113261912113206) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 1605700) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 2326540) (lf 9150485864056349065240) (lf 2326540) (lf 2326540)) (node (lf 7969930299079227113608) (lf 9150512901047276126260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823949) (lf 129756331606096) (lf 132507057823949) (lf 132507057823949)) (lf 3457393)) (node (node (lf 92919873962120) (lf 7527091324072197799966) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843418185) (lf 8855355999663247949896) (lf 62127843418185) (lf 62127843418185)) (lf 139104933028069) (lf 11275624488))) (node (node (node (lf 9740061028098481635332) (lf 900827140743299136) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3691405351) (lf 100067101294636) (lf 3691405351) (lf 3691405351)) (node (lf 15101296856) (lf 1212436) (lf 15101296856) (lf 15101296856)) (lf 3178761)) (node (node (lf 801725406134829203) (lf 6641602569237720039448) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1144019871287656606) (lf 131954818023496) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 108807751488355205353373736) (lf 7010528450110397169700) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244363)) (node (node (lf 352291) (lf 9150666008041444212760) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 8855301946572114755638) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735787) (lf 3506557)) (node (node (lf 3020251149) (lf 7600959365160463040542) (lf 3020251149) (lf 3020251149)) (node (lf 15101206733) (lf 9298086866831360507980) (lf 15101206733) (lf 15101206733)) (lf 16712130803) (lf 878300894926897196)))) (node (node (node (node (lf 1138823) (lf 13825761358) (lf 1138823) (lf 1138823)) (node (lf 7583670313) (lf 9372062969021915398174) (lf 7583670313) (lf 7583670313)) (node (lf 2023641) (lf 104462731952136) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 5033287691) (lf 1080976073842098252) (lf 5033287691) (lf 5033287691)) (node (lf 8120623145) (lf 9150404810258172526636) (lf 8120623145) (lf 8120623145)) (node (lf 1990851) (lf 9003074038853966594068) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 3691241495) (lf 7084360455804573614104) (lf 3691241495) (lf 3691241495)) (node (lf 1026932878448541828) (lf 138554572243056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 8707664936990316838954) (lf 1925227) (lf 1925227)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 7527046288075924013086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 9371954895824997842998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192107241) (lf 878301993096364056))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (node (lf 819754100241744018) (lf 9150395800859894513704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901657) (lf 90169349013516) (lf 8120901657) (lf 8120901657)) (lf 1711436586065756268)) (node (node (lf 13758472331) (lf 1144046257687216240) (lf 13758472331) (lf 13758472331)) (node (lf 172631513251882) (lf 105565196386356) (lf 172631513251882) (lf 172631513251882)) (node (lf 15906676933) (lf 127554758180906) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 84122707067016) (lf 7379562404179991855128) (lf 84122707067016) (lf 84122707067016)) (node (lf 99135754527527676485877828) (lf 8855301945472603127860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930667) (lf 107764890763326) (lf 68727060930667) (lf 68727060930667)) (lf 3228003)) (node (node (lf 7046766631) (lf 6715425577628246376478) (lf 7046766631) (lf 7046766631)) (node (lf 936862535504150670) (lf 8855365002464456196160) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157) (lf 878301993499017246))) (node (node (node (lf 4764803079) (lf 918841538581725238) (lf 4764803079) (lf 4764803079)) (node (lf 12148170917) (lf 8855355982071061905448) (lf 12148170917) (lf 12148170917)) (node (lf 137453719077018) (lf 134149814779916) (lf 137453719077018) (lf 137453719077018)) (lf 140204511772862)) (node (node (lf 14026924169) (lf 8855148807692109463576) (lf 14026924169) (lf 14026924169)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577781927) (lf 1704016) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 157234323775510) (lf 8855355973274968883224) (lf 157234323775510) (lf 157234323775510)) (node (lf 8560262142083443753096) (lf 9298167918430513791028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057627309) (lf 130857453863016) (lf 132507057627309) (lf 132507057627309)) (lf 3252619)) (node (node (lf 1400875) (lf 9150404802561591132190) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 9150512912042392404040) (lf 123709085573325) (lf 123709085573325)) (lf 1135043461982863588) (lf 1008898686447255592))) (node (node (node (lf 10268778631) (lf 1008913531800387648) (lf 10268778631) (lf 10268778631)) (node (lf 105015642841255) (lf 113261241024556) (lf 105015642841255) (lf 105015642841255)) (node (lf 876645) (lf 9002749779680795328532) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 204821) (lf 8264916047727113371672) (lf 204821) (lf 204821)) (node (lf 1581121) (lf 113263388508236) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 8707664933691781955620) (lf 136904835915945) (lf 136904835915945)) (lf 3490125)) (node (node (lf 1400995) (lf 9372062965723380514840) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 7600959378354602573878) (lf 42336231399437) (lf 42336231399437)) (lf 140203773485263) (lf 3408255)) (node (node (lf 59926403964941) (lf 9298059819944828796958) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948553) (lf 9372062994310682837068) (lf 16174948553) (lf 16174948553)) (lf 17114783987) (lf 1008913530458210348)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (node (lf 1369155863667114024) (lf 100066832859176) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 2023575) (lf 104462731952136) (lf 2023575) (lf 2023575)) (lf 1040507)) (node (node (lf 11476770955) (lf 1008919579315667022) (lf 11476770955) (lf 11476770955)) (node (lf 8120705077) (lf 9150485875051465343020) (lf 8120705077) (lf 8120705077)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 10268893319) (lf 8264952076524132401176) (lf 10268893319) (lf 10268893319)) (node (lf 6912794631) (lf 139654889193596) (lf 6912794631) (lf 6912794631)) (node (lf 8255266859) (lf 107763548586026) (lf 8255266859) (lf 8255266859)) (lf 3440987)) (node (node (lf 88859811120682653817520134) (lf 9371720695450234617886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 7600959383852160712768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1085498367919587536) (lf 1008913529116033048))) (node (node (node (lf 10000343173) (lf 900827139937992756) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177395601554) (lf 7379562412976084877352) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 6272631652368769122316) (lf 16711885001) (lf 16711885001)) (lf 16980549869)) (node (node (lf 918828891447050372) (lf 1144050657881211000) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980123821) (lf 123157382692916) (lf 16980123821) (lf 16980123821)) (node (lf 15369543845) (lf 129754318340146) (lf 15369543845) (lf 15369543845)) (lf 3244337)) (node (node (lf 118757524684936) (lf 8855301930079440338968) (lf 118757524684936) (lf 118757524684936)) (node (lf 99135754527527676485861384) (lf 9150485879449511854132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792233005) (lf 8707800059272789360708) (lf 68726792233005) (lf 68726792233005)) (lf 3211625)) (node (node (lf 335881) (lf 7600869293167915466782) (lf 335881) (lf 335881)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (lf 68727597867061) (lf 918841536971112478))) (node (node (node (lf 11208302727) (lf 1008913531129298998) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 9150593959243499175976) (lf 134702322573477) (lf 134702322573477)) (node (lf 138553499295948) (lf 129751902421006) (lf 138553499295948) (lf 138553499295948)) (lf 3162371)) (node (node (lf 13959807116) (lf 6641584554839210524696) (lf 13959807116) (lf 13959807116)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755017) (lf 1900648) (lf 66527500755017) (lf 66527500755017)) (lf 3293509)) (node (node (lf 105014031999119) (lf 8265069170114444247064) (lf 105014031999119) (lf 105014031999119)) (node (lf 5302214667) (lf 9372026952319524274228) (lf 5302214667) (lf 5302214667)) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 129204227498123) (lf 7527136360068471586846) (lf 129204227498123) (lf 129204227498123)) (node (lf 132505178595529) (lf 9371954905720602493000) (lf 132505178595529) (lf 132505178595529)) (lf 1135041812513980596) (lf 1116999921246863400))) (node (node (node (lf 11342520453) (lf 1144019869408149568) (lf 11342520453) (lf 11342520453)) (node (lf 1107989974220161174) (lf 138550008840236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 8707628896098669903892) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (node (lf 565315) (lf 138552156323916) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 104464611000356) (lf 136904835899593) (lf 136904835899593)) (lf 3457359)) (node (node (lf 88253503491431971867082756) (lf 6715371534432717832222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (lf 1080995317913796814) (lf 3539327)) (node (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 186924762071108) (lf 9298276019115222040654) (lf 186924762071108) (lf 186924762071108)) (lf 16577781943) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 13087719478) (lf 155655) (lf 155655)) (node (lf 130303739125901) (lf 9150593953745941037086) (lf 130303739125901) (lf 130303739125901)) (node (lf 974937) (lf 9372063005305799114848) (lf 974937) (lf 974937)) (lf 13872496543863466164312)) (node (node (lf 13490266249) (lf 1080973874818842696) (lf 13490266249) (lf 13490266249)) (node (lf 3691421737) (lf 8855247897879028072492) (lf 3691421737) (lf 3691421737)) (node (lf 1925351) (lf 7674728321559367811092) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 98966046916740) (lf 113259898847256) (lf 98966046916740) (lf 98966046916740)) (node (lf 1613893) (lf 138552290541646) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 134151425392676) (lf 136904835670185) (lf 136904835670185)) (lf 3473749)) (node (node (lf 95119098552453) (lf 8855193846986918133790) (lf 95119098552453) (lf 95119098552453)) (node (lf 12249124497688531337228) (lf 9371864823832450269238) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 62129856946281) (lf 878294296514854936))) (node (node (node (lf 7158066364012550996100) (lf 16107724912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 991321) (lf 81373255860236) (lf 991321) (lf 991321)) (lf 17114816755)) (node (node (lf 11476885643) (lf 1135030262339436640) (lf 11476885643) (lf 11476885643)) (node (lf 8120705049) (lf 8855446056262632734764) (lf 8120705049) (lf 8120705049)) (node (lf 7852564549) (lf 134151425392676) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 12282224791) (lf 7084369463003828371480) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 129753781469226) (lf 16846282987) (lf 16846282987)) (lf 3408225)) (node (node (lf 1035920284480454790) (lf 112160789856286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322785372643846045710) (lf 9371846814931498893376) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 132506990739664) (lf 1135014318682636312))) (node (node (node (lf 13221601413) (lf 1080971125033140276) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 9298023796645367906344) (lf 29140480991253) (lf 29140480991253)) (node (lf 23220666442) (lf 6567806579146423091212) (lf 23220666442) (lf 23220666442)) (lf 1720444884832141422)) (node (node (lf 13892706443) (lf 86871619387416) (lf 13892706443) (lf 13892706443)) (node (lf 16912908460) (lf 105565330604086) (lf 16912908460) (lf 16912908460)) (node (lf 16040927463) (lf 130854635290686) (lf 16040927463) (lf 16040927463)) (lf 3227961)) (node (node (lf 19059081228) (lf 7600959361861928157208) (lf 19059081228) (lf 19059081228)) (node (lf 128107668971721) (lf 9150503893848021368884) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507057873069) (lf 134153572876356) (lf 132507057873069) (lf 132507057873069)) (lf 3195245)) (node (node (lf 128104447402149) (lf 9371756724247253647390) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434569) (lf 9372062987713613070400) (lf 62127843434569) (lf 62127843434569)) (lf 139104933028083) (lf 1134996726899245086))) (node (node (node (lf 7305658333200028598407) (lf 1144014369366499382) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 9298275998224501112872) (lf 134702322458773) (lf 134702322458773)) (node (lf 23623114832) (lf 129752305074196) (lf 23623114832) (lf 23623114832)) (lf 3293443)) (node (node (lf 10403094675) (lf 9150341748868272947224) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833759) (lf 112163608428616) (lf 140200551833759) (lf 140200551833759)) (node (lf 108807751488355205487820840) (lf 7674593222366639472676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457353)) (node (node (lf 855771350710796430) (lf 9150593950447406153752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15772278987) (lf 7527136373262611120182) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 3391869)) (node (node (lf 128654337392778) (lf 9298023791147809767454) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 9372062992111659581512) (lf 123709085556937) (lf 123709085556937)) (lf 8523800691) (lf 11543273516)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 9298239963929923944478) (lf 15906218125) (lf 15906218125)) (node (lf 974871) (lf 9372081028500401651824) (lf 974871) (lf 974871)) (lf 1121531563521933528)) (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 4362526745) (lf 7527091331768779194412) (lf 4362526745) (lf 4362526745)) (node (lf 1990891) (lf 8707800032884510294036) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 3691192343) (lf 138548666662936) (lf 3691192343) (lf 3691192343)) (node (lf 918844288368394372) (lf 138553498501216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408215)) (node (node (lf 8412526040113757855906) (lf 6641602572536254922782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306960662733) (lf 8855446061760190873654) (lf 130306960662733) (lf 130306960662733)) (lf 7584194665) (lf 810737553325326360))) (node (node (node (lf 4630585349) (lf 16644595832) (lf 4630585349) (lf 4630585349)) (node (lf 100617462112403) (lf 139649252048936) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288921) (lf 8707529812508821061644) (lf 6510288921) (lf 6510288921)) (lf 1711436586065756268)) (node (node (lf 5167751181) (lf 1117024659922944112) (lf 5167751181) (lf 5167751181)) (node (lf 172627486720042) (lf 9372026947921477763116) (lf 172627486720042) (lf 172627486720042)) (node (lf 15638241477) (lf 1359910) (lf 15638241477) (lf 15638241477)) (lf 3162411)) (node (node (lf 1677893641) (lf 8264961083723387158552) (lf 1677893641) (lf 1677893641)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 9003074055346641010738) (lf 15772246187) (lf 15772246187)) (lf 3514795)) (node (node (lf 2751782949) (lf 136350046027806) (lf 2751782949) (lf 2751782949)) (node (lf 131405532717199) (lf 9298077853035035983936) (lf 131405532717199) (lf 131405532717199)) (lf 16577880243) (lf 810737553727979550))) (node (node (node (lf 7231862348606289805445) (lf 864791194952532022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7852171301) (lf 9298059825442386935848) (lf 7852171301) (lf 7852171301)) (node (lf 2056395) (lf 97865930522636) (lf 2056395) (lf 2056395)) (lf 14093884496544902529086)) (node (node (lf 927828394254614662) (lf 7379409281792660979736) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 127557308317776) (lf 16577847527) (lf 16577847527)) (lf 3440955)) (node (node (lf 19059081228) (lf 9298059816646293913624) (lf 19059081228) (lf 19059081228)) (node (lf 8560226109437932765320) (lf 9298086853637220974644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823917) (lf 134154378182736) (lf 132507057823917) (lf 132507057823917)) (lf 3482023)) (node (node (lf 127554691580068) (lf 7600878300367170224158) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192781) (lf 9298077857433082495048) (lf 62128917192781) (lf 62128917192781)) (lf 139104933028021) (lf 878301994170105896))) (node (node (node (lf 79791760605869319544422404) (lf 918839888039215168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3691307031) (lf 105564659515436) (lf 3691307031) (lf 3691307031)) (node (lf 15101296848) (lf 6272631656766815633428) (lf 15101296848) (lf 15101296848)) (lf 3211529)) (node (node (lf 1220629) (lf 6715389545532692463640) (lf 1220629) (lf 1220629)) (node (lf 139650863194270) (lf 136352864600136) (lf 139650863194270) (lf 139650863194270)) (node (lf 136905372803303) (lf 8707628904894762926116) (lf 136905372803303) (lf 136905372803303)) (lf 3375437)) (node (node (lf 417827) (lf 9298239960631389061144) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 9150449851752004452406) (lf 1679437) (lf 1679437)) (lf 140203907735783) (lf 3539325)) (node (node (lf 7315234859) (lf 8265042151815214858270) (lf 7315234859) (lf 7315234859)) (node (lf 16174948557) (lf 9371873843126332932172) (lf 16174948557) (lf 16174948557)) (lf 17114800375) (lf 819749701120606252)))) (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (node (lf 7583834157) (lf 9372080983420424912926) (lf 7583834157) (lf 7583834157)) (node (lf 1777815) (lf 1114120) (lf 1777815) (lf 1777815)) (lf 8523849851)) (node (node (lf 5033517067) (lf 1117004870861127756) (lf 5033517067) (lf 5033517067)) (node (lf 8120623129) (lf 9371765739143089799212) (lf 8120623129) (lf 8120623129)) (node (lf 1990819) (lf 129752305074196) (lf 1990819) (lf 1990819)) (lf 3440927)) (node (node (lf 3691175943) (lf 7379508360984463310872) (lf 3691175943) (lf 3691175943)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9002812842170206535722) (lf 7315742795) (lf 7315742795)) (lf 3539287)) (node (node (lf 10846928731713944436742) (lf 8264916051025648255006) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707800064226900869260) (lf 9298276005921082507318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192107217) (lf 878307490654584856))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (node (lf 1089971177462849698) (lf 8264961092519480180776) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 15101272265) (lf 93467883945996) (lf 15101272265) (lf 15101272265)) (lf 208915598835820)) (node (node (lf 11610988677) (lf 1144046259834699888) (lf 11610988677) (lf 11610988677)) (node (lf 1414197357364789290) (lf 109963242962996) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 15906676901) (lf 129753781469226) (lf 15906676901) (lf 15906676901)) (lf 3326251)) (node (node (lf 972861642219094152) (lf 7527136356769936703512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99135164195684672269221896) (lf 9150449850652492824628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930637) (lf 130854635290686) (lf 68727060930637) (lf 68727060930637)) (lf 3309923)) (node (node (lf 7046766631) (lf 7084360459103108497438) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074416656526) (lf 9150512907644345892928) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727597867123) (lf 864780749256523806))) (node (node (node (lf 2617368583) (lf 1008906378532012067) (lf 2617368583) (lf 2617368583)) (node (lf 12148170901) (lf 9150503887250951602216) (lf 12148170901) (lf 12148170901)) (node (lf 15101305037) (lf 93468018163726) (lf 15101305037) (lf 15101305037)) (lf 140204511707326)) (node (node (lf 14026907785) (lf 9150296712871999160344) (lf 14026907785) (lf 14026907785)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 15503777959) (lf 129757942218856) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 157234323775502) (lf 9150503878454858579992) (lf 157234323775502) (lf 157234323775502)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 134155988795496) (lf 139104127590605) (lf 139104127590605)) (lf 3375481)) (node (node (lf 3020251147) (lf 9297978755151535980574) (lf 3020251147) (lf 3020251147)) (node (lf 132505178595533) (lf 9298086864632337252424) (lf 132505178595533) (lf 132505178595533)) (lf 9298276040563618513076) (lf 1008898681950724136))) (node (node (node (lf 11342520455) (lf 1080971125838446656) (lf 11342520455) (lf 11342520455)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 876647) (lf 90169885884436) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 3556974613) (lf 8855211858086892765208) (lf 3556974613) (lf 3556974613)) (node (lf 532543) (lf 123158993305676) (lf 532543) (lf 532543)) (node (lf 136905372803301) (lf 9002812838871671652388) (lf 136905372803301) (lf 136905372803301)) (lf 3359055)) (node (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 8265042165009354391606) (lf 59928551710733) (lf 59928551710733)) (lf 140203773452495) (lf 3441023)) (node (node (lf 3020201997) (lf 9371846796239801221150) (lf 3020201997) (lf 3020201997)) (node (lf 16175079633) (lf 9372081008709192351820) (lf 16175079633) (lf 16175079633)) (lf 16577880247) (lf 1080971124496269356)))) (node (node (node (node (lf 1335435) (lf 15033983072) (lf 1335435) (lf 1335435)) (node (lf 167133283975208) (lf 105564391079976) (lf 167133283975208) (lf 167133283975208)) (node (lf 135254427353238) (lf 7674728314962298044424) (lf 135254427353238) (lf 135254427353238)) (lf 1007731)) (node (node (lf 13624254603) (lf 1080987063388209187) (lf 13624254603) (lf 13624254603)) (node (lf 8120606761) (lf 7600977387255553949740) (lf 8120606761) (lf 8120606761)) (node (lf 7047258181) (lf 93469494558756) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 12282175639) (lf 8855247886883911794712) (lf 12282175639) (lf 12282175639)) (node (lf 13893181639) (lf 7084369478396991160372) (lf 13893181639) (lf 13893181639)) (node (lf 7181262891) (lf 114360618450986) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 100616656707719) (lf 98966650126366) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (lf 132507124990184) (lf 1080947480969109528))) (node (node (node (lf 11074084997) (lf 1008905279020367907) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 7600923341861002149928) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 6567779557548658819084) (lf 14564270233) (lf 14564270233)) (lf 16980549853)) (node (node (lf 1171471) (lf 1144052852273938467) (lf 1171471) (lf 1171471)) (node (lf 16980025517) (lf 131953475846196) (lf 16980025517) (lf 16980025517)) (node (lf 9003074085041038983332) (lf 134152364916786) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162419)) (node (node (lf 118757524668552) (lf 9150449835259330035736) (lf 118757524668552) (lf 118757524668552)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016824881924623630630956) (lf 9002947964452679057476) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3228009)) (node (node (lf 860201) (lf 8264952079822667284510) (lf 860201) (lf 860201)) (node (lf 44535523156041) (lf 9150666030031676768320) (lf 44535523156041) (lf 44535523156041)) (lf 8121131061) (lf 1008895937332641822))) (node (node (node (lf 11208351879) (lf 1116999922186387510) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 9298167911833444024360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 13959807112) (lf 7379454317788934766616) (lf 13959807112) (lf 13959807112)) (node (lf 69823216672799) (lf 131954281152576) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642313) (lf 130857722298476) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 87421510402190) (lf 9150512885654113337368) (lf 87421510402190) (lf 87421510402190)) (node (lf 99740291179273090748661770) (lf 9298276004821570879540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 94569476931722) (lf 7600923336363444011038) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448521) (lf 9150666034429723279432) (lf 14027448521) (lf 14027448521)) (lf 1135043461982748852) (lf 1135014319756378152))) (node (node (node (lf 13490004101) (lf 1144021520621748288) (lf 13490004101) (lf 13490004101)) (node (lf 1107986125593821334) (lf 139649520484396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 9002776801278559600660) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 99516071190661) (lf 100065759117336) (lf 99516071190661) (lf 99516071190661)) (node (lf 614467) (lf 139651667968076) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 107763145932836) (lf 136904835899561) (lf 136904835899561)) (lf 3490127)) (node (node (lf 88255274414894044227608610) (lf 7084306415907579953182) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 59928551661581) (lf 7600977392753112088630) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788374734) (lf 107212987195422)) (node (node (lf 11611234469) (lf 9371864810638310735902) (lf 11611234469) (lf 11611234469)) (node (lf 186922882859028) (lf 9372081009808703979598) (lf 186922882859028) (lf 186922882859028)) (lf 9372063017957968363702) (lf 12080930868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 9298167906335885885470) (lf 11611185293) (lf 11611185293)) (node (lf 729111) (lf 9372081019704308629600) (lf 729111) (lf 729111)) (lf 1121531563521933528)) (node (node (lf 110512261243017) (lf 1117002669690388552) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691421721) (lf 9150395803058917769260) (lf 3691421721) (lf 3691421721)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 98966248267908) (lf 123155503644696) (lf 98966248267908) (lf 98966248267908)) (node (lf 5167980613) (lf 139651802185806) (lf 5167980613) (lf 5167980613)) (node (lf 9150666052579048063176) (lf 93469628776486) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490133)) (node (node (lf 125905692598437) (lf 9297915704756752678942) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323595) (lf 8265069186607118663734) (lf 130306155323595) (lf 130306155323595)) (lf 7584211053) (lf 10939990040))) (node (node (node (lf 872488965) (lf 16643981347) (lf 872488965) (lf 872488965)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (node (lf 729113) (lf 6051198665889813790732) (lf 729113) (lf 729113)) (lf 17114816747)) (node (node (lf 13624500363) (lf 1135030259721961539) (lf 13624500363) (lf 13624500363)) (node (lf 8120508441) (lf 9150593961442522431532) (lf 8120508441) (lf 8120508441)) (node (lf 6778560549) (lf 1343524) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 12282159239) (lf 7379517368183718068248) (lf 12282159239) (lf 12282159239)) (node (lf 44535120453701) (lf 9150404814656219037748) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 134151828045866) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 8486322021408760414342) (lf 113260301500446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920481182758551566) (lf 7600977398250670227520) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7852679219) (lf 1144021517937393688))) (node (node (node (lf 11074183301) (lf 1116999922052169780) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 9371810772940340330536) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 8707628891700623392780) (lf 1810635) (lf 1810635)) (lf 1720444884832141374)) (node (node (lf 10671480967) (lf 6641539518842936737816) (lf 10671480967) (lf 10671480967)) (node (lf 138551351476396) (lf 109963377180726) (lf 138551351476396) (lf 138551351476396)) (node (lf 16577798375) (lf 1556542) (lf 16577798375) (lf 16577798375)) (lf 3277113)) (node (node (lf 19059081228) (lf 8265042148516679974936) (lf 19059081228) (lf 19059081228)) (node (lf 128107132035209) (lf 9298077846437966217268) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 8707908152260916215888) (lf 139104127639757) (lf 139104127639757)) (lf 3342701)) (node (node (lf 128104447402121) (lf 7084369466302363254814) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 9372081002112122585152) (lf 62128917192783) (lf 62128917192783)) (lf 136905641320629) (lf 1135014319085289502))) (node (node (node (lf 1122313) (lf 1144021519950659638) (lf 1122313) (lf 1122313)) (node (lf 1098977826827436180) (lf 9372080988917983051816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709823844560) (lf 130851816718356) (lf 123709823844560) (lf 123709823844560)) (lf 3350935)) (node (node (lf 12013707411) (lf 9297915701458217795608) (lf 12013707411) (lf 12013707411)) (node (lf 105565935550622) (lf 113263120072776) (lf 105565935550622) (lf 105565935550622)) (node (lf 108807456308923179341512744) (lf 91270471270436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490121)) (node (node (lf 303139) (lf 9298167903037351002136) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 7600923349557583544374) (lf 13893197963) (lf 13893197963)) (lf 69826572574799) (lf 3416479)) (node (node (lf 1417261) (lf 9371810767442782191646) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 9372081006510169096264) (lf 14027432137) (lf 14027432137)) (lf 8523800679) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 13691543628) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 9372026940224896368670) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1540295949652901910) (lf 9372081032898448162936) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 136905708339416)) (node (node (lf 5033271307) (lf 927853686511222860) (lf 5033271307) (lf 5033271307)) (node (lf 8120705079) (lf 7600878308063751618604) (lf 8120705079) (lf 8120705079)) (node (lf 1925315) (lf 9002947938064399990804) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 2080563219) (lf 139648178307096) (lf 2080563219) (lf 2080563219)) (node (lf 8412634141899923931268) (lf 139653010145376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 6715389548831227346974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629901) (lf 9150593966940080570422) (lf 130306960629901) (lf 130306960629901)) (lf 7584161873) (lf 878300893584719896))) (node (node (node (lf 1409392645) (lf 16912769148) (lf 1409392645) (lf 1409392645)) (node (lf 133602945179827) (lf 6715425583125804515368) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901705) (lf 9002677717688710758412) (lf 8120901705) (lf 8120901705)) (lf 208915598884980)) (node (node (lf 9887797121270128132100) (lf 1117024662070427760) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 172631513350194) (lf 9372062976718496792620) (lf 172631513350194) (lf 172631513350194)) (node (lf 15638241445) (lf 97867943788586) (lf 15638241445) (lf 15638241445)) (lf 3195179)) (node (node (lf 10330573011789929414664) (lf 9150404799263056248856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535120437257) (lf 7600923348458071916596) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 129754318340146) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297)) (node (node (lf 2751782949) (lf 138549069316126) (lf 2751782949) (lf 2751782949)) (node (lf 131405532684431) (lf 9371864829330008408128) (lf 131405532684431) (lf 131405532684431)) (lf 16846315699) (lf 878300893987373086))) (node (node (node (lf 1006706695) (lf 878307492667850806) (lf 1006706695) (lf 1006706695)) (node (lf 7852171285) (lf 9371846801737359360040) (lf 7852171285) (lf 7852171285)) (node (lf 1663131) (lf 8707800028486463782924) (lf 1663131) (lf 1663131)) (lf 140204578824383)) (node (node (lf 9597722761) (lf 7526983234382605828120) (lf 9597722761) (lf 9597722761)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 16040911047) (lf 130855843250256) (lf 16040911047) (lf 16040911047)) (lf 3506491)) (node (node (lf 1302559) (lf 9371846792941266337816) (lf 1302559) (lf 1302559)) (node (lf 8560262138234951729288) (lf 8855446060660679245876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091597) (lf 9003074085033454960744) (lf 139104396091597) (lf 139104396091597)) (lf 3506545)) (node (node (lf 127554691580040) (lf 8264961087021922041886) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192777) (lf 9371864833728054919240) (lf 62128917192777) (lf 62128917192777)) (lf 136905641205941) (lf 878307491728326696))) (node (node (node (lf 9740205152083657170950) (lf 918841539252813888) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7986405415) (lf 109962706092076) (lf 7986405415) (lf 7986405415)) (node (lf 15101264080) (lf 6567779561946705330196) (lf 15101264080) (lf 15101264080)) (lf 3293449)) (node (node (lf 172051) (lf 7379472332187444281368) (lf 172051) (lf 172051)) (node (lf 1144019871287656606) (lf 138551887888456) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 132506789404841) (lf 9002776810074652622884) (lf 132506789404841) (lf 132506789404841)) (lf 3391821)) (node (node (lf 1351843) (lf 9372026936926361485336) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 9298023804341949300790) (lf 44535388921869) (lf 44535388921869)) (lf 132507192058063) (lf 3359103)) (node (node (lf 24741897609229) (lf 8855337962174994251806) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 9298239989218691383372) (lf 132506252353737) (lf 132506252353737)) (lf 16712130791) (lf 878301994438541356)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (node (lf 7583834153) (lf 94569274638376) (lf 7583834153) (lf 7583834153)) (node (lf 2023623) (lf 90169080578056) (lf 2023623) (lf 2023623)) (lf 8389615723)) (node (node (lf 9597722763) (lf 1135019269370642508) (lf 9597722763) (lf 9597722763)) (node (lf 4362510377) (lf 7527172396562072010796) (lf 4362510377) (lf 4362510377)) (node (lf 8929278100447367282850) (lf 130851816718356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 10268893331) (lf 7527082313574408159256) (lf 10268893331) (lf 10268893331)) (node (lf 5302198343) (lf 138555109113976) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 97867943788586) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 10847144912192706764834) (lf 8855211861385427648542) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8707854109071898132620) (lf 9372080996614564446262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192074449) (lf 900827138058944536))) (node (node (node (lf 4630814725) (lf 878301994975412276) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 9297978760649094119464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 129751768203276) (lf 16711950553) (lf 16711950553)) (lf 16980599029)) (node (node (lf 13758472325) (lf 1135043456478969976) (lf 13758472325) (lf 13758472325)) (node (lf 12953493677) (lf 112162266251316) (lf 12953493677) (lf 12953493677)) (node (lf 16443547845) (lf 134151828045866) (lf 16443547845) (lf 16443547845)) (lf 3178801)) (node (node (lf 118757524684948) (lf 7600923333064909127704) (lf 118757524684948) (lf 118757524684948)) (node (lf 99135754527523827993837576) (lf 9298023803242437673012) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68727060930605) (lf 134153170223166) (lf 68727060930605) (lf 68727060930605)) (lf 3342691)) (node (node (lf 335909) (lf 7379508364282998194206) (lf 335909) (lf 335909)) (node (lf 1071971074416623758) (lf 9298086860234290741312) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8389566579) (lf 878307491057238046))) (node (node (node (lf 4764852231) (lf 1008906383028650038) (lf 4764852231) (lf 4764852231)) (node (lf 16443154611) (lf 9298077839840896450600) (lf 16443154611) (lf 16443154611)) (node (lf 16980386013) (lf 1163278) (lf 16980386013) (lf 16980386013)) (lf 140204243271870)) (node (node (lf 9530605704) (lf 9297870665461944008728) (lf 9530605704) (lf 9530605704)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 130857453863016) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 1288063580368977934) (lf 9298077831044803428376) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 5302231115) (lf 9150666023434607001652) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 134156257230956) (lf 139104127393965) (lf 139104127393965)) (lf 3408249)) (node (node (lf 7181017131) (lf 9371765731446508404766) (lf 7181017131) (lf 7181017131)) (node (lf 14027448525) (lf 9371873840927309676616) (lf 14027448525) (lf 14027448525)) (lf 1135043461982863540) (lf 1008913530189774888))) (node (node (node (lf 92919001325703) (lf 1135012670153392192) (lf 92919001325703) (lf 92919001325703)) (node (lf 855784546461073558) (lf 131952938975276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942183) (lf 91269397528596) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 172037) (lf 9150359763266782461976) (lf 172037) (lf 172037)) (node (lf 1581246) (lf 131955086458956) (lf 1581246) (lf 1581246)) (node (lf 132506789388489) (lf 97867541135396) (lf 132506789388489) (lf 132506789388489)) (lf 3408207)) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 9150485880549023481910) (lf 59928820162629) (lf 59928820162629)) (lf 9372026984762366017742) (lf 3473791)) (node (node (lf 7315234853) (lf 8855355976573503766558) (lf 7315234853) (lf 7315234853)) (node (lf 8855446076609906966728) (lf 9150666037728258162766) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114783975) (lf 1116999921515298860)))) (node (node (node (node (lf 1597579) (lf 16107044899) (lf 1597579) (lf 1597579)) (node (lf 167133284139052) (lf 109962437656616) (lf 167133284139052) (lf 167133284139052)) (node (lf 1777753) (lf 107761266884616) (lf 1777753) (lf 1777753)) (lf 17114833147)) (node (node (lf 10403045515) (lf 1080987068958376032) (lf 10403045515) (lf 10403045515)) (node (lf 8120606745) (lf 8855355984270085161004) (lf 8120606745) (lf 8120606745)) (node (lf 7852630117) (lf 97867541135396) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 10671546515) (lf 9150395792063801491480) (lf 10671546515) (lf 10671546515)) (node (lf 15503843527) (lf 7379517383576880857140) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 9003056036550084984874) (lf 16040960235) (lf 16040960235)) (lf 3539291)) (node (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139599) (lf 8855337980866691924032) (lf 44535523139599) (lf 44535523139599)) (lf 1085498367919587536) (lf 1080947480969371672))) (node (node (node (lf 13221568645) (lf 1008905283517022260) (lf 13221568645) (lf 13221568645)) (node (lf 3557187621) (lf 8265006128515753967656) (lf 3557187621) (lf 3557187621)) (node (lf 16711884953) (lf 8707601870102859120652) (lf 16711884953) (lf 16711884953)) (lf 16980484317)) (node (node (lf 43432789794823) (lf 1144052852273938499) (lf 43432789794823) (lf 43432789794823)) (node (lf 12886376620) (lf 136351522422836) (lf 12886376620) (lf 12886376620)) (node (lf 7047274567) (lf 1458226) (lf 7047274567) (lf 7047274567)) (lf 3227955)) (node (node (lf 10671579283) (lf 9298023787849274884120) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035269) (lf 9371846808334429126708) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 8707908145663846449220) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309929)) (node (node (lf 7046766601) (lf 8855247890182446678046) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412365) (lf 9298239982621621616704) (lf 53331750412365) (lf 53331750412365)) (lf 8389566565) (lf 1008913529518686238))) (node (node (node (lf 13355835527) (lf 1135007172595253302) (lf 13355835527) (lf 13355835527)) (node (lf 12148056213) (lf 9371954888128416448552) (lf 12148056213) (lf 12148056213)) (node (lf 193520556769360) (lf 93468420816916) (lf 193520556769360) (lf 193520556769360)) (lf 3195139)) (node (node (lf 13959790728) (lf 7527028270378879615000) (lf 13959790728) (lf 13959790728)) (node (lf 106115691372703) (lf 136352327729216) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642281) (lf 1933420) (lf 66528037642281) (lf 66528037642281)) (lf 3375433)) (node (node (lf 104464276209814) (lf 9298086838244058185752) (lf 104464276209814) (lf 104464276209814)) (node (lf 13893214411) (lf 9372062981116543303732) (lf 13893214411) (lf 13893214411)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 128654404575394) (lf 8265006123018195828766) (lf 128654404575394) (lf 128654404575394)) (node (lf 132506252353743) (lf 9298239987019668127816) (lf 132506252353743) (lf 132506252353743)) (lf 2023543) (lf 1144021519011135528))) (node (node (node (lf 92919001325701) (lf 918844288233209928) (lf 92919001325701) (lf 92919001325701)) (node (lf 1107989974220062870) (lf 7379508371979579588652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990885) (lf 93468420816916) (lf 1990885) (lf 1990885)) (lf 3211535)) (node (node (lf 810731505810817156) (lf 105563317338136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1614019) (lf 123159127523406) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 9003074047650059616292) (lf 136905372803273) (lf 136905372803273)) (lf 3375445)) (node (node (lf 88255274378863047984037892) (lf 7379454321087469649950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531386436) (lf 8265060179407863906358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1144046262788341966) (lf 136352529055779)) (node (node (lf 95119232770189) (lf 9150512888952648220702) (lf 95119232770189) (lf 95119232770189)) (node (lf 186924762071060) (lf 9150666047623862812768) (lf 186924762071060) (lf 186924762071060)) (lf 2039929) (lf 12080144436))))))
set_option maxRecDepth 524288 in
private def p27126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b43034ec988b21902763c5ed0ca53b1607681489d8704640ae813b026e030c07d8eaa9d8303cc0a44ebf8c360b6c6b64ebd81e63aca75dc5bb1d4d3ae61af84529d271854749427981f216f46f8427784ee106c13c4eb78d1a1cb43b547018c2a178421285b90e0135b66b681529d6b17e474c4eb38b720ffa758c4330b72394a721c44b1c853abe0418d848e030ffc38087070ece1cb43ab87730ed6181432285850c593ab627587569d5701e403980249d5317846ff4ea7885637a2752c7670d953a8e18383fa8e171dc4385840e9d4317cc2fb84969d3f0fbc21a84669d3b1ddc37dc74d0df53a6e2a783ed072d3a6630f86529ce70b747394e978856118a74ac5e30c360b64749c6471d2338d42314e8f87ea11b2746c225055d117e21483cf08bd35e60658d78876f0f8c1db4e8b8be2182a717c6151c5d3a2622a83e908cd3a1e27a8e83092d3a1607881489d07150c31186409c7f12bc0c64dd18c2a0b6c0a48dd11c7d3a066e8876e9cff0b7c0bf805902c505fe16f8e4502fe04fc0124e738c2a39cc04e4e7d844609ea72bce5702a539ee716810b0e5f1cbc0a9869b8daa1a6a73cc45507d611a273bc0830a1539d62f785eb092d39ce09e8e2e8ecb1d9c3b286309ce30b8c0af8e4788a2194a348ce470d2139be3138625092d39b602080ff1cd7006c05d4e698c4a16c2733c0cb07653996054814a9cc7052c730c0a901ad1cae396872a9b8f147c2c98dc69cbf039c11946839bbe1a0a72ec10b1cb7374c0a94e598216386a6f3c4f51bcd395e20384629cab171c2e784969c9b17b42e285cb0c3e3932729c0f31be1394625585da9c9f18643174e4d8ca2392e2b5856d092d392621f81369c8f1dc43914e4585be390e092815e9c83118c39187711c7f1a443b78df49c7b10fc6f24e3b8282030c0ae4e39887613fc3074e379bf21c0271ac7231c671dc43b74e318bd20b4c3234e2f8bd20b743234df785aa37da716c42d08c538ae6eb8dff0eca10143b38e298e4a118a713c6191c4b044c11282d71c470abc36587670d26054a710c5e905a637fa70fc31d06a138763b387649c370b340a94e198ed2385e38183fe9c2b1c946b14e138e0e1cb43b5862e9c230cec707c7011c1b1d9c3704e0b8c5e382637e8d629c0f10fc6f647038eb61c0a702c2c30b9a0afa701c4211c030ffc6c18d629bff18546fecdd70c8e37ee3b28df98ece1dca6fbc6151bae1d943b386930ee637d66bd81529be710dc6ee4df187fe37be381875b0d1205226f6c119026d37ae26286509bd318bc23186fd8dfa1d926f3c5ed09da125c313856b0ca1379608e81369bc717142e584968d331cb434c4de19afa05226efc7670d0d377622b846a9bb71cac396875c9bb304742fc827a9baf18543174dd59aca374e0a486911ba31dc4342417f8282057a01bc03702fd135604d8d9889a71354269841c9b9f17e43294dcd891a124407482389b97010405d4dc9895214226e3c4a90ab9078e0b9809b0402078a102c523013608140f14db5899636d22b0c63b096215826e2c0a508a5370e21d841c9b8303cc4744dbf8a46077a6dec17501ce09746ce4dbb812207626dcc5f10db710ec282860c871f1c8436d438987120e3c2294d9b8d3e366c10d4db78956142a308c0490209182630484130c211cf63a9873c9b6b01740d4465b8cb6001a32fc65f000d36ce0b7804704be064a35ec75f0d7936c635f87530d610c4e17f83129b5f018c20e4dad898a142a6d5c4c50a11367e0b78043040e062a32ec51702d6197233ac05d0349087e10f86751b371d8435c465d811a0df432e4747802a041239bc16f1b35197629f87430cba367a333c6670e8d1a9e3af86a68d5305bc02584bb0321150624f837d0b821502331c7430a7d133e33186a8875f1ad423c86670e6d017e180805f075e133c1914da98436369e353875f0d6d3696093827e8d5f1d843574da38d7a1d7c3614da186a619ca356c2ff009612ec187439b85fe012c25d831086a71d7c356400582da06d41358353000a08aa1cac39b088e0e5233cc7210cf11b663a986d89b3f1ab40ec46a182de012c25d818e8a5b1d4c35040a78a5a029c0f14d9d8b5608e26cdc4b90b5608e400681928e67198c39984789b3314a40f045638d5a1d7c3a1455f8abe11f42b14d9782d601540cc4d958ee21a4234ac40f0d2a1d6c3874d919b220cc46a24d599ab235526a3c3cb09ba351a6accd570b0a35626c9c1cf039612bc2834d918c06308a6c7c4970ade1572372c74d0dc9144621a83f108d1143e288847b0a1d363621b846a9b1714a42bd4d898a4a15da293c14100490d4e260819a869b0d4c208834c8a4b149c29284529b0f10f409c4d85887a04ea6c1c72509d71d9c38044e989d611c42744d81828e35fe381875b0d1135f634386fd8ece1c921c0c357070119a633486fc9af710343234d79863a0d7c1e883b29aef0f9422a84669aeb0d7c1c84d738b5e08e22bfc52903c915f62bf84850af935c62fc82ec9adf10fc09d4d6d8c8e04f634c872d0ef104ce09e8415026535ae05281e29ad3145c29e4d678956141a2a3c5470aaa125a6b2c2d10139358e21084629ac3358c6b08b6d050e2cd26b1c93d125e0a0c48f4d6185320a34593409d8226054a04cc099013a114a6afc49108fa011c0c94d5d81ce08da6adc16702fd) (q (ReplayFast.packedGroup 6 0x106c0af40f581ea17041ff4f838bf20b9432c4f7f8bc23dfa7c0c62308a53dfe2b386449efb105c3074f7b8bea08bc2d84f79888619127bbcd951dbd3dd620786e506713dce30a8f718bc219127b7c351069a0c5418286e909d60fea7b6c01b01fd3dae2558d67090e174a7b4c33b1c1f383c1fd4f4382423d0a6ccc0a11b313d9e1fc86049ecb186c1d6c5e10c8d0dae29283ad06d53d8e18e83b29ec317847494f5f807e0c327aec4090c093d6e04b80ba9eb310dc2374745824e1d12233c43708cd3d5e2dc8d631eab360c1fd4f5388c63d463918d9502a13d3e18383fd06fe3d3637887049e9716f477b4f0d87fa13ac39284608e9f0c1c78683fc8cd30e8c2c886690e9d38361998e0d06fd3d262f08f478c2a191a7a2c70d0eea19327a1c22d01d517761af83b08baf177423f85d69adb186c16b8d6c9dfb16e477bc4611b060ffa74ac11f01d53a1e38586fe9cff13440d447198cca1c62300c6010e1d36fe2c283a29b4b06746d24d8f9b1e18126ddc04b0976064a6c7c40906651dc62b887678c3e19423b0c35707450c3e024830e8ea71d4c057475f86be0eca1c3c38708a51d6e2b383a28eb312b41854753800e19da3a6c31d06911d262d985310c591d1609080248e830f0429a837f07461bd4376473589da3a1a398c51f1b1d1cb621f8f0e8e433bdc77e417f824a05fa38fc1251cfd19762158e94894f07cc32e4037894e00da36ac1731b7d05a60b48dba832b05a40ca422b82da08aa0ccc1690331065e0b4819683b305ac0ec430985f60c220bec16702f906060b3818082f7059c0bd46d18daa1b4238ac72d0e291bae39686ea8d1b1cb434646e78e5a1b9a003c753000d1b163a986c48cbf1d8432f46d78ec21b5a34fc7610d3d1c763b087448de31d34378470d8eb61c3238dc75b0eb11c463b387108ddf1d9c37747138ee21c4a364c7710d911b4e36987408dbb1b4c36e466f8e4219ba363c7490d8d11e63af847886bb1d7c1ae465b8ebe196a33ec75f0cf911e639884788e331cd423c44458e3e111238bc71b08891c5638e84448e271c5c22247118e321112207c711081d1c3e38a840e8e1b1c3c20746eb8e26103a374c70d081d0d76374835c8cc31bac1ae40078cc2001a7a0c5e11d7d066e0b4819a9e7f10b42304f3d83be12340ee801b04713c0e08c815e9cbf10fc7814135887a04d26dac1751cbd36760b88db48ceb05c433a44d582e6135239bc1751b39096e12d87369ae705d46b9457f82e615fa0c9c16f032506460b7819086170bfc185431185fe0c426b5c1731ad506360b7818c831f05bc0c7418b82de062a0d3c171034d06a60b881a883bb05cc0ee41a582e206920d1c171034506860b881a086d70c0c1b5430d85fe0c32187c2ff061d0c8e180832283cb05cc0f241df82e6077a0f0c17303c108e60ba8238847705d411d423782ea08da119c175046508d60ba82349abb05d46ae4f3b823a35ba763c61f1d8d3ce61708eb49cd317cc734420582e60812053c173014d35de21a8d769d97182c3048ecb0bd63a1a72ac6270c4a15b46f38e550c113cde2af853519bd3cd61ab837e9e670d7c1cb4f3188763cbe27f86069bd717dc6f54f2d8c3e3be2795cea50d253c562e08f149e53170477446f38e5a1bca793c7070ed53c962d986089c1b38343774f23823a04e278ac62f01f23862787c5ed0c16183c2e38de69e1b383c19940c38186031c0124ebd88663af2777c6191d4d38fe3ab86048fd7042c0a945a98b521fac5368a170542085c47a4e0587863bb22d4c7eb14da16a421f8a17042e0a8c555468782de38fa2d4c5a90d0e17b470245a994da285c7868eef1e46107c21b85a91e1d3c365368a171e2a3c8c21f84391e193c8e78a8ddd14e93c8607681369e2b29b43f58a171e2a085c55646238c46188424b47eb94da285c34387eb087e0a8447446e38eb61b8a78fc0f3029235fc1fe4f0f854223ca2d4c2a10b5223e23f5ca6d0d0e3c3c50b861f0bda194414b860b0b9a17142e587e90fd6392a702ce050c153c5e2a48f169e1f285c53686871e3e3c3c53a4f1f85160a5c21085a9152a3c2c5444ef59dea0cca78ec0f31bc13c6e0a4868f8daa1a3a78cc4571d1d3c5e2a18496826b046404181349d3f115c74f4f15884216a2789c263026d3c462e485d11c951a1e50b868714d93c3e22b8ef09e1b0a8c553476f8ee21dbc3234687854629e22d4c61b059e118c39187250ee21d9c364876f0d0e0abc1588e310c8e19240a4814b052e05b407085a90a3202340ec8db104551afe3a986be9e1717c4784c5cd0c1537e630d82d90bd2191a365cdf90d953c1e30d8f0585b639067208407080a35b2781c5f10c1d3c0630d82d91d193bfe2e686089dfb15c432886550bf20b9a77dc42b0c360b6c7204e67863a0f747334ef985ca373a77bc5710196194420b83b69deb1bd436f4ef3816e0092778c3f508cd3bbe15182a111ed3bb618b83389dd710fc3054ee981f237c2773c5ed0c153b9618383329dc703e40a44665800e1c843324d9982e63662770cd6514d53b7e16e809c9dbb10f404180df01ba025c05d804500820d2c76dc41902691c1e39687069db3143c66d46f58ee21bd276bc4571dab10e42354ed38c0e39a46f34ed1884a03e42de83fe8e971d343a54ecf882a106c3054ecd88b2153c3204ecb8bde) (ReplayFast.packedGroup 6 0x1192879c5e908423a4a357c6af043119d62688674a1e310fc3074d5b8056356a018c0311ab543be1a086ac843b146410e86af8d5e0762876c055098243ae10e8da703311b7623884750a7d19c636e8670a1d302340ec409d8c320b5c04e86931bbe3a9470e814b0562439e0f98632a1cb10e473c50e3887204da13ac41b0ca2194c2688275035143862d5823682b7056c17b50df8a3e156286ecc6b0496329a2b7c56f063e0ec27c0c4591f010d0e1a184ad007e0c421c2c4230709436e25484b10c0d436621490d78786118286ac0e5013e0092869c42908c1100e201840b0e5f1cbc23050d19bf22b2a7cdc12505be058a1d1c3c70ace43443228405081211847cd83a2a1a31ddc3bc86fb0e560e8c20184609f1b159c3ad85e91f19433e21483cf0edd337627e860c99af33742c68cd683ff07fc02180baa19b007c00880ba9107228426e88829137226c8668885079a21fa866c3cf0792224a44dc89f11060f1444d4ef788423bda7d8c4211f61432e021818aa19314a40f150c79f620542862cd7d0295430e0b7817319e1430679c8ab0a17f3ce415c8ab099ff33bc0f68cfea17b31040fc8cfea177310c0fc8d008a4f149c15d861f0caa42d466390b9855632e285bc23f194d35ae6b58452a16b14a40ef5015a02a3a12859c9c1044a274a858cb51044a2e3a67accf503da07a467950af8036041267acd1303ee33a2637d0af19ea093c63750af849a092c64045279e720ae42938cbea15b032c2bd50ab896a0632854c0410209429e056814c9f6f13447db4d799af21182852c07b01bd428e17180c2a14316941d5859ca13f1224247857a9eef3ddc231509d88860e8a2d7ce330c89149e11a85af0b5a194a061c11f0186048e08f816302c2048c293509b9d42195a105c043041535e622f83cd078e24546bc8916a1330f1c3b74d799af2246284bc11305ba42568048152a127186c3b7438b81ba035c1c583f3008901360268024a123105420c834ea11f0e442268ecca11b402404e4ceb83ee33aa845c48d0bb10d36042834ca11317a4749411f827e047c0af508787e6037a74ac13f1d29421600d81e09e9f109413c475b87960d5c18b875a9b7f0f2c1ab8dbf1e9d41be22a906ea1072e542e08b26a1033c0475287731bf13e161f0846c88d73e14235907f88261054738507d886a0fc41a84f85889611241718f8520f70b8c32950798aca1942821c455208541de21a83f108dd41d62dc8ce29eeb0c5c7ba507381e631aa838c5310c6141be1f5846ca0db14d430c8630a0d710d41f7846e8e1f0c1c66546d18da21c3a743c3171d0d1576246855c870b0c1c1c250698b763bba833c7150ed5384e2dc8e1307fd419621385c101ea1c0c3b48e4ea0c714ec318434d8a060fcc1a64c4983d207d46245061890e176282fc04720bb12e40c9505b85b20b6c4cf4f458ace0c5c7a243459c6a118219ec345067a1072264c4c9098e107282cc3cb1c21251e21084270846251a82bc5e90edf1dbc230420b896a082c0c9505581960572829c30707f941467938dd6a09f1cac230504d8bc2178c5c9504b80160782824c7690c65411e1838ff4a08b0f7c236504387d211b2820cb270b722ca2699c3f91a6540fe1988cca8d5f1abc35c503d9bc23a5a81dc11d1b0940e680783488ac714fc2b181d89aeb153c6ba4dfd8c2a0b6c6fe50379d7a18542dc8e128edf1dbc391503589da1822819c68d0d9d360e6c18ed09c2b377c70a410788b2153c1c84103820e00340815031887613fc1a44e558bda194c72a8656a05f132c0d4502d9bc2358a815c3ed01b140a67278e1d0d253afe2f0810b1d7d409e21b8e8aa04b1c4c342502388463d3a810c0f305ba397280fc7330cc140766e98f94a037185478a50198b723bba80bc0f3029240566be8e2ca02703cc16b8e5ca02316ac2ec4f779eee1c8a807c03f062540361818452a01715c41d850098d22358a803c5c11c9d40166ca8f94a00717c477382e10c1e194c32b85cf200313147374fff9ac60b5c3918d9501393ff630d8e409ff7010c0c945758962147c24b45738aea15cc24b4ff981f21d3a7fbc32308393d361838d429adb044c6b6438587f63d341c24ff587023d341fd4fe187f63ab675686048ebb1b8c386833902123f82375c6050dd61d727f9c1131c5e3fc62f48fef8e1a1dd27f6c3f906753fae25b830a9fd30abc368876c9fcf05246be84629fcb03b409c4fe3882e0d427f0c06702753f7e08e813a9fbb0c741d84fdb9bbe05227ecc44307053f5e3b58fd58e5611927e9c07702363e8a7e8c5710ca13f3e1ab87129f9b153c1f685a4808b01141864fcb887e3efc7e4c41b026d3f1e2808efe9f8b10fc7654fc3896e0c427e0c3170ec13efe21f8fbd8a02183a786c42107920c1c7864fbb8a0218227dcc31109660e5a7dbc05d035135d61ea8d748cc711e43314fb58a2a1c4a7d9c5ed0c1d3ec634884609f5f02040994fad8c3e3eae2f686509f53020409d4edb88223b6a7d3c5e91e8d3e9627e84969f4710fc09c4fa18a060fcc1a681d100923e7e25d83129f3b106c09d4f9b8df61ca27ccc11902753e5e1df87609f2b0b5c04e4f938a3e15727c8cddf028d3e3e172815e9f1b1bec3bb864a9c230c1c70883fc9f170b6c3f54f899e4e18b27c3c10d0bd21bac3bc86449d3b0e8c74e86449f0b))) (q (q (ReplayFast.packedGroup 6 0x10947f052278a72350a6c7c3fb0e0a13ac37287571b1d489616a890ea20b14d41ab9104a4470b547a45221860e487a81cc47b0af5387e2de85b916b12c7614f829516390f661ec831d086a40e470f521f99921d64666521d8bf2194290dc7110d2512a62548506a4330d5c38842d185aa0b445c952179612085453a52159612085c51252138b7218ba190c0250e8a067403a80c906420192908c6fb0e09175624184950ba90eae06f83ab01ad483e1668adaa41b11f42a681e5041d482e2a684b9041d3fa67f48e4ea41312042448508a3c711ec8f145fd8912124c2fe91a8a2db124c247830322d9481e24084890a0d36760e58d9d03a145a62448301091e0c0c8b452058906122c2845203a21a04ea900c11b0351421e1498b248683020c843433f86820cfc0e88f9f80963e7a8ffc30d06161ab401f84ad03a147f63888772a3f70d5c18b870d0e2d47e614f8295165147de0f2847d090a142215ac047032105ae0b5816d056947d602391d4a3e7039c11c51f19ada2c922aec47f0ab947be03a819d039547b629c8cdea3d738cc1d651e983a2072c2658d66a3cf1094759474d8c321d328f2c55f19bd478e2428558955b14ec55651e18826105413d51cb882a104c13e91a12395477e1708dcea3bb0dc438951cda39a246c14e88e2824309dc13f8121047146ee0e691bb03a1476e24681de8963476c25851058c3244128edc47f091a15628ecc3bf08c1475e2758eb29f4302147d051d5896a064a8e9c7030e2d474625c8190a39f0b6c58751cd853e0a9c51844b18962174a8e5c19d004947263b18e331c5d471e37e8e4ea0c7186483145458a8a125a8e2c2db1ec9470e23d81a8a383032c0b04367863a0d9a8dece1d09d610942dc83fb237a1c427aac3c9060e3d5423051bf8a7618d28dec3710c5946ee02d81a8a3730f243b7508b88fa422a8dbc21511d1387e21a83d91c3d41e62ef90789fb33f6431851b58a6a18d28d9cd9502a946c68d8828909ba2daa8d8c42f060e16f47f04e9d86ae0c5c74e51af89de13e47374b378b7216f459b51ad8306072a8d5c1e108fa064a8d4c3010839353e05880b5004933fe67f81f703d2348a68fcd4f03da347a8d3c47d090a14327e4c4131f91469618384e31a81468e61681f7184d46860ba817104f9464611c827ca2fb020c8be834e9c1f0b348c840718ee63a94157406f9c1e0cca000c06f000201c28cfc11d1f511d36212874ca33b1ec43d980248f8b1f143e38024a3370b3c8cc4f6387ba3d8a74ec5e10c36159c74e51998bc216e46ff51978a6a14ec4cb51958b720c1c7278f2707f5464e1f08469082210541d9844f02b9464616582cf13ad43b60d990eca0b3108c82c4f4b88563d2a708c4231c211d3e211874ea31f170470550e983d643a27abc4211ead0d7617e835c8cc30bf43304e318c2a38c213ac06104e907fe04d81fea31b02840ee4f8f886e3b9a0b3c1251f1d03d621380f4806f059c01b505f84ca417a233c45708cd462e30d82cf0759462611182b303a6094c1075187823a438a8c2c4251e51460e07c902c8cab0abc3678ea50d321dcc6fa45f38bee17cc7378e4b0ca90dae30c87128147114c051836a8e830d5c3a05181823204ec71d8eaaa2ff0c043fcc43f0bda10721d1c61b07451fc63f887f9112e14e445848498b7a16e4424517d8912120428691630a11413e040850a9c27413c3b547f58842384a3f8c7f10a6a14ec3fa47f1912614dc3f8516b8606123c180848907c245aa8bdc2ff060611541f58390a2f30bfc1808489090210d41f883490696021428451778b7235528bac4371cf145ce2f690f0a2e30f9c8ac516f9e4e18d28b6c62908a51d362dc874ca2d715e41d84c7398de08fc63951698af20ee28b3c7a309ba1e5a8b2c5671069220e441889ea2c70fcc8ac434f85fe0c0421e834ea12342446c25161a13e3eaa6fac2db1be9457e2068152a2bb004400f80bb22b70fb4083514b88463ba2447c301110317e48a5487f877640c4083887f077e0f24440487f911e0f0c43f410785fe0c0c083515985fe0c048abc083087a0d2a8aac3e322a1454e17f830308b2153c1cc515186060c04805503185fe0c0481850c5a18a11928a7c43f1e15453621f83010be2452e08e841ca2933cfc6be8e849f633ec40a95147824a09fa8a2c18303a1450e07c8dd4a283173489fc43f1dcd0d9e06283670765148686f85590a4219426dfc31708620c1c07983fd0e9e1bfc37a8dbe8e9b3e241ff43db87b61d327d2c4f31f49394e2138e529dfb10ac77e513d9c5a38d671a8df8a27711943488154a273002400580cca26f20bc4188496a26b003c05d513381360772898c4af0086063a897c4cb034544b6131860aa25712bc0e49129807a063a88ec1c72239449e26581a6a24b0c1c4ec512385ae279a890c27304cd129e25084a6a23f36c4115511d8996016c0d3511b8a2e076288ccae31e0e268288bcf07135d44562b38b04a22713440d1511180ba0682887c2d505ba2b12886c05b0349442e02d81a0a213016c883c4cb0349013e027806a827b04f4326451b8a361474882d0670c6535b62f48d6ca207268416d8ae29ffb0b347fe510185da09ea782c6191e0943fe26881a4a1fb02440ec419b80a2066a02ac055033143ee28c86aea1f301542608198a1ef02842bf50f58e46) (ReplayFast.packedGroup 6 0x305430f832524ce097c13181d103963b3413a830d0276332c209832f0ca2165c6694f6f839e072c27c81929eaf12ec1884c1d8e46434a1c5c3c30aca3a6203ac32508821074191805f00ea0e2c81f8c1489b7136c60e80911eae3b5c90a4f57865a0a8c26d82cd1eae13745134f579d2e1c9c38d842f0e4636540a9840d0c0a055405e840b0dc61c946ef903d1d660fe41dd833289b7024478c82a3144a0a8c1968e970e461c943938d951bbe13ac37184db059a3c1c70d8155081602f475983ed0b2a2962759d257029516561e4922889b7024474b87251bbe30740a784db246a05240768fc889b7024430f832d05463a5c39386e30e4a377c3918d950b06307421785f9059a052470d865102aa052c076840b022215b405e80a90266036c03380730776165419c81a519be136c65681f921d53a6618b90d30e461bd47cb4dd388b202e42ab8f20983b0a8c15288d88dd70f0c7d8432d8dd6024476b832c97770b449164bb19e9e2aea5cec0d701be0f74066428182ea05c414043a581ae037c05e83bb07491bae19686eb01063abc099810901da374c70d4b6b821228ee8048e1a8dd72ba419682a3207a03b47d78a1e865b024437584570a220cb23abcddd08263a62375c6eb0eab0a9448346eb854a1bac196474d9b2a386a375cd630e461c946ca8ddf059a055405e82a311b2021473144b187ce494a196c2a512010cae30f8ecc864f11243294091a4fa024419585b9084a0cb487292910e9a2eec3ab8b690226178c19383d707ce2ec45ce831709ba1baa193d0e5084a16e42588b9d09ba18147f087550e160c9c66944b1884a16e4041843d09611d5e195832d21ca0244948874d0b7240ec5ce84251c9e1dac3838eb301da3ebc93b474d86560cb494884250b7202446b18f570e4a0c146ef84eb1c3a399475980ed1f5e18d4298839507ce49fa372d0e515b512c67b784d70c0a04cc3ab80ed23ad0cb6195906f01224a1c2dc8eef12710cae0488ad92506024493c92910dca16e4212874d0962363c1838b6b23620fec08985e30dfe3f843859239062e0cb4195808124ce2ecc18683e118391d362dc808314762dac29a874d026528ee04183f1084a10e408985e31ede41f426b928c896310942dc929124f202445cf853509623ebc076916f1d651c160c1926889632e7c2dc85ff0a1e28ec26f8cd909623352372d291250649e421c8091023a467c949842f0b72363c1838a4107f6138c382813b0dca019c9475293a50649e49488091087204747578b9f0a6a1d346f25291a506496c93c507d8106181426b8eaf083241f2947c42f1fc2102419b4335862e0ef419a5283a0324a0a946cfe10eaa0c143858315069540ee041903aa51703b4099528980ba069a93cd279250f02447588ae0a50b1124919528381222b6a940c53b24ca3adc318475f87ae1d7a93fd27715ad49f60488ae0a4f70d5c1b55279812223fa93bc5ff0a1e336c93ac4dd09c62902939c289053a28d2938c4850ab549be17082f6a4db020406f4e379e9238dc8f34f2b9e560ac2935c5b91b1d3ee61f9834a9cb30fb406f40919cb202441478ad287273ee41c94e599cb2024493584391fbe0a8c0408a2aa4d70a94048890ca4d3020409d81d10396046c817526780fe03f4099475188f21d42932c0ad029539660488b0d1cb2024474b87251bbe052415180ed1f5e28aa30ec66505620ab4360861d04553966048890d1d2e36c63918d951cb11bc60398d4f01b516d61f68394812316d492480910de208f46d882a31f5e2892048d249047a0a3c0485263854a498614788fc812310ac23187251c3a1c8c3648d950121497e38a86cea4bb3874925d24b0e21493611182668b6b0a942da82f30de20b0c0f3836d120e10ac231903d0e461c946ca86c91bbe052c01782cd0c3205ac1b58e1b05fa023c08781110ea53c861af83d7072d16d63789249047a0a942da814b12060a9430c8f211d2e241a790c7230e4a38749264aad8a6a2ab2378c6f1087216e472787630ed636543838e1b1e42479a6d8c0ed029216d6347876d0d0a1b246ca828f01230b3430c8e4f06d6386c1588155055e18c42da8515021e024411581ed1b61496e21c92428de31bc4911d2230ee638747ec46f1a0de1bc4152890ea42314dc31a5105860e48447e046f19d62240c15286f122094966822857107be111c22483b1082e1942378d06b07ea490c2368413089219442b886f106ae46561b587631fb316e472746f1884a46544a2468b8d161a3c378876d1fb1441692a82a5220a0fc492c5105a20a0f8492cc2cd20da1d8c3b58d950d1a05540a580bd24af02a406d5105884a46544a285b92209495615289089f830ef47e04a4994922f2c2718a529493137c26e8a48a4a702e406f525181da40f2790c1091e4136c66d881d8a49f1c8c3928ddf1c3a052c926c71324970dd4318524985e60b02923c63108860dfa922ceb70295490e1fa846e9b1f0f2c6c7524181e623ea91fc28f05360a9448852378b7a2d32668c37719a148469089236a47b0c1c91b523b96c60a4c51d523996d60a4c52051b196d62ccc5cf85e323611d36076874c9b1f0c1c26e8d8ea46f10941fd44b389660c2a6c7c42f1b1d48d630f923385ce194a918c11d245f021c6c3522d85d6331a915c5d10b92125a914c42f060e0fec30183329fc3)) (q (ReplayFast.packedGroup 6 0x17e432c43a787520e9c2048f78a327032c8c9844708960ecc8afc41902b93bd608c81629b1f003400581fd03c2123411c4a7386620c22380ca711e3229ec2dc906b19c629bc079830718d63f0c665466994ee363c53e866908ae29ec38080f320fa23a2334ca771b1e29f4538851114de0f2c26e866914e60f848af4d8f94ee29c46c78a7b1bba187c22b9077084a104c2368a6f0ca20eec1f084dd060e15945398fc1062e3bd26c7ca7714e216e46c7907714dd457e537922114e144061fa8f589d873b0c09f9180a1d717b47df4dff880a37fa348cf950d223a5a83ec5831dae29ec8378f3714e1414e093827aa07f03cc72e503d859a0552805c2d52365402608e85f1234113ee726832a89e313ec2788e6e9ff31c947eece1d08653f5621083fa9f3b108c829475d885e1d7228dc5170a353e5e2118ff89ed3108c7b44dbf878236fa7bec3610a5d3d0e8e384629e8316ac2ed4f1188223df26face331b2a186c6fa464b85aa159c3254eb389fe1822756c54b0b49192e6ca8e3322be192a74dc5ef0c1d398e2e092109cc312bc6b3c0470325333618182ff07311d4630a86308b871d442e14cc19622159c5814151998205445cf4cc1879e359a598cfd50ef12cbe27a8608963b2c74489828912490d9e1ee8366947b15542b9459189ba164237ec11d22011b961af83b48be71bf431844698b7216f459444338c320f5629b863087a30b8447e43638b72181219dc35f07a23f720a3c5f905c2195a098c35f07aa402a048c3e3201501d603a84330676439409886e50102024459890e5053a28fa048ca3d08661b94040807900ce04c40a3842f064a024419d845900ea17fc1b1850f24ea11a41e78c131ac617cc39383d70dc63bb45974363810201e41f6854f16660e541b186a90622483415f4b3388b23a6a51eccc1028d11a66098b3282a30f3c234413188660cec872807515b610cc372808100ce04c4048833b028e10bc19280750bfe0544287927508c61c9c3719239079e333477683d716ce0a4c51e415180f20c941f6854f19820e5418885d106560542660c42f1cc117ce1928ccd07260f3c1e1835f176504c6219833b21ca01d456d84330dca02040488147085e0c9419d80750be601e422c83ed0a9e041c7308393072a113c1b183110906330475581311e85398623187251777377c73246e588660cec03a8bbb0dc9360e75683fe9acf0f1c5cd4cc19fbe379403c807301f600941b180b307250cee19d80911dae10ca0a3c0750122051c22b851115ad304e6c18d62977710cc9288132977339a4725433b80ea2b6c03a8ad9028e0cec2178325086601d41e484610e4a377c93b8a1d9d8a3eba19dc07515b210cc1928a1d00f20c340408067085e01d41e484610e4e1b8c183842f06760cd466484e307c628f250ec07515b228742194b8188263e7250ed28b1e191806371872708c9054621584630e4636547ca8f0716e1051e03a860115b610cc041842b08c61c8c3928d951bbe2e04089829302a202f450e8faf01da39840a34a1d80ea28725c0c433010610f47ef807515891d5e30f832b1e221942219cb810eae41bc2194b8d81e60ffa3abc075202e2b6a3a7c0a90749136e007802101fd10ce03a80910e9e115c78c8511086624d449d89330796137426d89410cd224dc1f092208cd30f2c74e44db88ae14444998f19127613741e5861f1bba11b420983e10ca2363c49b85650b660d5c18b86410a6219a2219c07515b21d3c03a80911e32115c288843315ae042c26d83070796137490f8dbf07c23d045dc460180ea2b5a219c4330216024422b851100ea1d5c23682c907c21fac349869b09d62e345cc8ba701e60c5c30083fe971b10cc56b80f320a52e0603a88fe8e43187c390474f80ea1d3c47f4755813202ea3a7d01701e6483c72e45f3864a49da2cac5f30ca5136e7a08bc088d30f0c5d9432f994e0cb60d68cac86530a6c55d42d181ce011c082407580ea024476b82d109b63ebc076903d17610b4619682d109ba0cbc26d8075051e3ebc0768091207a3ebc0768081064a053c7cb859508ae439421c91ff08d20eec0a782cd05d6304c66082bd042a0ca43a78a8c8b2b053c5dd42d1865e0cb426d807501020a3c7d780ed012210bc2ca82d121ca3c645c08def20a50b4681e842f05a22e340a486850d1246cc38180bd20a603741f68b7e8b2b053c7cb432f80ea024426d8faf01da0204196903d1dae0cbc15e921680eb0a6c15288fb012201d43aa82a5032b0af48db41819e32242203ac07509b60cb42ca828f05360a94912890709ba336c0d5842f1d2e0f3c39187270806365438d86e302a60ccc19c840d022200b4302806b094a19ac33686a70d3e060465381c5032a32b22cac2a5120e0cb403a82a5244a3a5c3918d9502a6102c15291b3017a1c9c371872509d6377c783896f1d660fb42ca895880eb0cb419280910bfe187c03a858309ba398c22b8cdb1bd612a46b386409cc701d419682a5120e13742178e97079e1c8c39287271b2a377c37182f50806055419c80bd00ce398a03ac09100ea1d5678c925480eb1d5493192550bf23a5c3928ddf0e463654048861f09b60cb42ff87210ca61944164856d02a6055408480bd1d66165c03a8cda9f8701247e14fe1a36e242260ec3cf18393e5e8cf8413023a3ebc12a9100865f) (ReplayFast.packedGroup 6 0x94c65740e181c20662198c1f1193a079c25d8db2837f097c1308c3518bd015602a8c1103e2327429881e725fa4bec021838f1f721a840c58cb31962097c19881bf18be04cc09688dc871f079c0f88c9d0a624bf497d804320ba32dc02a8c11035631546d9825f095e12ec6598cb10662163423a838f0e7e180c2744475805a11d41b681050036372a62ac1f1193a14c497e92fb0086317c62a8f57196131560f381f1193a14c497e92fb0086417461ac3f9196d01560f88c9d0a62079c01e912b1966126c97e92fb0b1a417465b8c350356070c65484c10c06139439c86a700aa033c62a4c3583ce00f482e8cb70d42062c658825f186907c60f88cb8a60b079c25c8ffb26074bf497d530187f2332a61ac3f918bd30ce9808c3503d230ca980c1f503d6327297fc1eb197135ce1298d72a0bb098482e52fd83f207ac65a52fb986e07b461a52f9810235ba97bc679015d35ee3b986930c3635ec70d52f58d260552973d2e71f393e0e0b384511f054bce07982cd1cb94bc62f8843f1cbe36dc30552ef8bf209fa3a7c31706ae1d3c1c052ed8102035a1d3c3a708c9424e2f490929da717b476952eb8c423dea974c0f307f94b9e37f86f51f814b962828d96a04b3b0430d90249d6f3adc6eb52e39b2a054a970c14925bf1a146ef8e330e4a191c20284628d8b1ac436282a8a5bb10fc76152db85aa052c3428d951c664b660a9840d1e8d0d1e0998fc9068e43c26b5c6091dd6135c6b552d79d6e0532823c42f0b72411a96ac43f01060204307860b095613242855193823238ec8c98eaaa5a7020409c52d1895a181a8f5d1eb0dfd4b3e08b8e48a59b105c1a54d9788760d42132c4b904c90c9e2f683271b1929ce0ba817104ed11d624e8a7282d31a9c1a98d9708ea05a20fdc24303f548461e484649e8317c421f8e5f0c1612ac7a04e11a2fe21f26b5cfc9170203b40338e108a47029c2918d6a9c33108c70c92109a5b08fc69652c1a58a4b02965c307136d0dfe1bf858506654b261088a26a58f4b144e052c18b72270a424c84925814b162de85c114214b0e16682cb133d49c623d9270966f2cdc5e185c116694b0642385c11171387e70f8c090b822d5a83ec9a105ae2b1279bc11d02320b9a53ac66914e929c62f8860b0e0316cc7294669a0de19a4380910114f11c06334907d0e0223a2334ca710cd229e2538ca7714e237cc79b8a7aa0fb496c83e8a76a57f10e48cf4dc38a1614242f88dc2a57b16e47278f2723cd4aee87884ab227d4ae67948ee30e9b101c3a68684a56f10fc2f681191daa1124225841d1f56017c0ae4da38b2e4a820fdc2a91b46066a018c4a303f600c23b0c6f51c661d842048644a56b17846ed52b3823a09ea93cce3d1e7600ec0824dfb9bf641b2738c2e302323c0c0b18e71082649e2958c4c50af211f4284527da4fa058a957c43f023a17c48139187049243c479d8dbd067a12ac264827d038e142a956c6990fd54aae112807180e237e2954c619055d3d862158f60a54f1dcc32352a59c9e03b411192a38b66099a950cde70c4a3eaa7f4c6191fd14a7e30c82251fd10e9e1d38722a53b10ac748918aa53702fc332c6650d654a661df8461252f3f3c39152958bda195a949c4ad062143f628b90fc849310e42374245848a092465246ab8aa60e520cdc5a704550666135819a80071aac35a819900060762948c4ad0a193e3616e8f8ca51f1bfc7ce51e385c6149a8ebc119027646048c9c0d3027e057237bc5350c2a1d6c3b286f6a2630f848c950c78236031c0ae50b9998e42e465f4fb9840e44c26e4cc6b048a32fa5cec25d1ab9274607281428e0b478c6e443138106361408b831302361c148be8d4f23ae04cc5ce800b056e0412382c0830266361408e8117087a1c147ae9268874b020c21e83a5233e3614099811713a202d4382810493a30e9404189d09ebb061408249d19b0a046c08b91d7026610f48cf8705173a002c08243a58626020c8be8eaf0212046408b811b1a9e0e944d680df0776035c05e8f50874b10ac04184b1062645f4757811b022e353c06f83dd0776035c05e8341023a046408483a508c21c9427590c71da225dc14982b913650e967ae83a513aa0a4c4c343a581be0eec21584610e4e1c6c39186f513a23ee414984df139a0e944e54fb9885611843928e1d1f7216e431a49d1930a0a4c4e84f5d81ae02f494343a586ae16e47ae83a49ea33d442324fb9930e261429a89808627020c25884830916003c9468313010610f46c2909108323ee4284528d82de05c40e550c78856431a943c42b1ea54a0e0418132994306dc6504477944a084453a419b8d4e1af40cd8477045519c624e8331000219c41844ddb8856137422f8ddb0c0949fe08c85ed1ce149f621f9279827604dc02c803b21a949de01e9275895e0642931cfaf010236cc0e552579f5e02046d981d0a4ab124c0088239020a3f2413d52538b5608d215ac1191c76057406e813f1d55055e08982d702ad099613282b4814302840f252519da203e46c04339880e102c19c52398e461b2473e82ae874f1bd471983a6a45b471c6b14b2f8bde17ac24b8de3165d48962b88faca44307f40ee405b80b6070c0444ca1837a328290fc4d31fed14ae29581dea41f03c472e51d7823236128dbcc99049634128d8c2e91de93de617980748753)))) (q (q (ReplayFast.packedGroup 6 0x17a430d84230ede0464757826d10160b7c4018819226203ac409426d82323924076815900e23abc16f82e305924b744028835101a17a430d84230ede207489890e5056a20520acc11905be0b8c16481590e8e3d7c21f8e491d5e01c409d8db500f2442c40791d71f2e3d64065826d14360e3c93a91d10c1109b61368abb15861084849426d844a0a146848a1f144628b4137826d08460c5c3688f00901f008c082474785be0b8c164874715aa2b44558861b23d63b423a3c747157e0b8c58c82c91cd51d1e0ac828910021d1c3668aba8e8f0a24171865d1585056616f88030ffa0564144882882b300840078119020a3922075c11905c603ac87290e301da0ad4366883302b2203a366c119087204ec8c9824881d7108c17182c9103220740758abb25ba1a0e58586831f5e3ee2341c81d10324b7458582e3161e0b240768e3705722c3215ac8351022056630d874681d7089407c80eb2552170470b86cc81d70a248408b19161e37cc58d407182323abc71d82df0776362457380710d062b3440c881d15d22bfc15a83bd018e033c57a8133027602dc21f8025161603ec1448aba80e3046471d8eaf1b123ab47ab82e315ce3fd41dd82df056a031c0ac8f9101be02047558a9900e20f0c565908115724b747de8a8480e3046416f82c9158e186c8408ab501f603ac11180709f233abc7568f57019e04cc09d8041087e009454280fb1f220f0c563828915693e46565828915713d5e40583c3102536261dd811905be0b8c16480cb02ba113c09f83b3076a10441808565026e46040768833100617a430d864d01b61dcc0548f908d070eec34191310196206440e82b48d071a0c1dd81191d5e0b7c5738acd103220745748aff078a0ef406f8b0915ea01e40408a2505262c2c6c48fcd0a9e4a4c1ca4ae787760922341c3bb02323abc71d80db01962b9c7ab90010d06207440690e5077a2042800c24910311a0e08c8e3b0776036c0658ae701be020416f8683087e10e45858acd1f730a4c51246838776036c08c8e3b01962b9c7ab8eaf05be0b8c1648ec304923fd45668ae915760f141de868316122bd42b285530b413d5e065824915fd2b9e1dd80df00f23abc7dc8ae7079e0f245808af30aa63d5c1ca4fb98776037c03c8eaf1f720f0c1e38aeb1eaf3d5c90683109feb2bc458383c3161d3ef61498aca9f730eec1df83c3078e2b943558aea9d5b20341e188149533287c1e18a22950b2bb41e18b028fc71f8c50b829111d11f8e542862b15321f9c3f18d89a5ba0b1254cca17052629e2542c119142e09a453d866923c629f46c482d91f7210fc7248eaf027601e488582b91d5a2a146da818b1f7a2a642858d2b09c239ac53f4d2b9a5609ac6874a9982323abc240848323ae3e5c1c780cb079e0f1c54c4fbd8bde4b527dcca171d5e29dc16c85e90c360a4c55390cf15352a167358a849f2f475c15a4f93839640bc0e84f5f82324be26c4ca7b1b1229f415c908114d13ab65418e6b8c364aaa6c4ca7514f616a453e8a6d1b120a0c735929d14f139ae5368a7b0b520a347dd85cd11d5362608c80811f5e03b409d841f1fcd0e9e1e38567074d35d637d8fc099cb10dc7854cb7862e0f142b3909d1ee132ce18b8f969963172497545c39bea1a140a444a5971a4ba425285c2995f17c464d4cab8016064a654cd9d01ad327623184071c35326e21b8fbc98bf1cec6654417882e4b923b0c3c10a6a18543a885670ec21d8a1c1c6ed07053156833906c986b0464174815e8d7b10e435e8ee6982301047358100973b040c635474f81e63e7219ac33500ce1d3a46dc5b31fe91d1e1ab8713251d12de21b83ef09fe38e43048417096d1cfe38586ff24791cee0248f5f02651ce61f082488a3f147c81c8f928daf05c40b781cc896f0d246cb84b7201d1b2e6d7921e80df108c18383bd062e01ba35ecf5922e63b542248fab0b2e37ac2f692bb1dae41dc1f0850b0af63ebc24682630bb50d4627f83508d4302dc9494351887e43c420b860906920d442e5900e8d0717a430d8f010d961932335c27d0aeb071c88444f788b235d2274c11d1b7a09f225dc5ab173906e665581b9193511d608e9202872f17bc276860e866317bc2f58330871f06dc0d88ce4866316942ba85a2825f1a0c097430d847209ea0f8c4f71d5904a600c8023025246a20e2c5ed087613c430741c188460ffa0dfc0ed250506861f38396833317b494a90010ca5048e2f692a121e10386020874680930124186406d834644440d084890012048a02ac01f0046050c80640518776168a025c4530c3e3622014cfc921e100160f68005196201540f88c9d0a62079c014804b196e06fc0c5818d008e00f42578c5f18224244659824f038204b446d404b837e4c12014c1f1193a00146588055064a06fc0d5853103ce4bf497d804320ba32dc7fd84af1966163430184e90e761b5c1fc8c5f08ea30440438102800b015419281f1193a079c25d804b0d42064c0d5823d0052304489581c3196632a424d858d0982139c39c905d04a61a9c35e8cb7195e169c002402983e2327402581e70052417465b402983e232740f384bb0d4206ac02a8325005232a40e28cb30b1a180c2748db30e7e317c337812d000100a60f88c9d0096079c25d8193047a1a840d58055064a01441988c5f005204b4036866b01c2) (q (ReplayFast.packedGroup 6 0xc0c1348f950d261a6c6ef877b029638c405488ab072617b494244a58f8e087440a84a50c522b1c6398b011156186c8a6885b113e10fc08c91a90bbe331444883570e224a9a662d081108639240768cc5115238c47ed8772998b0af48ae915298ab17047104b0198e637cc460914d16022dac1ab910111622b3c8fe8e3096d7439488088929603440445a48c18c3618644604ac78f3644043d044a5859e0b2c25285ed18e61e6c56387928c531f1c10e88150c521e6c21b8e791be61e643d28a3b86ae1f0630c8c548c53160c3e38815091e1224639914d0aee18a442d828b1ebe1f5a314cdf3229a046463982f30f82230430c8e4901da0524314868f0eda161c31847c1a29a31cc17985670c530ba4662404b8f8e0874179881500220c0c011801f091200643df8783229a467416591010f8218a422b814300aa012c30f8a3b0f9118a640a87c7043a18a43c14a3b85d6159c69a46298032007c00880230f8a1efc88087c10c32123c2498a3b20da393c58085b31f1e18a251dc7630e260d5c87287ba8f8f20546c48e371c0a28ec3e38d630e4638cc5b54e41859e0d625b5c2f30022008c00f801916d63a243e44b6b887e0c042f68881246928ee71b8f0714762dac8bf4e058c3239ac70282cd1c8228ee51d8113229a219a702ce6b0022008c00f80191c0a1f243918e331d1337e48a6919c9cd745fc08485ed147638143928e1d1c9e16cc7754e05a1b2119470287b89c6f08743c54e1781da37b2702c3bb22b1362610e878b1a1304646b187251bbe33060a480ed1c9131ce08c917e90ff20541e183bb10fe40c44454ae787de40c210ecae7043a2052583c2cf0e2235ea3bec4371d1115a61f9903087d304347f88df886b3186c2b38648843b4bcc1f4821d0bfe0be47608ddf0e4a0a3471684a50c360d62252c8ab10ce049440943599d821a1438983590d121c0c71986c9084e0b3c324816b0c8e15a42f2835a87d308742ff82f90efa1f2430d82cf084e394c76090250d0a1a241ac86c91c661c0c15786490b4e15a41adc29909490876008812b0046040430c8493091e18ac3148ec101e61a146ef868f0d9238cc38987250eda0d5c1ad828d1c5a18c42988b0107d222ac16786490562159c0f682a104390fa630c8c7305fe0c0c21b874f10a6219c22a8391059e19241f48565160d31ce2ef85f110ce0b3c3234b07886e1d3c56788670ace319a580c7bb0f7e115402a4af79f1e16cc7274ae79596109c7608ddf0e4a118c40e4acb9ca616cc7c748138be2204a563c4370e9d2a662c38750950b11ac511c61f00a920ce637824118e5204e21b91a89017072493b47cb8bb63b3a3bbc5f10e9f04948d447498852381203ec0b700fa037a2a2c54d0a891d1e023825f03151d0618b83070e811bee0fe825323551ba628b90e88d9b3f5c8034319862e0c6480f43ad86ae0e0e389838286c7108c26e8362871f420447d426f9bf229f2136c6090e921672075c2df05c60b2413680eb04de0eb45668b0f0c360a1c6fc8abb0ee63a9470e82b7071e29d2207c29515990eb607582df05c644c420783ad0d9a04343748b15160217a483b906f084e03cc5758af71d0e3e72374d10107ea41ac8218b19160611bc5768af90bd2107c19a46cd959e440456843ad881e09bc07582df05c60b2414a8ad5159e186c1d690430ee646f4564440fa26209bc075826d05be0b8c16486cd15aa2b2c30d85670c921dcc70e840f15621b7e2138f148d9b44c413780eb04da0b8c16486cd0dbe3e9c3b984eb1c3a03d483b840f15691b7e83b8af08d9b043421880f30d9a2c1c6df86d1a0de2bf2366c5e91f4e1dcc3ba84eb0e1a3e7418b906f15e5103e15b843314e909be075826d05c609bc5878b1b2262377478c8b07086a2c548378af11b7e2bf219ac3bd062e0c1c374870b081e1bbc36f86fb066909be075826d05be09bc3669131220237cc83b906f160a2c4c5778dbf15f509be075826d05be09bc366cacd161a0a1c2fec2b9157509be30d82df226209bc78c904315a62c1457d8df9056b0d5c8fe426fa262186c07582df05920ad41d6826f0ee62c4c2758ddd086a41bc575874f15ed0ad616f8ad1162e2c0c6608ddd083e10d47c3831715d909be16483ad0eee1bec83b906f056a09bc14a8ac8856b0a54565426f8eb60a5456340eb84da03ac171890f120e44c4482826f121a37cc6ee8f1908ae242c21a890920de11b4480890307763a72137c2e301d6243c30d826d05be23f41648df91cd61dcc47d8e1d04de3f64485426f920e440415b890907aa29d2136c26f04da03ac17182c9056a243c73588fa856b09bc13682e3227a0a1c561426f84da03ac17182c905720ad415b86cd04de29f430c8e2d0e461c9436485fc8d9b243c47486838c323e9c3b98ea50bfb38741c7c2b103da18c215ac90d227a2c6a137c42d211109b616f80eb202e23f20accf1d08c503ae16f82e30592056403880eb04da09bc56a8ad1100a186c2f084251d8610e43b78acc84df01c4164826f0842424c171815900e203ac1378b19052628b47d780ed1dfa0ae458d426f82b209bc075868284df09b4075811905be0b8c21c85fd0d9909b6075807102323abc16f82e3059220cc401880b105217a430d84230ede206421c82931f521f2a075c07102323abc16f82e3059209b441988031016) (ReplayFast.packedGroup 6 0xe4c02587a7115611141e183c7111a15a445a404b8096087403880f5028e427c2b4878b103a3ab422240f5902a0874038804b0022008c080826b01ea18a43c985ed02521e0c21d811305ae1bac3cb40f581e60874038804b102a03d40088023020209ac21388010046124c11d8011090237c40a485b31bbe3b9c13386090e4a10ec15b8f3f031e0f0c1e38501110909ae24480190f36216c07984e904d606a463b462985c60bda274c023092608ec64140f5843a01c40258493004608f411c84e90c5203d4143885a8c5308f401184930472004407f84e90f26089407c8c8289d317b4249848105c23ce43e5827a81eb20540258e8522921a241e38703050e03d443f8acf1e7222c223ac833048631ba025c07100961e5410e901710e50e4e038821d0096205430d84e910e61e5421683930f6e11d442785e905b24264844887510fe111223ac8730eee10ec23a886a8c031c8c8ec44e987260bdc07587aa88eb0f0c222c0f31bc211921c9c393043a207416d8e7a872701c43c5434fa2ca21121a3cb311bf101c610e804b102a0d3c1a3844500e20e4c17b882505920044011801f091200648b183a310a210a41e1847502120464397919c88eb458c4288429087e45fc433861b2352177c3b74393887e467c1c98ace80e32054025821d069e0bdc22284210592087440a804b069e11d430d85e90c02020c84b876f00e213a2300c5e90c86108421f88150022008c00f8f990266050c08282b922da116c8b8909709d31ee41e1876e88eb0b2421f84751f3204ec099810901da13a472d87c889d300440118133020a098c89f4475902a1114041880d09d2135c23a44e98022008c87886091f92098c08244758786019c3008748888b087440e43a3887e17c471e847509d23a2a1c9c43f1f7e106c7d44347902a0e4c3918445074608741a388aa87470e4c3b18723043a2054025834f074611161e384648747453442d908110860ae44548433056e1fca1c9c21d087e20547198393068e22ac6fc835910b60b6c3bb87be868f2054025821d069e160c1d1915922e20eec1a34393902a0e4c719843f1bf20d6416d88050eee1eaa1c9cd95043a160c40a804b069e0e4c8b883a30b0610fc2448445233e4bc2222c88d0b06124c01184890902006411d88671f2a1f247af81a70fbe142c2708d2a874710fc180801f0912120400c913f22e649fc44091610a16187c0408faf04c603347c982c5040e035a1c9c815078e0d1e240848f0b062054025821d069e0e4c2ac83a3056e1fc46a583f7010636141a382631d9d0e8e00884930902176c4078ecf1c910e4e008848909020ae44078faf1f9204cc73b90f0869f21cc1c98879088a21ac041917122c60d3c43788750a0a0d5c3e783a31c2221f408e9141109e0a1441c444590e618a46ca8e330e2a11143db4715887e1ddc08c884f1bf23842314c873078643d2252c4510c8111167ca8f07109e0474708439390e60e4c437917110d610a41e184a50c3210fc22244a588c21edc3918d951f2a213c08e8f051c210e4e43983930c3221cc2148fcf10d61d8c8b1906d10e911163bb8119109e384416c905687270d5c8ec836b0e45087610e84371daa09242258455072611143dd8ed508aa453442986bd1ada2262222c437043a092476a844b07263b5c8a6881506ae1af488088c10e221c5434987730ed611147ca886120da2b3a222c0110046007c00c919d1bf21f221c9c1191f32034c0ae421d843a20541c9804b094a18a41ab84370022008c00f80191bba3d6422287c501e6186438b87031f3a0fc43dc4445902a012c1c984a5043a18a421b8ddd08d623041ab80f31e361112314c357086e1e0c2358ddd0eee23043d387930e220b642f492a6894b10dc2528e7910dd12963ca8023002204041b680f3091e12048808df30ab221d443c83c10a6a36fc64683f110d50e4e0258815043a37cc404814f1b1a440483b84490c52129446083930f49129630c83930f421e5c37b87a687270e4c2524629886e17b48ef8128894b22d46df888c87270d5c90d8f8a843b004401191750f320404839404b843a12940258393086e18a43bd87c10f4a1e4c4098f0b02121e3c70d86931bbe3b8a3e0c77b0c520e4c8a68df310c11dee3148393094a012c10e88150ef61f1c1ab88911aca1f043494891851637543ee87d781da3eba3e3cdf321ca225a3e0c45700aa184c388477b84d210dc09485ed1ada1e9a314c393086e1294025821d102a18a43bd8793025217b473987a68ef710dc3bd8e790f311dee1ab877b0f821e823bdc01100322b9c65783f50f2e1e1404483bd03763082314c393094a012c40a8629229a0b34011801f02861dec8bf810902a61a4c70e8af68ef71864315916d10ce1154583835710a518a61c984a50096205431481130c320b345b581530d2608546ef8ea51c3a0ac434dc61902960524318802f011a02bc6d0911a8c5318641ab87110d2635921c9c4a500961f1c10e881506021e6c21f83930c5222ac440885b0d36227c875828b0fad18a630d8357160d0e4e3e38891043a1f1c3cd84a500960e4c44f86290d37124c01182691f2a35b48a1823b0d2622ac421828b042a377c70e91410fae1fcc45481830292393c07692a28727129402587c7043a1e6c8b183ed072618a68a6885a8727041c45482f30022))) (q (q (ReplayFast.packedGroup 6 0x130c0d6803502f61a7434f86a70d72065c10d82690b0e08cc661827119750aae6618cbb055632d2300c0811f4502fe04580bf0ea5174e21f8f988b0b0b5c9074577884a0c5c39f455ba3b235f493244e988261d9a26cc6f90eea32da1f5c0f31c0104f616e85e9027a3b7a1e2c78b104a458c40643a58106361a135c4291f821bd4300418f90220c1c406417d8a023c9209ac5670bd21912025c4e11dd90066025882d102a05f4215826b078e11843928ddf00323b043c54019803205f440a8135031e09ac02583c5203210ac1e384610e4a377c44b82f924ca222c1d284e8878b45c490384930902174c21583c708c21c9c37187251c3a377c0a483c50866393c27482b710910f16445831709ba0ccc1fc8cd8877f124c24085d305fe123c0a580a9072a156c15b88491a99006609a817d0096007c00c83bf087a45c404183a522fa43349768f9901990efe1df8135031e05f422e83f708b216140be8815085609ac1e384610e4638cc1a78834877f20540be826b078e334a1a7c61b1efd09ae0c7882482fb20740c7804b092612041df834f1dae05f4135434f831e0efc09a88150022123c01184890f423ac44588603020215dc0798c97053e0ae41a743bf831e012c40a80110926008c24083bf02020f1431585d307d628ec3cc8d77240e1c521f5ceb1078b004401183bf0202063c025881509b21e940799179240e222c26e83c51b7e322c1f5889689b3004401183bf0202063c09a804b102a123c24486030aee136421a8ddc89b3481c31780f30f4e459c26c462f9922325c26e85671119180e22b8a84877f18bc249804b09023b5c2e9907484d7174c671418f84d620740c78135102a10ac366915b0f160efc2938f390592180c3f58d950e46476414a8852877f456c3c586eb11320efc8a482b910951bae8ad88110c3610ac94c46cda02e40643d246038022008c00f801923c63ce414a919c8b0b478c511418f8b0a04d40258815031e180c41a8f070f55180e09a86030d570b7c17b4603826a20540258585031e180c2f185e110cd180e40a804b22c604d42c2818f101a0f0c2158835100a186c16c876e831f49bc3149163031e180c35582890f5d1aae2158f950512365441d872321ad180e2158279106d063e8b180110912120400c82b70352498c286818f0c0632843e646038d221eaa2c2c26b103915a677d883489d3406453d444585c63c0a135d25b0096205400884930046120483b906f07ea3c642e9810104d611147588568888b0d5c222888b0c32474c75e444585fe0ef418380f3190909ae17f87990f2e1e941de85b9060e34f20bec5b9116104d6135817d1012111409a44798b7203d2222d16305fe0d3415282a30f0904d6135817d1012012c22280110046007c00c8e970e461c946ca8ddf02920a3c0768ec108f21e4c8be8135245e46740848e1a88f33a5c3928ddf029203b43c5843d01063c8a222c04b02fa45e440e437f82323aba135c17d1012012c40a837f1142111445783c708ca1c8c3928e331bbe39040a48ec1117603b43d1843d111e09ac42e4445a2c6405c3d143e5859642321bfc04b02fa0dfc3d19163115e160c8bc437f82fa10d4025881510120dfc74f88af1d824bcc34287c31c660a3442e874f0bf2390445d437f809605f440a88b90c320bfc1818ec10d0a1a3c389876d06ae225422a83e520e20e4210ec1490d1e1db4727417d888a08740be889b07ee0dfc212804b240e0bfc23c8885113e224c1838f550c0634e223cc445043a05f444d83f706fe012c903880d05fe137469c8307102105f6406817d10120874222847889b3159c6a94479903a116440a83c3218a02a46668557104a08543f3437f809620b217cc3c708ca1c9c37187250dde10a418b8357060e0dfc74c417d888a012c10e9207102a0be435584e911421dfc44488b9078e434c30c86cd0e4a211c6ef8e1d1c9e18c421985bf0b6e14cc3fb86eb09c213642c287db08f2060c34e817d213e340a375c2ff1a820fe40a444e989261204222804b043a174c90384e9110645dc45444e98926120422288150096202410e86ab0ba6481c17f83c709d2222c26e84651a82355439383f910921b8c648874900ce097c15181d10fb913a640a804b043a111435583c709d11aae44288af113e22c41e184e988ca16e48e34445809608749038809102a111427486ab0dd613a44169207092612042e982a522ce45dc3d246eb905a115c30f80551df21baa38ac2ff22ce355464883f91a811bae152828f0f251aae24984811dae174c35588b91476439444a46ab860210e444086ab051e2142355c4dd22ee18be76b883089d30c0445784e9087222041478ace89d30a943d04445843a2094025882d091e08742448577102a11140259207111a137466d44458ace33821c9c82d00ea1eaa10ec04b102a08741c98f1907ea092422284e90ad23ac483788948ad341bc44b44e985fe1e6409482c2888b108c124835709d211148ca87a489d3108c3d18445860e3c7a1c9c21d009622241fa82490f2e3ac478c888a843b20340258815103a0874416842923b21c9439386e309d60f0c18b922884d70a2c14687db1f5e1e8a10ec811102a012c40e83c3085211843928ddf029602a48a9882d203220c2094c3ed01721aaa07ac62f1c3a38fa038c5810b39012e038821d102a) (ReplayFast.packedGroup 6 0x1e9c713858b08923b543dd81490d121c0c7688b0a8f77112476a862522e61d4c6f3900910ad162e3e087a70b161fc43f9843f0f761fdc2248ed508a211144d447f788923b547138acc8fe71e9c3e0858b0fe2112476a86250c3e1fcc3dd82350bae170407c92bd216232f23f9c613083e3c523f8c7a70b16184c8c747e7a0d2274a3efc24119ed1f761e68e1320d9162e2c587ae8f7316e4753458b8f4e1f0432787b908923b543098abb19c2162c2c385f308c91ee631282e108923b5422884450c3e2d3c4df8acf0d221ee45ab47db88923b5455d47cf8d0a3b8a3e6c4330f9741b434d47c988423ca23e3c35724be3a323e2c00b1ed9059676781648f87379c8b947bb8c4a0b8408e8dd923e604da3dcd13f1ca245ca3d5c6250c3e409c3d085da82c318943d5823505c64a5472586270c3e1144851816120fe028476982c5016a482a36fc7a70c261b7a3d5c45102cd1e6e3cd8e8a8f4f1e9c3d5861f08923b5458647a7a3061e9a3d5c7b90f561f0a3dcc61f0f762c343dc81470f861e9c30f84491b1a0a7c1438b948f87187c48647c18c3e0b023ddc1c50c3e2b823dcc64f0f5f187c17b82c08f5740543d3c61f15811e9680c8aba8f470b344ce47a18bda10dc7c7879b8956183a3c5c14920664aa2091d009229a048a3c1c5bb04391dde771868f0eda401a3abc015035113260239274838b187c92441238c4a189c08e843f1cbe07140918fa509924bc2322c2d525b118b630c925f056116be10186d48af306cc87c4569839a06e450b448f830628a2244c1c3221900b61be802c87b3035410743d383ce07b46d98c28878b0f140fa81f903d633b21e2c3bf187e07a462343bf83da07dc61d43b9849a34b21c9c47b08fa15e21a2c4231d450c2e6b882e68557115422b90de831f0c2c7f592d0820f006400f83e3003e1ddc41a801906020c0c1d88565031e2074155810710620e4c416842b068a3dca1c9c01f0eee20d408388310c2a063c40e82ab00320c0c18083b301961eac1d88565017a40c440690d30e4638cc322840d1ea1041e155801f05fe041c4088393105a40c4406830719910e4e0c7881d003e006418183010766032c3d587770ad10aae00c830306020ecc06587ab003e02f40c7881d0b06123c249848909020aac89b810710220f2440683c52062042c943882c8557006418183010766032c3d5801f0eee20d41d88565017a063c40e8615055620b4818880d0852118c7a98723081a16ba155c18f103a007c3bb883500320c0c18083b10aca10ac7488f72847716e491e418f80320c04181801f07be0ec42b29259106a12047ac8783105a20c42f086151ee610942dc87730eea13ac70e871b07f618b4302853109ae45ec1ec818e803f006400f823b10220f4c22a846c8477007c00c823b08ae3e1211dc23b104a20c429a836d003e00641f0879a8477007c00c83e11eb1007e41280190606123c1808489103a007c404823b0af21dfc41a83b1017a032c1ee87ab101a402c60e423b903a00641dc80bd01961eac15580190772032c3d5801f101208ec1c99141229a20048a1880487730efc3c58825003e202440e83b90f560c0c00c8f63101a117c3918d951aca20148a68392877f209400f8809103a0ee43d5801906063d8c4068db108bd0ee600c83031ec60ee43c5881d101a3c7422f43b998e604644168163051e0b94402423b9062209440e801906060c0411d87ab0196399c1d9880d07760f5c86983b9102108ee00f8809104a207400c8303060208ec40683cf077e20441eb83b3017a0b3489d43bf904a2074418823b101a0f3c86983b98e4a3874836423b80320c0c1dc401f903a0064181801f0f5608ec1dcc3dd1ec6456405e82ab8f1610b40858f528477007c3d5881d04763c1c41a423b903a20342148825079e007c3d5801906060c0411d83d7076602f47a8846322760424085872505921e2c6ef852722fe0efa11dc80d104a207422f87231b2a1e84412881d1022117c3928e1d20da20c200fc0190606123c24980230602007c24080cb1f3603ac1dc83b30efe08ec1eb91e303ca20c486f875705551e868f18f390f563e54402479b905a209400c830106060ec4244848121be20448bc85071a8e20323abc01906060c0404883d7104a14d44084671a58641f2016c02d0ce1013e8ad8756804f009c02743eb88420faa03ec3e700f91e6608e92ee8f2f109c97444fba2b613ea3cac5ed25751e160f690fc8df71e1437d4793884e2e3202dc03d00b51e161298d8e8f07115c822477fa2d200623bdd16b00311dde8a880188ea7455400c474fa33e49a239fcf39057d1c5e2128d82867f0cfc8ff46bd8d7a2aec38b82e1156249fc4ce82c921191c5e2f692bb22e620043fe81988e2b40a47ca46f9835201846d746eb8bde132c87846cd83761b3488e8c148d9b06c465646a785722b0a34fc2e901d60bc2074c25701d21cda34ecdcd0a4918be0d881bd037630620dcc1b10371180e22c82c4835b06340c5847d209500c6018918d0359130e61782431855128e2518d5a8403335c2c3858919a906b6075803102c200d60a081dc806300c407590f702c205042bf4031856e080c0fe820103ce32b4075811f006a329c17981ad049630940188c66806b33841798ca7035a00d4612803198ca00c42c38d9a84e3086c6d38196806b)) (q (ReplayFast.packedGroup 6 0x2cbc77543a18c7e18ec7e2439f8f760ae44ce85fd1e320ae455d85fd112e149c15c839f24ca052c05483a1122e3f342a788091cb10e7e16d861b0d0a377c6ca8e330e4a054c0aa8407081a02f423087130c9a0eec1aa839f0aca0ed455c43a18a4e0b6c2fe861b05760ae405483a107da3f342a7926d0d0e20421d0c0ad01520e8406d926d231a1a9a1d0c42107760f8c2308fb116821c8c2068d951c661c4c32683a102a91a9e44c8c328bfb0ae43dd8527112e23ec76b85fd113e2d3a2fec2b9112e23ec3538ed70bf91a9e293861b0f760ae4783821312f23ebc17b80ed05924b82242d03b231a1b5485a913303be167497684850746469a070cf3905760ae47d7808110062e043b38fb71cfe038497645278a4e1a9a35ec6bd11f5149e3dd82b9133a225c15c90bf0a4e23ea448c01500120412293c1130a4e0b2415d82b91f2a1a4c6ef8e5b029603b4054813311221b54619803d23a922464489302913f3c1c4df489b9092274244cc18b0e8e198a44bc12b112b0ae44424893800a224c0028cb4912707a4651489190ea44cc408488d83ba4634052c0a502b9222e0758228910b040c8394883823a04e4209827a90ff07ac0f68c2c90eb077c0ee887388fa32aa437c2db207d21ae2f88ecf04fd219e0f481ed1a01218662081eb19dd217640a81ed18e1214e07390a882ef07a40fb824d02ee348a3efcdc90fbe31d2428c10308e91416043850503a1212e21f85b31d15212600590ae8137026c6e54523849a093c613852303d631b2102c24b03ea07dc0f48c2f1926081463e4847a36e2116126824f18e920ee7958f94907312bc6d94837906e33e40f48d18906f07b4675483589723fea419d08b03bd20c66e281dc905b08d4119848d210905de0bb824b047e20546de8cf4904b03a4229481598f607dc636481386ae408a408d0bb03ee07d4628480f85b246623ccc4af0a1113a6170879884ef13a46ee41a584ee13440d2480d9f0619d40b147d594c2137452641a5834606942fc9052824304846e747d180ae28aa38cc0a123bd1c562f680a10ca5198e03c8132893f127c331464585aa3d1c2f285e70c2a37dc32292db0d26387438887510a2a127c0fc83750cc512fe6fd8df8893b03b48164229823249f4781405780ae25da0abd06d079a3f5a02bca1b0e2a203452d87d10faa015a049cea52551015e2f182d70c32044c21285b9257a393c07a8fe901ee03bc3b1876b04523654364836b0e161c1c0ab82b10a3a024c02b84bf07f6127438c480d9ffe286a402c3750d351c5650d88050e2a3ffc7398a5e90130d0c2da4715a27e16cc38a480585ae40fc46c47cb8c320b5c6b286931d4a0ac470e8ddf0f95200e0409263039612bc0e7480195a63b1c56a47f7846a494c2d68eea8fe73c0c2258ed48fcf4afc21c80811f523ebc08d81171f26011c12f81048d3f1a7c17b47bb81d60bda30bc6171f6a18c23d9c5f11dd51ebe10a92c88f5b1b2c13e41ef989a33dc0f78d168f5708fc1218d048f4f10ec2f68f2e8f1f149473a46df81f23b8c303cd7f1f39162621f8f088b0f2394471846711cd13c62e285b0888b28941458acc861b2b6c106c9a91576450c56641c5896a08246d9416185c64702050c0a10ffa111405084db0f0e03c40b781751b9231d2050c16101421f243d34161888a040c05087a702c21f9c832861f120e1eac3d94161888a02843e08161038a241c23587ab1e9e23520e2c6df01410586222810301421f0436f816082cb0a1c4e74161920e189411a861f08d61eec2248d8c81431f040e2846b1576405c3e0820d0bda07140b082e3088a1e9c3138451089a184c224878f08421f746bc89170e4a377c70e84331c9e18c447585b30a623994050843b09e2181a050c3990736083c0508164841b07140b087c108d611143d3820d202e247c21585b9238e35e2106c91b1d622d42101c20f0ad105863e0846b02c2111448e9017169d07163d78161088a1f043d381c50c3e184c16482e10c9e0c3467082c50b0e16240f3863119be336c3b18203041a1b343898cb91872023c87d430d937e40fc48e41218c4a17e4090814709a2069400a812706191e969228e4e82c3058422287ad12161b7c3d247ad9e9e1e963e087ad02c211ac3d287a68fe318943138e4b2135058622287a70fe20584832878682c31f043d682e3252a15c400c81608fe31f043d682e3252a15c400c87fd02c11f0e342840725c51efe4638f9512211eb63df84450f4e040c3e187ad0fce419446247e7a0ca389c47e47ad8f5a23ec81f87db85ae2ac23d6c7530c4a1eb44638de70e0218223e1c4490f861f6c4d988c7052a27023edc7db1d62404c59347db9d1e162a3e1c625046a187c2eb90651e9e24bc11280f90b8232023ddc5d7258a1eec46a87bd851223223ddc0f119020a7c85947b38bae170407c8c988f4b1e9455f458b9236406448f44458f7e1ef43dd858b08a21f0422287a70fb61ecc14489ad08a2111431291730ea61ea46f347b38fb6114422286250f621ecc3e187e68fb7184c7128ebb0ea62b443098e250c4a45cc4018de68f7b1e9c3e08451088a1eec35e861f0f7e1ef44e092c11ddd1ef635e87bd0d222afa3dfd26f0f811ef680c8b268f771f6c07c858b08921f0476a8451088a18943dd87bf0f7a1f0c2248ed508a211147a78a048f77) (ReplayFast.packedGroup 6 0x153c15d856100223ebc15c90ab031a0e7c0c98474836f091462e824718d1064e0c68127057600447d782b9215620b4619418d824e18fc31c812d057600447d782b92156150c2a785610086285c0c5884702ef0aec2a784b30fd22a0453f83a1234a2a1a093c0111f5e0aec15c81770b3a064c09390c9035a444c0c641a9987a07e46794127832605dc2ce812700220aec15c8faf113204cc88980d5078a15a20c9c177024e00447d782bb05723b5c79c848511320bdc09982df01aa0f14472856904e61f7a0bbc12700223ebc15d82b91dae1a1c0bb8f39090a047471e82f702663f2416f80d50aea0f1413e88e5108e12ac80841778022049c2cb83e3003205dc0b982f702663f248c981b682ef004415c82bb1f5e1a1c0c58177105a494c00d83c483170ae415d8faf0d0e0312093c0111f5e0aec02185a501d2049c0c5805b0a1a11fc25582b905761a1c76b82f702663f242ba81931e72047416f827d047203441e2819d908e23920c9c2bb0d0e031411a817683170ae415d86871c7a1fdc0628177833a0e7a062c1b1142d016e22c850d252212ac847404380220d0402180b905720fcc0f88ffb040a153c81d8fcd0a0608c4449832e808700441f9835100220c4c40440118576004448e403199fe090c67a4011873e010c15c80310022031431d925319ea016c0bb40c58572040c1cf8043057200c400880c508ea006e00d8234818b0f1431f80c482b708fc1218860825b006405180cb00a902ee6748d1504a231e200dc2330c42006c0068ecd0175016e15c810280870ae40188dbb0086016c343818b21561d1c7e6803d0259016e15c8dbb069a010c0088f190062016c004800b007a011c06f8e5901ae0f8c09685430b3215840e78609088203340d4815b09a504b69818c6b19be30e460a8ccb06fa04b4478405b857236ec1a68043002200c40c991d5095e16742d2830300b6034c2c1930319b6315c8768cac8607035c7db8f6e80870ae400880431b3e3fec10584af0b3a16947e680d50176004c73f8f6e81470c0c05141b78ece0bc20d8c1b7037606c460b911d19cd08c6265911d251203720ffc2b9073e2a0a04bc28912c900c601882b9057600444168895040a040c85a918d0462025c0ff859d1016035a118c2b910a20e7c1184031857642d431d859d0576476c15d84ab0c76049c17b82b9020600c41f18019002205cc2ec8e4d05e10c0646e88e104d6237a118c7df11d508161f6854f014e168426a8b32831b204419741278b42366486480da80630aec008918d0062447489980d681d3168426285a481470c041d98018803b007489a4099a39e26a2044c5cd206901c606c90f70b41004679c82b900220aec04488c1012e01c403d912b032616942ce847b08fa0f8c2c04071812e037406b83e31ff611ec23e84af00e1025e10588bb23a9022615d82b911ce022417b82bb05720e7c04b863f0c7618e42a786d5014639b423a82730132072a051c1030081025e1cf808905760ae404b8f3d216a21442ce85011065025e04482f70572040c15d83c522ba0e7c06484b5048218f467a817504e603a42d581cb039a035427c84ef0b42149424b408985760ae400880890bea0e7c05180dd01ae0fb47368097096a03241208cf50e6e034600d800d0175032640a81e910b9025e15c8011014603741f682bb01ae39b478c82f705be17d41cf82c90c76166423a82730372025a051c2bb0bea0e7c04482b90146224c2a78c331cda026631f86390a9e010404c80390175028e15d85f5011218ec4494097944a236473d897680230bdc16f8011227226340f3818d231a3ce41cf8097019a005402e812701fe03241e280d10b4a168426280a30b0217c424691908193079c31f863b0c72153c7ad8040812f025c3e283c50c7e18ec062c6390081028e4c682f705be004489c81e7031a463479c80c5078a034405140c583ce153c2d840a383ce16941e284c51eb61604301847d091a1764741401185ee26340f3818d231a00442a4889280230f8c17b898d03ce06348c6839f0022028c8ae8f5b0c06153c1af856f0206031476688250339031631b862302ea11d2051c011131a0e7c06280c907c60bdc0f3818d231a0b7c1e280df0c7e18ec31c854f00aa08c402084db23e61d1478b87310bf619ac2d14041878a079c0204011931a0e7c17b81e7031a463400880cf00760f1431f863b0c720106102852310c1004617b898d03ce46340c683e3073e031416f800d0286004400780df016e0104051863b040a31741278ca4840b093410240a3a14216842628623014618f425ac84519fd067667a817782ee090442e418d85be3ce415c818d033a0f8c25a8ffb214a064a25ac4af096a42820ced13903264754257818d0b3a169406981cf033a067c06688730b0106368558687031a1674850847b08fa16024c6c2bb123b0ae447345f5942e06dc65345b19eb630ca118c4950bea009411885b0865f285c656832f03661a1c66d48e794d223a480a8a7491cb2a0c5448f07131923066cf818b117700f406b48b190ce33c2044d13303ba463406d80d70026002c1f9808887670f8c1d948ab8c760ae41d08ecf113f392444bc00f00420412404c3f31db91a9e07c8ed10c9b35fc85345fd8a9218e431d82bb0102200c92b84ef251a2e0413985b11e2d149e21f83971bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x108423187251c3a377c39186c908fe23f44868283042a0eda23fc47f11f9128616583a082af055c165869b0c320ac2242c049120e0ece055901707650f361468b9087670a34566422b81961d7a055c5ed024a0b9476380ab079a0ecc21084630e461c943648ddf1c3a08ac4b6814b0c3218c413d8223056607cc34d422b85ca3b1c486842108c61c9470e8ddf0e461b241348f29205a03bc07b814b1c9e186421985b70f9a1c4c159808f03c608aa1e6c0ab05ca3b1c1d9842108c61c946ef8e1d079a25b430c924b02950f3621084630e4a0b9476383cd205a0e8c48643b3920e02ae1d984850942405c1728ec7024a17b476086850d1e394c364876d161a02ac30c84330c6229d413d853101724622250d01715e90ece1d98485a02e2c221d9d01705ca3b1c760868f0eda41b4586404980920ecc24284371cf23b1c16489a5207e240a242c485118a03cc63581031d82377c39282bd1c5a485a242cec7059240fc227c44f08a7040c2298c6a889f0af47f043b380920ecc22784371cf2240a23fc61905961102227c04907662314227890888a703e4920444f920e243421084630e4a38746ef87230d920b3430c84418f9a0ac220ac6850d1e1b243b692a90772393a1f1c2cd029208743c586851b2a386c08783b9842e07ea1d9d2f3076610dc73c89a487674bcc80b89a8819b0eac06640ab957617045864049815601241d988d30772119c1f888cd082a1b7c46343b991a2108423183cd218a1c940568ddf11863b8c15e88c687673eb42b283b908ce0fc41f0841508820f8c1d944419aca450c34b89191aea245220ac5cd1f1d0f8e67289010dbe23ea1dcc9070442460c93283b791f60af4474404981563b1c164903f0092119c1f883e11356269c6df89a2809303cc763836d05e631ac08182e71e1610ec0248ccb060e405c4f643b392221b7c49340ab876602ac4628ec10d1e1db44d7906d135502ae97980ab0d1e1db4486906d121102ae97983b7121a49940a4814b015603dc0778a3b06ae1e7c3ce82cd0c3218b41dc92190a2e076494d92f4876f4bcc486814b076e0dec1b783b98c320dac3b18630876f4bcc48692f306da17b44838909120a14d41f08d4b0f4214821d1ce1d0dde14d41d143b38842118c3928ddf07660f347608908876b3b0446243b38842118c3928e1d0dde377c7608909076624321d1c3a323690ece29a91b502920e8e1fc924687434aa4952814886c3153427c85a4831714c40c5405f88720b947218f831dea144402f888080cb467c2088faf0102047471d926701f6030c8e5802504e6031c032409b8c36026a1afc11b027503f607e866284534534114409381261dca1a8c0eb0fe50d3e0c1874e82bf11bc20a80eb02bd0d3615b8718868717b486d852086831fc42ca432f9c3a0f5201dc2df14e600ea187c52b1f550c2e08e843f1e7617c471e90f10c1636f433542479fba1dca102c205048d0c0e804914d25b9097621f860d027215d413f416782ce114477c41a985ca17e40d4425183fe06e206dc55302320fb409480b901b5091e2fc873f234200d2110c6851bbe36543928c9c81b73abc06d8220840b0fb405c820501bd0916040902a832740248ad819281b7037c06d834321ee167a118c725000a1d92110c39b041d08161f6855302520d0c2d241ff8106413a0cec43f2012223c0ce41f79cbe140421f8397074507c68c4826683d31c8c719861b059e191c2ef923883c74bdc360418ba31209ea027c5f108b2456c7858cb10b9a10548d0818a806b0af419585c90ba2187c8ad854f08b2013c2ca8e4b1d420c2c1b08f7d006a114a0f0c5cd0655064e2f88e390a4e064c72f41b784ba18320d8c0a11f5506a67238f02833b0b8421f90030e29064e1b0818d8a9e11641f68b330d420e420c5c7350c1102ce0598ef282ef395438a403b88723f7c38f803b230d049e22b846c81d31f5453240e185b60d6205bd1151635026e15a834e80bb378c765404185160a5c020405b836206e2021c28b00830a84488403781960f8c1da83b7089e457a00dc0d12151004600882bb003600dc22c915b07da3f342a785a101d220e417b80410bea0204401928d24da13e406e80b70166188c7db805d05be435475c80cc80830aec01b820500363f3441c854f00220ae41e2885319ea0e7c1f680e90b42456c22c8043048633fc7e1839109ee0d8402080e100b501062938021215100de00d82bb008600443158041024e00dc449809b102104b609681a903ee0ee2096c23f048642f2093c0110082006c15d82b9107236cc44c8d5f0b4a167423d83e301c303842c0403785e6160c2fa81ab0102074427c830f006e33f468084a104421ae438e8d690a7a33c428981de806f088435d852d006e307c2518d42808318fc31c812d0a860aec2b0801100860ae400d91f50a9203b476b82f71156010409380bb1b6a47cc2fe8273090e14342b44127857607fc5408f0d14fd02ee3d58cf7049a34c2020c2b900360aec8fa8543109207846e58c3280370aec00882b91dae3ebc093854f0a86158431f86392156006c79c848505ee198c16f8755033a01041cf401b824e153c02185430576158400886390c7e04b47d782b9215606340f1801b0176285c0c5847502ed02ee15d8faf057242ac1cf81b71f5e42ac05d81e92156327a0c6c1270a86) (q (ReplayFast.packedGroup 6 0x2c0c4158827042a02fa19ec3d71e6628f4372433980a202ac19e8037823a17e48d082e5006e058c40680cb00320192118c339046200842228b1700420f3401086190296012492e848e84630ce41b6833d004202ac134823d059a01241188ddf0296052407780f703c718647528e1d0e224aa41588e4f0c62023c0cd81f303c5123e0108af8888b281450889f90842118c30c924e879b0884585433d804226b219cc051035202aa191c217145102ae02880ab0042496c58880510042085c3f38a2886031a4c14ccddf1d4a0ce2140c30713e109b6209841b25a5094633f84b4815700840558b0b0842118c3918d9515a235944d641778c32052c0fc8630815705dc15e80ab0463008458b41e180422c2a0bbc0ab00422c2c21084630e4a377c028802105e62c5c0a480ed1f5e16a41088a28824711ec27c91ba815702ac0108b0b0842118c39187250d92377c70e8ad10516123c25040ab8042014408c888d161629e421084630c3208c2028c02100a2242a052d03f13590146028802125e626b2028c16700a102466b286931c3a10cc3e540518042242c010828d15a101263928d63161500de2fc82e5228d0086024802124b6012401b8020803b05cc0b785a9078a0fb400e40438afe43dc05240419faa100407c89bc806f00dc17987c11f5615ac2b887151e6e227c00c85270581005600a81171fed00de0208037228217b477585b30ea61cb402881130085014642b922d10bd010e17985ed21d643c40208037029e48cc3a9872d02e605bc091864f0b260b3441b8153018a1a4c5dd820e808340248a6872c806f43ac8a0803708fe1d4c396828b0f6100de21f83970bda38e4639872d002e01041918571006d010608c87f880430124880804900420104081871505920bcc83987c11f5615c42b285ed1c7223ec20e85b3052e0b047dd832b0602238a020c04900421c5402082e50bda38e444288d10f02231c46687c90dbe235c27d88ce808300840248043008216cc2f68e39128e0bcc3e08fab0ae200649248e4d1dd21e32020c2f30f823eac0218fbb0bda38e42b8856524920cac48380410601010e07985ed1c72251c02185b31be1010e7dd829900860a34517402180920084028875302ee17342d98e53120e48b4486405185e6053c055402180920084028875302ee16cc2e6809082ef003c080c60909da13d46f38e6f1ef5024619e8e5311a23d0c46b405185e60b9c12887531ca9008602480210bda049417282811f0605dc2b880188043012401080490b9a1e9c4a38fad057a1594912801903c218ac17986091f76003c6d185a900a20244080892b124e09ac4944101851623842ad88de8123161c145892c80a30a341508a1a80431d4c01085b30b9e171c02883cd0ea600842d985cf0b8e014472987870bda38e44a38e4b1f56184c6f4844480a317b471c89470ea6140430784110dae392c7d58613089a09b408080510122168c4af83bb07da118494b895680a303cc0288ef684db3eac30985ed1c72251c7298de91f56113430985ed0a02183c20880910b4609b44ad83ed0ec63f3c4a840218bda38e43048fbb001e13d44a392a103322ee4164822300420f36486828d054228da080c3cd12cd008622284630e461b24954400f82ea003c010816f0202099a19ec421084e2342128c781051a1ec2024c049067a094220ecee30f863ba219ec33d05e61072091c5ed0cae3eac09182e6883b17b421f860f0f423b5419384491bd607fc79d82e6867b10fc2f68119256e092420e833d1e210ee67718abc83e314c40f843399c3a0e82128c339077209448c18abc84a301248a08251087e134c08e850284a310fc7af8c731d863e64241848b02e205bc12887d88a07108423187251bbe26ac0a480ed25a604e41d280670842118c39386e30e4636545898a2715d648b470d83f9081606f419b44db83d62012269cacf0842118c3918d951aca26aa1dccb090673012409582f309a6342419c83b9087e3b1c7d68f3705ce397c3d984c50b66172c70181ff1fc90ee621084630e4a377c39186c90a0609a40a4918301de2b043d192a9077248b219cd1410842118c39386e30e4a377c3918d95087e17b426d811d029203b41d292d3067216cc10b922d14550ce608e843f0272019c30684d7042e287c4bb83cf0672386a26dc21509aa085c26d808103063e4c7628fd28a27118c392850d9bbe046466045038842118c3918d9509de359455887c915a513be4ce87c9135d136e4bb8d6514351356770898a82bb112c0ae44d389b6012417984d30e2a3cdc3e0843f09de0b9c72f87b31bd616cc2e581ff027203b426a89a889ef13544de44ef80923d7c90a44db89a6492226ac1490e9a37c2269c049087e17b42c484d5042a485458689a90102134a26ac43f18e6206476144d382561f2c56683e301da3c8a159c7cd0c320aca25ac749018111be23784b50842118c391872505061b246ef8e1d02ae270a25ac2831379128e02b8a5c88ff015c4c3446f939e26cc3e489d4855710dc7d940ab85ce4b0c6634049809202ac6f9913120ee0c9c17284371cf236342248fab0bda063c23782f3199611fc1fc8ce305820b0c2e782610556183c6f5850b1b161be4242c3d9039511fe635810304c63e3a1dbc48d0af50ece2ab8ec88157012405583b3090a0edc1d98908876f) (ReplayFast.packedGroup 6 0x654000433d8042123c80b82eb800218ac40d881703f501ee03d8f92856b420456742a996aa28248a18b92842f03b46f242039ada085415e8a908237046c039813a83f73b0481282cf0c36394c34286890d9238cc38182b106b60aba0b6d2cb137102de16780b681b3179c24f40b79bee07ec6e840918f922b0a000c021016e0004872809102da047495f8e3d1e76055c75780ed00ce03642e183a282db05b410182a9056a085c530828b159d085e6b68217146d0ad64c3828b13a90aa621f82f305820d3c1614203942a2e5c6ea80ed1f5e0a2c533416da1ca0bcc898816d1636080c5ac8bef17f22b3c167861b0f8d080e30d81e117122e0c15a8e4083c3186c6fc90810ee62d1c90c8b4c835f046421f8f991c9201e444b82e9018505ee2708cb282db43943bd92dd02e2080c8d84157a262014a048c0b70122185416781571c7a03b40a4821d0f161a1434785b70b7e05b43648e330e261db41588f4705fa1d4430b80950bce07b41d7911a82af024405b8001035e43940ab8acf1ce60a2c200898482af04ac10b84b50802260425f897a8123008405b8001035e4394095809104d2047495f8e3d1e763abc0768067067a0524344870307c62fc47ce8be08123008405b8001035e10fc17982c10586024450781e1159d024609580210122275c1f180ed042e3ebc51c409181220a2c1a7898880a7046421f85f1060638f493c837f01ce1eb2000c0b70042055c000843f035e012408e87b30b6601ac0298a0c80d717c430d82cf05e6195411186fc80a7281c701821701da4b4c4c3404980923c1c6b68b908093281c4ea802b9c6a358a000c157004202dc0d782cf000200ac73983b31bed00ae5018049109638aa000c2cf087e04ac10b84b5000204743d985b3043a38ac07692d31305000609582cf042e12d410a83f700420bcc175847f08de02041618c1b030633ec015817b0d461a94363866f055201ac0008e310bd2045402984231fdd06be21f8119249239241318f991dd618242f781ff0902120c96e4157804202dc21f8157180e30346b181af0e461c9450a8d951bbe386c0a4810901da085c9698a6682af008405b81af02ae300450783e5245a0ece4258ace82af10fc095802102ae4ae4166809107c603b407b80ef082a052c1d98b93023a4b4c10b8a5e876710846b187dd03c61c920abca091ac61c8c39286c91bbe38742198e4f0b66055c3d989d6835f10fc7af81192492392418180ed04be098c7cc8149194e18240398ddf224e1c946568d63035e297a05bc0b7088210dc1d983c112da0b3c30d84db11ae37d46bd8d6d0d0a3a94388821502963b8c1588217011e147436281d889b7186c898895f1cf2390415a89568783110405b83b31d820b3c30d90251ca61a1434482fd0d9238cc38182b1055e05ac1adc51d0b4e109c32385e706b50ece1e08909086e085c25a88c5226239e41d944b5859e18547398df707c607ee32a80ef03f50f0630a80f3084e0ce42db8ec1059e409425a826b9e3e1a14347878b05fa1b24719876d02da0ac47a387510c2e07b42f38371093d02de22084370042136c4ba8c0d25e6109c50a8f1f22622ff473c8afd060e0f045f3857d016e09aa26dc441086e008426d896f0c323b0421386850d1e3c7c3b68e790c6247745f844db8882008421b890f1d821a3c3b6906d1cf22bf2250ca3b171511062508441121a405c58644418c2a11045848d630e461c943648ddf1c3a1d44167814b0562134e26d87128883134c6b187230e4a1b246ef8e1d0c2a0b3c22044d3920e12d630a8ec1059e1a143478e330eda2a6432444a18042123e5879017121d11164b482a114bd105e3058db70c1d0cf619e8a0e880310fc20b8acf13ee315471889bf0ee60d3c20044178c2a105c3b98e1d1bae1d441ea85c10a6a26e41a78992882f38c44cf44019c3a465c3a843f78b8237fc80d42039ebe10fc96e837f1f32120c245816f02e6124406785590a160f1410143cd8db6021420b43b392061d8448240d9981a2fd453380d917cd0e8e50689fb130e03644f9439d9bde3e7219ec9fd131203644fa4339a0a20ffa169c5e91dbe044c34a41e19baa03b41458faf03c2298a135c3f1199d07868728dd5042e03b47d7813314b2020c13583cb149d02ae375910c80a3014416a80ab1ffa2c92055d08d1ce62d4a028cb5507ca2caa024ca03159e283c50682d321e5008605581e100a21f9c771868f0eda1a2438180f90092008402881e11dae175c872925b06721b7c19e8e1f18122f7431a840107e2334219ec29714ca17048da4339852e2952135cd651baa0e8c3494231863a455a110c3b3057d078605580f9205a0782055c04900422afa024c0510092496c01080510156012495f832281b3138482c40498092008402880ab046204742fc833901b21dc43b383cd0aca052407682bd074a2be49328aa7154609ac54d40d98462012419c802100a202ac08e8269047a04ac0f08d6304421c8c0a4814b1b2a03b40548e1b207a0e9408880bd01160c8c0d580810552036436183f70cfa0e74060432386462c4219cc02100a202ac01b89f9140a108423187251bbe499415e8998809308c430f80510156116401b805505e60474102836d004232c42fc91a1067201246ef8149029603bc07b80a91616358c3918d95207a02f419e903d1622))) (q (q (ReplayFast.packedGroup 6 0x10fc28086fd0c1a16ac8f98202808f011c14b828b136501ae14b89bc80bb020c1f98d96808f011c4bd828312f1011e7df841b087e0e5c280808103a2073c09c80470eae0412024c0012202013c00e805300420124035802100a6013c024801d05e60bb408e89a903d2358a024c01d00a60004179805d011202dc02485cd057a3bfc2d484ff051a02fc1088f07146902fe6b286931bbe49941088f0714a102de00e80010b0602fa044c05d00a6007400081ab1f8e012400e804f0256185473980b680bb014c0108e0f009e0074000805d009217342c48eff0bbe13fc14681291dfe13fc7e380888253273c4e489cb0c3610848dc40898516260c4bf898107920d1a02ec01d0c56014c0108e0f05e6013c21f8001011211fc30a828b139e10846b18e2b25be3a4c39187250e4e16cc10885df0d9238743718f31131e0e8402e839b0251022604482c2817f0b547fe8df70c2a16fc96d8e7310aa216432287730ef2377c70e87110d3205243a8808f0a2a055407b80ef03f20dd429f80bf06ba1d0a044c501035d017621090891bae3a4c4e585b30bbe102471c860d1392135c1e48ee4803b013c029800100420074880805d0be238e43d985b304d610846f880ed1c79017688081e30552108402e80891586450c7748b850b661b7c0ca4089887e0fb404484ff1c72020c7f1408985e602242d98ee915850226110818d0c1101764e2828313ad0076010800100a6013c21f82f3026e173415e8eff1f8e022427f828d04a2119c22b83df0b323a0c00c801d00b909461798fc7057a16a47858251054249943428ddf1b2a1c946b28b9324222dea150c21114b10a362a78ec9031b11340c642519f8e3c2c4eb828b131104de0009101026d06de18383451ed21bfc38487130d1e0dbc0a5413780420004029804f05e60a3415081b7161e047421f8d630e461c943938d951bbe1b8c0a4814b01da03dc07783a50272019c09b88bf117a299c5f38e1b207a044404581bd0cbe094209bcd630e4a377c0a4814b01de03dc70e872304d208f4166836b0c3204da0dbc11d0be210fc28086fd036e1802150ce0f0542358c84687230e4a2e5c43288631b2a1b241b58ddf1c3a186470d903d056202540a486310222043c3c280f70cc90a867078c07172635943498e1d1d4a377c17983a105160b0c0c18056851b013c0108053142a28246b187251c3a393c2d987b3004218646b187251c3a18c46ef814b0e461b2470789d707420a2c0fc89770306266a135cb5522962f6a0f1c2a903c628543e489c48407020479141e38406078c1544203972e450c5b041e38f9201420d7c081228904de318837503c5033e0798144812340fc4834053804200040278053012101e61658ad480a7033c1798119087e04dc7cc889700f204140118053035d033e1798fc7057a16a421f8f0b1dfe04641798f9922560ba44468163019e30ca048c0012202013c010820304d602446b187251bbe3b8c560409188421f2423187231c66024471881070ffa014c558426b961a09ac16783f7157509ae3bb8b548407013c684820283770dd418c81bb066d080e02782031152229496e42038406013c181826b10b6215c96e426b9c6214343b9425d8842118c3928e1d1096393a101c2030842144c027420380422c3a0fdc1070049013e0009101009d0516303814481b31df425b404f8002008406c804f03f6080c6b187251bbe09742e682ea84bb358c3928ddf0e461b241798fbb0c360b3c0a582b103d60bac15e85a88407013c48341fb921e013e079902d009d06567598b7a809f06540fd8701009e040c1018551084e03cc7dd825d204a3c7c1b88c6484070bcc15f41fb809e0bcc101404f83f617c407985cd1f76013c79881490d121c0c12e8f9d0542292a12ec2a114a107ee17981fb04ba080e10182be84bb109c1468b2516fe409478f86df06ae0c145ba8b8709fe10ec1ed4203884e3c7c182812883f717347dd828d054228d20cace530b663eec222413f859e0fda06cc0210002123c2c1813f0842358c39187250d92377c70e8195121a375c30a87510b6e0b3c158816b02961c4430b8e930f1207cc1ba80d8832b405c09fc0210002123c09f8967114e228c0fd413f920e18542c180f3084e394c2db82cf1d8209ac8124115800e1ccc08a831b0e19007e2d983848003007c6f98000803f04fc5848d630e4a377c1dc8021162a358c3928ddf0842000400f89ab202e3ddc484914f159d007e00f88211d824b74484413f827e080c0ca800100420bcc12e82ef1ac60ebc08e82ed03d10ebe2109183133a3ddc55842ef85e62aec4d4830d05aa3b8c20e9215242e1a142d9864b1b722bfc5748dd30dbe2bd209fc203032a008400f825d027e0bbc1add00900a50bbe6b187231c660bcc174811902c602f406583a721a104fe00f8abb103242045668053823210fc8c08053027e415212ecac323062c3a101c19500020084101835b05e60bb46b187251bbe1c8c6ca85cd0c560974177811d03d10bbe10a82bd09a9097617982ed05de05242f8811d01da0972177c2f305de26c46b2880086b706546848202867b17c495942038002065401082f3067a2c3c17680991352186c10186550be2047473e433d832a007c40c92dc832b065419e89071ac61c946ef82eb9dc623ea0cac021091e065480b82eb032b) (ReplayFast.packedGroup 6 0x1c8c6ca805f1aca1c9470e81e901462ca202fc001002e04da024c00103d20a8c5174037809200dc0c98a75009200dc03c82bd0336017c586404980be0124165828f01f601940f480f7242d009e32f81290cda009a032c18b023a17e48d0805f05e61d4c102818923fe0194047c61f243a15ac2b68cb1245606dc78b808e83133e8491840fb80be11dc0f480f7857a2aea077c45907ae3ccc51e85dc811f062427c84bc809301e402f82cb006e2c3402f818b059a0474134823d000218642dc8fd9257a46547f487a50ec61dac07680ef01ee023c3648707074a0ac457481eb0a360122051cfd9000101960f48aba806f017c4d48017806e005c94e8000802f000401b86430316017c03c82cb0146005c1518a24802f046471d80fb05d6005c03240a38032032c051877e85d70204933928d004906a65489081150503ee07d822d1d29022614c877280f3000402f8328806f062c0d48089006e078c3928ddf143a1eba01bc1e30e4a377c10882f305fa01e401b814901da3ebc516407985e60bf4108807905d6083450d407985e60ba403c8cc685fb079c15f42eb9f5e03ec0408b8124ce046471d8753251a009486380c70896114406b80dd07da1d540c181d10b2e19420d4c18b01120bac0d481e30e4a377c0c5814901da00041068faf05df0a8c50d42eb8112078c3928ddf0002062c1758a7d029203b47d782bd0546406453342eb83c61c9427580011da22b0a172c20d165502260c582cb011200dc14740898596022402f800105362d52165c05f041a2b32147c05f161d062e0c5828e855318541ea418b80020b2c154890f1e5a017c0c5890703c61c9470e8ddf02ee24320c5c8e90002062c165d29d05950a3e0008f791189062e147818b00020b2c0f1872509d60b9415e8ed1118d0b9617282bd247e0002172cf2d121d062e15482eb121e0b2c46282e50bf2049448680011d2e1c9470e8ddf0e461b2430c814b0c6202a40c542eb85962434000906911f50b2e02f890683270b5430d81931bbe3a940a581eb0561017e02f8ed7017e0b2c227805e85973c6402f42a581e60e7202fc28f00bd085e37880dc827f10942dc833880bf07a402f813f087226bc4178ac1020e3b0a09fc13f00bf017c8cd800080bf00047bc82a50872085c92d90e516360b2c02f92bf1bca3f7c076806701060e8a165c2a5042e00043f38ad3052628aa152c217027d04a621284dd1ece04a210bc217051f3de4000421780020a3c1528439042e4af2152c2a5051e02fc0b388c4851f000416590e524b60bbc14782ea85df10e40008e1725790bae00085b913962b3c8da876b0e0e479c15180ed1f5e25ea167c2f51a6d0b2e05f82a9a4c20002152c2a5000206ec2dc89b1087204646718f130bad0a9605f890e82bb057476a416d82da4b1a150c5cf19b90a5e0fc83be851b17c43cd428b80221c82135c2551b6909461708dd8844317ac278420d851e00020f4c29b0001078e74b8000837717fc00041b78ada15ac2b88019092d06be7d6856b0ada489400c8de28337488c0004023804649520cac2fd063101b60b8806c83270b6c6bd418d877a411a0b6c5ff258103a626f80e8827f0004152890c826f0a3c14d89b2825313742178336817f0a9400040b7a1022e3a04ec5b3013902260508ef880d72eec349405d810613fc76d805c80a70b9c94a404f8292396c6ef84071c51011e214846280431284567401d9c663d1a000c021003a00040238abe8083159c9734021808201ac00e82d5004210e400090e5016e0fd478c805301122b4408e8de51d5e03b40a486850d1236543818153080e0ff40278af8816f0004191802100024afc7d780ed1baa2b42044ce7305162992035c041000226b40109131003210e400088291d85014e1a7808124ce49b47ad80dc80a302047cc4041803a000402082d5207e242a020c0011216014400089ad00420fd400091311e322c5c213801d004200045818ec11e3e4094342868f060a0d5c3b6804115f10146000890b003a0084000805122620b3c052405180022c4400e800100a22c0a020c455008101461678ec11d020d62020c6190c621c4c2988355072100860108041008f186c16780f902921a1436482af1c66191c20282431dd100860008047004230148c18b5e809f0c1c5764047847a010600e804704d201046b187251bbe1c8c71986c90c360b3c0a582b1055e05243238649011a14640f581d901de179488f404983b21ac435986bf0cf2066c1a280ae808f010400e8d630e4638cc0008df915a101060008b0a803b00040108b18800300048808049003a013c029800100420104783804105aa0bcc023841d0b661ecc18640478082011c21f861b041a17c408e8e5f0f6638e426b85b3167213dc076813900ce064c0db8b42808f3c1c16a843f008e17c4028841d07ee16cc3068501052e2972028c58316a620f44208df70c2a4b6c32285b30b6e16fc3b987751e6218346ef8e1d0e221b8c59c84d70a0205243a88515011e108c51883f90375011e16a805122860fdc5c84041808e17c405f8e390f6616cc0358d631c061c9407c84eb0082064c0b6406b808e0bcc044806b016d02fe05f8d630e4a377c7718d630e4a38746ef87230d92270c167861b0562052c2698750817f26f409f8a06816f260c4bc861b059e03e497040898be2)) (q (ReplayFast.packedGroup 6 0xdc21b810f124603e42e0814d0d121a3c381876d038246fc4a78d7712b1043e0568e7912b100de01b892281472d840c48b5e806f25cc353906f12b1008e056853b0d16429a010ca750146008c010810f006e048c15d8ac0824703cc6e84037804600dc087cac3004600840518b0f021e01ec72982bb00e1043e2c28ad48147008c010802f00022acc07882db1cb9008653a810f01460c2c0108b0f1236048c0aa89668147028c0108023030e00dc8f84187830e0aec60341879726389c5aa410f80422c2c0108bb0817f413407c82890b7a1c5c5c98b751d5213745c88011159d028e02f8021817e008201bcdf50f9d00860118187004200dc05186690872062c8ba81930336043c594419b81f241dc92d8739056a42045c48b8300822de20c9d17502aa440483b873903261dcc7178b21159e2c7c37b8b2283270bdc16486151eb210e47528e1d1bae18c42d985310c12182c1588b8103a6202c1ec40a38046028c8c380ed0b85043e39c81e08147064c0518f4f021d064e0aa8e73164e41042f08dfc814735b45944037814619a421b81030326248407c80371d160a342ed85ab0fbe45d410382091f3e255c6188c9506fa32220c9c15511f5028e47d8155014500860108ac28313439483b925b16922cfc9358b5a8043061c0c48437121e00840c5c11d0be23f7c7a0866b1cbd008687287f700422e5c5fa822520ee1cec5f383071a51008687285c124b61ce417b82c9253e00845c2418981f201c47a7821d181d061e047802f02aa03ea0abc6f716cd05562e08eb71dc504de15d866882230a544d9407b886e29c2011c11100450026004818500f504d6898910120ee2ff46068dbf17cd04a67198134822304ac442410fa1022e5207dc00115c1013621886150002159c37b83171f0e2d92011c023017e044409180fb05762654026810e8247000449c82bb11e5044601180bf01f626a435580b715760a24566410f83522aa205bcc05016e2d4207dc02300be02fe3348ed7017d03de2f084dd09b20c5c3ae40c180022b7205fc2bb004d028e7a7897080e317042de8c0e806f24c48408920804700dc011805f0d5626a2026c2df14e608a2011c071009a023c011899c811f0004559404d809a008c4d7803b135a461c0768782807707dc9574023823a0b7c011803a809b00044d0800115c2055c017804d00f1022e8a6835a80f3000456f404d809a0b247218ed480e323ec01388c51c8a112c03c890d1b1a242c2dd80711bad01e6722844b1b1a25d48c2897280e31dac3838ed0806f00dc5668b0f21022aea02fc00115b500de01b805f06a2019617882f680bf243c1c788fc809b16ec754403780022b8c5629081156500d65de8535175500be0008ae2804f000447f4017a02a2b0a003c1870245000605f8035059a00dc0f187251bbe01940a48035029600bc076818b000e03040d587231b2a359411e87270dc61c6c364800102a60554084840b081a043c088808b245e005c013821503d6207c411861c804f022c01787e50fc229bc0138a76802f001c0c580c1010200dc0f1928d0e4a377c00b814901da00d43918d9502a604249178155017a09b40a580a9009a041c179902b23fe017c047923480bf00dc01a81e30e4a377c03287230296062c0608f07002e0524076826d0d920bcc02f86fd04460ab40f58a7c80cb001c15e804c80bf013401b81e30e46365401a8d6500ca2b52026c2f30586062c0608081006e078c3928ddf029203b40519231006a001c08387270e361c8c3648d95000206ec0c1804d0bf246b402f91e900f2099c32982230c260bd4157405f8102074408e85f9234246bc03882c91bb208bc02f407189ae17e42158153081a18142d980790ca5013600380c103060bcc0c58017006e078c3928ddf029203b40519231029602a408381bb05da013404091ad23d207440cf8507095a0bd469982ce809b29cc0c1808123de46b444181d1033e08bc11684f90a8a125c107807103b60fb419f804c814700dc0f187231b2a00d46b287251c3a028c5694065806e078c391803505aa46cc05e80c11b2a35943928ddf002e062c03284d524ca052c56480a90489030617980f7018203ec3d785a88183062c07b80c1023a00d401b81e30e4a377c17980fb0b5208449328a211e0e081451640fb800e0af407bc03703c61c9470e80010546028c51540c1806e078c3918d95006a3594177800080f33b148904065857a001a024c08103a100d600b8037000200d480c89af1356001c10a82bd131500d60c58007009200dc0f187251bbe052407680010e4638cc8c58e1d002e0bcc05182a3020e1ea44bb89b1135e023c918803523fd0126106804880bf46bc27c81b70cb1012600b899e800f012401b81e30e4a377c3918d95031601e402f806501ee2af43ff87fb0296052470d903d042a00bc076810f0222022c32d8007246219cc3408ab5015e0be406040f780ca017c03c8049006e078c3928ddf0e4636540c580f71e0e052c0a4903d158602a407680bd010217e4145902b24621d9c55c8ab707162ad207bc05f006e078c3928e1d01462b0203cc1e914320a8c0004065802e267402fc03703c61c942758ed10001012601b81e30e4a377c3918d95002e062c179805f1aca01940f48f070292386c02482e501da04240408139082648d2032c03703c6) (ReplayFast.packedGroup 6 0x18640af830718be4a0447b415f8ef641dc5f2888712962f7421c82491d8606a204dcc0f12e22f8c3348739060e186c056809b17f502de22e80210246051409f9077005a0adc0af8a7b1556186405b415f810a03cc5f18be50c2a21bc85389f10d0a44c41b34123827e496c0a29077005a117401082b712163a3c225925b01e6057c7ce86ff1c66021453d8123226239145578df9066a2a3a0afcbe31536418c05692d6828b41bc0168af8827f00b403c40cf877a0c1c9738c850aca1d64259859a81370ef47e786ed070100b6000906f08ba008401682b908ae0af4334809b15fa3b542888941010a2e9204dc45d004200b415e8669057241bc07884570a223b5400088ff015a03cc78c814500022e7c75f809b063a44c45cd4085860e03da016c45d004241bc01680cf056e41dc09f808502be496c55691e4830f0354628415f830e0c6c29d82c6810b41dc75892bd05aa03b492d8133010a2fc209fd0770cd22f9c5fa830701ee25d492d873b0abe489c60640f781e619343cb40cf805a00048378afd178e3ac44a0925b20ee2f049358ba4805b00b406785b91d520b2417b40cfa0de00b483b845d00420adc067843924b6092439c873b077603dc387823a81ef2f345f780f717d5033e334907702be157c57d80ad019e44c41f0813f12da25340c483cb1a95033e11d80cf05ba25b211dcbdf01362f520afd07707ea3a3c2258afb02be243409fc0ad01e6051418c402da0de00b414040f180022b62016c615000204fc90980f30ed61c1c11d802d20ee03c211dc001126a08ec83b89328503000443b887920de0a34124907701e2464c140428d80020a3449f404180822efa1b8c6191f1208ea1b7c24902ba034c14043679f9e2f4a1b1cc6b2602338a1aec11d04f90d6e0008bc286b300045db4351800227921a7c10b025d0d2615c8020868f276c4f389d913ba1bdc4f2433f9e923e9c5b643378c360ac2016d2130ed61c1c01691e6866b03cc30a8fcf0d0a1bfc3b1814d0f2e0df43a842c78b720b1a097c4271d8203cc09742f985f2276a016c0ed00590ca61e2866886470004436431d800227620cac5bf0b6e108c0ca8ff285e747e417942e581e60b946324085884a16e433485370c6a1dac3b487070e360fec1918ebd060a256416a8a3b010a10d41f8851112c2111c18e83b125620d22191c08101064af407691870646293c1498b7a86470c1c1b185e317090c6e75888f886333afc4f942a98a72084c69f8307149906a61dd83e10cd214dc15487630ed61bcc6fa81a913f10c3615b866886073e74811870308861da43184041978e2e8c5db804117590bf64a0893f126a24cc37b893685f3276493589e285df0bbc49d42f585ae2e12179c921051224c2177c295159d0bae58e8d6085cb304461b408993ce02244e342dd92e2255c4ba809b12bd0b564b9818712b103d630c80f482472664557812311ed0b3e15a912316e10b364f282dd16dd0b2e16d89a0856b443c15a42c7a2de3af215ac2d9138d09ee12a827a835327fc0d48f34855b14d43a842a3862e108c7f9428da06e2b82078c07501e227644ed861505190a3e2e08b44830f253c47c818720c50a360c39212851725048cc893e850310e47cc4127884a049a031c0011779018689784cb220e018c030427596a20a5448d42459b5215e2117c03d23a108b60008ba884530004520406180c2370a10ec4af1b590856295865084231304272420d8a52362c1b381e4840b1314266860e83d3072c7c982751b5d078e0f381de83c312bc6d541c18b5647ca001c4c109ce1b4c00141bb952e2f2c29b8bcc836f108c19a415d823205720d4c28113f1066e4ed853513c9064e5fa82db13f5062e29b853b17e1049e2f0861508f103c65e1807513c902fe89289da816f03cc83687630ed61c4c3468707029a0dcc3cb40938b7224f2044c00113c212fc4ed40379bf20b64049402d887237b2013cdf905b20222010c021004e00b41cf808e804f009c09580f1173900b60388020804f009c55d818b005a10fc01081e7061600dc40180810dd62e0437c4037804e062c01681270042079c162830b002200dc0cd828504262b3a016c1270316009c01b802103ce0b1400880b7207602fc0d58faf1006020407682f704e6064c6dd905f23ea2c2c2f085bd1da21c5c6118d451aae00b46c04193a3d202ea05fc1270042079c1628011004e02fc5ff821314b502fe14e8a24816f009c05b8021024e079c0c5803724e63ebc04082f70592064c6dd8839212202fa0cdd0811469064e07c85e10b7a1c5c26b804924e5062e0138906824f017c013c0370042049c013418181f231aa022c3e1189e011469d412780e20e7c0388ed70302040c07c812707c2160c2be8c970ace24120c0ced7030106260c4896d0a76254a0c4c5370a72255a0c3cf270475043e463901b11ad009e010810f004d05565cf83071751043e76b81e7058d00de0108037161d01c60f382c4806f079c01b8ed700e245d40878b61169241dc92d853b167e1cec2af8f4c821f3d641dd91751dae03e488090770e72043c6068bf517ce2ff429c8812821f03e401185c117e238645e740a38a760e12038ced701463b5c07c807124b6043c35390a7181e1a3c3b691be821f043c8728bf4821f43945f98bf11da23c9c7314037806e043c6f98974821f)))) (q (q (q (ReplayFast.packedGroup 6 0x24c0708071026e41bc09a85ff0142477c92c81030bae0fd483b804d2486104c328856501e20bcc2dc814501f249446478379190d051648c91051229044614f8110826b024c0708071026e41bc086c425026a245c794895681c3496c08680e10126007c09484371de2115c160412980022cd44f1893d241e394c1648b371d6a3582086c01f0126440408640e181c200040388a6d0126007c0a281471e9e04a20a3c001028e0a7c1528e9f1659051600f8093000217fc08689b5053e232a086c0a100023be4175409380e20c34038801f24b200048378a6d057a024c155810d09ae13fc191887710d221c418b8307077a108c30c92190dc20cca049c00115be41bc000807114da0af400f809324b649640008425027e051c49f89370b7205120a3d2590032000481f82a51d620b24153887717460d0452283ef06c104fe0008bad1d6224d2049d25b01c200040388a6d057a007c92c8425027e24fc49b8093028b0d5c30c836b0d0a1bfc3b183fb0c660df40a5413f81c200040388a6d057a007c92c813f06a2277475e835706d61bfa09fc0f30002007c92c8e8f02ce490c83b8449082619442b2829516ce4b9c5b141239ca6420c1438abe81e33ac48fc4071824600440788070826b0a7c7588b468253000492d891281e3440409a812902460ae407880ad003e4964835925b027b25744b8894b0c3214ec1de83ac826b04a409182b901e2007c92c80f31ca60a9485385b30d0a3e3c8358be324f62f4a094c123057203c400f906b0252496c0569259121a24040c6890482530a947588aee8247079c78c82c281e3007c83780f10246440492d89548247394c2d98f8f15f103c6078906f1d62496c481410d803e496400c84371e1d03c6070906f05722bea070d06f01e103662e08a3b169503562dc828e816f0be44f040a39eb20f843d08f8f0c1e176c6f583b6810b178c0898576809703541944041834a051a01dcf5907c241dc8378437003e0aac2f68d8d089219442cb83431bd611ac0b382c30df2362c2bd847d0a16060c242402f86fa337a016c2ab1f5a17346e38640803f117400f802080473e7481187030886412200fc0b7064a00bc016906f1eb20eec00f80a3056e010488083e10abe008c18382a500762ab46a1403b860e108c5fe8a7b12ea02b40424023805a3d641f09101005e0adc05b842320de0eec00f80a3004610dc4fe8bf515422fc45f68619031603644ac803b170a044c07085b304c618cc7d781330ed6296403386e70095038677586090bbe2e0426b80671ee9036653882f5207d02de22e8021005e00b48378f590776007c05182b70cd241dc1f08bcf17ce2f5c056853b015718641d6401f88ba007c010408591b635aa00fc0ab20ee028c016802f20de0adc020801f0e1e3d641dd84370cd202b488083e1016e185429d8085075a2f444a292af097e2dca05bcbdf17aa14e41ab861b0705007e0168f59077600bc837907700820adc05580a3004602dc18380d92202157c00f91971a85007e46b8a0d14f635ac29c80ad003d036618380f30f2e1bfc38487030dea1a3c3b4910107c2036485382ad132d0366506875b140102de4f9910107c227bc51d89ea8157117401080e101b202ac0518023005a00bc83782b708463d644378903255e04341f08615016e3fcc71783170ee62fa41978a9c816f2df456780b7151904365f7819317060f842f481130c363d145f540e1804641bc4d240d9815641dc0518023005e00b4837845d179627a45e68f5900420f8415b8bc9152e02de12380e0814737cc0164089822606da042ca71016d008e016802301120214487408988ba0084017802d004602240519077220203cc7ac83bb056e2ab41818af0814710dc6ee813481131b44011c02308ba0082011d131005a44040178d8d089641dc7228f59077610dc6ee906f056e01042af8023010a240c4868901060e350c0c4853511e902167ac85d301a60572011c427011203cc04280230cd10216334808515dd02265728ac907d20c5c57940419fd61d64304402f805a37cc020802e80f70fc4124404188ba0104010404d8eb212cc2d24041a0de0004016807b00820134880873920ee036408680010246185409485e90226028c5cf8089176504a60008b6302ae2b3a091cba3177e2dbc7c68bb6821b0d1c4f040d997322eb45b289db05462e9a05bc14b0d0a1a3c6ca876d1dbe02da044c42323f5013617487f2808301ec000802d20de01040268089127e232c49289351276028e8e482ac811300b403d8041009a41bc0868001056a40fc044404d800210dc8378ef1088e0fd406c804d127e232c49289351266185476f8423027a1a4c169856524320c541d88936809b0004079804d024640843da87b70522028c4be412380020e745b1410d80020d44166903e809b00045b2902113b5010603d8001005a41bc055913120ee3d641dd804105fa24ea020c04d000203cc0208615021a14d415683030ec62d8c0948b9a821b109c0008acf02aa2e7c5d985e9021a3a1c3cb404d80022ea45cc8bad009a2e9a05bc2ad159d02ae880802c80f700b421b85f10c1e182c12b826300f60474791827d038e02aa03dc00111fe01ec01640a387ea14047dd8331193500b622e813f069211740168020813702b4051402d816e048c0a2906f027e41dc01682b70136) (ReplayFast.packedGroup 6 0x365470e8f9508662b3a070c42108c61c8c3928d951bbe3b044768f95118503762f6907b020e39ba06cc0cf0585035630c8e2d0e461c943648ddf1c3a05240a58e4f0c6203b405485b303e1033e15b80c9a02e23fa063cd6305321c92044c0010111028e87b820e8113007c2ff802515b600042ff802520322b82037c433078e384a023c02500e100b600f8ada804b0adc0128a7b056e00b453c40458d9a06f466d402da0320112012c03b004a00b445b88b9008e39c45084047804a00b49378b95003e300c01d8f9502260b5c6ca8e5b0e4603b4941804717c500d615b8faf0102097c6ce8f9301ba035c00983ed1b9500b6012808924de00b4012842b08c61c8c6ca806e805b00d4012c025014600ec15b862924de0bdc16489ad0c322b447ca811310761a4c72d81d31bbe03b40a592651f5e04cc05492fd15f230cc2a59128804b028c01d802d01fa49bc05f8025115a22bc8518a0a804b03f4219876b0e56117c4d682e3023238ec0b1811f06fe031c4438889004902fe05580b79ffe2b3a055ce09086500b6051802c814b03b43fa40a3814600ec314926f014a186400f87f501da3ebc23f8293133d029600f89a88147406401d82f7059249bc0a7801f014602940768faf0526015a052c5b90c32479c37f87090e061b2434787690562439c0a640a3803e2b3201dc2b7007623a480b803b008b0adc53a403b808a00ec48640458076011480c890a8137032c115841902c5024e29b80758be63a5a01dc03b00e9022617b82e3135d02160028cde80eb405c01a406f9f2a2b4a01dc03b00de0bdc16482e3014901be74b87251c3a377c0bb404d88662c22025c1b90fa5011600f89068077007c7588b0a806b007c586402d803e2c2a011cff91c59007e01184371bba007c01185ed086e013401680a101463eaa016c023086e007c837804d0686008c0168437003e3b9c13087a105560adc2f6804d20ee36347ac832708920b847d58dad216a012c0f44023805a013400f906f0046115c30f82b905763b5c09b82771f0a147c081839f216a190407c80c9211612e4830857a804700b483b801f08d60134837803b0142477c0228075006a1ce412487e7077601bc0118b5d17c62fec0bd8a6480df02845058b571c3e2f745678bf701f2108c1a28113062e4b9c37f90790e15008e01a82490776007c01687e70e7201d4837804d0076011405091df20ee11ac29a8023138227c407c8302804714d406c806f01f2008c7138b7680df2cec5198b4b09c201ba01ac075005a007c01d80a123be021401a8970810b007c016803b0142477c03a846b010a27044e9828711a9021601a891f1c4e24ba03ad06f003e0134016803b008a02848ef907708d601d439c80930112387c5678a0d17be02145fc4089812601340169077003e01d43f3850f0e7241bc01d80450142477c2eb846b01d235540b685bd08d248dc59e85e30111024e01d85d720e901d600f802d007602848ef85d720ea0bca022caf90bae41dc08687e70a1e29240228a57053a2d1a022c0d51aa900ee0169077009a41bc15b8075012600ec39c8249077619a458b853b015a18641d68b02807719a401d8669015a157c02282e512d5011605682e5129604f418383cb0089024e03a802d056e41bc83b804d01261ce412483bb016e19a458985b9015a14ec04d80ab17a102de026802d20ee41bc15b807501261f9c287873b0abe02dc33480e9055102de0168249056e16e429a8d570cd2098c05681870265024e2af90770cd247b4049896d054a2f7a049c5b90a76394c2dc8371129101ee4a6901316f101d68378af9005a41dc00f846b009a41bc21280750e7249bc03d89f717de2f2c5f48acf062e178c089870b0dfe0a4c8f387d714a501ee8378afb003e00b49378425056e41bc83b804d0b7201ec29b81bb151a13742f180f480f701d4026906f005a0adc2af90771aae098c7b58faf1492354203ac04d20de01d44a98eb117dd01d601682b720ee01348378afb0b723ac42af894311e2137429b8d511ed6355a01dc53b0a72302201ac0f1024500b601a8df3006a115c76a8035003e00b4000803b025210941758eb5059209e400089b5207e244a01dc16705d500d6160802d806a024c15e801f0c3e115c837802c806b01d4026801f20de00ec76a873900f6092422483bb006a0aac7d58f8f0f4236b41318fae806b00045de8bab06b600d45da8ba106ae0c5c18384230e82408c706856501da1384328826d1485024e03a8078807700ec83780750002007c0498acb11fd024e0008bab127a40fc152834f1d820b245d080670d1210d428883f10e0611243cb8653060a4b3201dc075009a000400f906f15be10dc2f6834320ee063c01d89e1017e066c6a1407580ea17fc026800120de024c067807b1dae02dc1a840cfa0de000404989db009a278446580cf08ae0af42888669017e03da067c00106a2066c163409386de41dc00f816722620134000906f0126115c30f82bd04ee11b4334851f077619042d980cf015a038429c838515ad0386000893b02aa03da067c001126a0a545b24093800204fc04980cf24d614d41638932819f00041ac893f1b7e2e8a049c00105dd01c60f382c2809b496c0269101003e024c05080e123be01c409b925920de040c1fa90770246255448f895d129603e4067404d803e)) (q (ReplayFast.packedGroup 6 0x25ba015c00f004a40646054025800200ac012843f004617c430585b3245900960078025056e013a012c00f004900ae007802b203202ac557402b856e40645e24025a02e2502011c001004a00b4023803b00460adc01580371e0e267a01bcdf90ee638743a8853308660b6430c84210bd21dbc1e390cf0fba3c1c01b81bf132100ae015805108661dac3958f071c5a2322011c2b700462b3c6fc82d90ee61de46ef8ea509d63874395875100d6381c076842108ca0ff41dd830506ee14c419b814d015207cc1ca8a9e80d737e43b98e1d0ea23a946ef82d9056e44f419b88f503e6052a011cd090045018e3f687ef25b900de6fc877309d60ff417d8ea51bbe1dd416c85e9067216fc2db8619006e1c440a6816b066e089c04a8033022a1982011c2b700c601ac01188fc80d70adc034d01711d9018e30c85e91bf20b6486787731c3a375c219906d0b6644f447888ef07ce0f343f14047801e018c02380b7141d011e15b8421008e02ac7ff899a80c7003c03188b3116a405c445896e80c7342415b800f009f405c05588f8805b003c016804f0056018678389c6809f0b3c5b8908d13cd00b6007802d004900ee0158ace805b00b4015884d109e405c96e8924805b21f443d901725ba2502012c025001e00b415b803b009e018432e8ace80c310ac15b86190fba1974028806f08661d8c3b58e330e5647147b8845f139627342b2833b13910146783898e809f01040268df90ee61de470e869908663b7c505404d9e0e274a020cf07133100ee15b803b0856011c0208691141d010615b842b0082011e54a80f113ad010630c80930d22266a01dcaaf017e284a016c00f004a0b3c016833f0ef21a647b08b6d1dbe278a016cbc516e21a444f34025804a1eec80c8b6c804b1eec007803b005a009430c800f00820b642f490cf008e0dfc91d8ba0808f003c145893c80832f141498a46805b003c016803b80c619745e0402d85860094007802d05b2422420f842b00a224f2016c183178a250421587dd175e02040164025801e009401d8023159d00ee21684630e461c947198e1d1bf210cc58a4025804a2b1415b8a6a804b003c012842d08c61c8c719826e804b0adc21684630e4638cc6fc8ae2801f000401d8025001e44fc1308263056e01043a9872d009a45cc0ce85ed1f7e49fc17b8e490592031408487a902a601ac6194041801e00ec15b8025227e0984131819d0f2a45cc2f6843f1f5e4a0c20b8dad24e2085444980c4807700ec00780cf0ea6201c396403b803e2b6c57080cf001e011c01d8041008e003c2fc90f08083010408e85f9009e09ec12f82c9018d013e08e8fa3010601cc883827f04fa0b241118253013901062fc8041087e080a023c01f15b600ec023816f109a21dc03087b4808f00ec027804680a7098c1308133194e4474196404f909e3ffc3db404780d217b4007843f008e00ec00f804f0c1a16cc13080dd00ae0b9c02991130371014e0708658809f00ec173803b0ce2014c034800f008e022402780d48113173c0cc404f8ce2013c12f821d074a042484a89a0809f19c404489a10c32013c13383a504460424711408981b2013c04440dd96de0d4416b80d480a701a401d805281b3493404e404f81da423402740d596de42341a8409d8c32022415786cf0e561a6472b408993c2276414c83cf0e4a434a034c03b01122db47ff89e280c30b5c030404f809e271a023c03b05ce011c2f6800f087e0a8404082c3030607440e5928d0a0a13cc900917f0c0239bc13182550cb239a42b986ca808f00ec044804717862db44f18a6d05ae060c030c3011f2900ee00f8adb15c2018400780cf18e617b4210803b25ba0dfc241848b0a1501860078f5f019d01061318eea807710fc30685b31e8500b605c8ca8801f00b406e803b00c21d4c00780d505c2095c020400f81ba018431482b7005a007c06c800f120e003c01d85ed1c72007c07a8a5d00d2281a007c0f7007624343a9801f0bda38e44a3800f1caa3c3c1648411118a0f4448081130e5e0f0c1e489050262240a007c781001e02743c840f7807617b471c80f501fa01a408040f58ea603d472a82c91ca603cc2d9878b0c12088c7348de681eb1c0400740d981ea405c474407b8a6e17cc6b1406181ba00ec016806101b20374016807b003e241c00f80f717220a4452e40f7803e2c2400f8057056e084c07ac01f11e603dc54840d981ba00ec01680f500c30b8406c804104aa095c4358061095a0d8a07ac07b01ba0adc80b890d084203d4474407b81ba00ec17192950bda41ec313845120fe183c26281610af501a6085807b00d204ba080d013146d03f600f89d5052211fa06ec01f01922b6a06ac5f902023b3c8d0404da16a0c3a016c04d0bf200b401d82e114e6194c312862701aa036617085f90c12183c12b91e081ab041c7d2402d805a0b0c47f818301aa2b82067c08915bd013600f80cf01b200ec586804d0b66007c727876b0e0e1e4c483404d856e3eec007860909e613f406e801f120e007c566801f01ee03f43b1804c81fb36547ca89a881ef007c809899481b3007c56d80cf819e16cc06c922d07d6235c7ff893081b3036401d80cf0b6617b483d80e107d62432070c6131c15033e06c803b0842033c7dd8609001e13cc27e80dd01c2405c48680f5918a03c623187230e4a) (ReplayFast.packedGroup 6 0x1a403d80891ac61c8c8c18d9501263ce43ed8e7b0f7d024e8c1845d202e162c490408980d2022403780831e7204443de88c680f7028438a91df059201ec048ce7b211a460c488408380d2235c80a89c280df108403490171e52231a026c065001e01347839183158501360378069010601344e28a0f01f20a247a589d7079e40ec4fa404d80d226ac041806f012201a481d905b009a1dcc2758ed113390246041806913464ad42de899c811301a48c189c0810701a44d6407b9ac61c946ef80690769019603d80690616019203dc00f00df01bc00bcf072306005c491407580d2460c4e2406f80d2460c4ce406b884201a480b810e80d3003c3dd800123062aca031c11925f217b421f837f0c1e37ac20b4061a16e32fa02ed01916c100de08c82df02c6391401b8dcd2159016e0d98244805b07e40164059801e1a72029c00f0041014600782c4809f003c15f404b801e0b02020c621044100ee0078898805b0f4c14b402585c20482011cc4910c1007689981a108b2029c36a8022801f007c00e800f0572017a011c1df03ba44cc1cc847d00160c4200ec001001e0ae415e8a6d0046007400782b90a9e10846b187230e4a377c275814b01522ccc2da8355060a1c4c1fd861b0b660cac571401d801e0ae415e8a6d003a008e6b187251bbe499456c401d801e0ae4060800f003a358c3918d9500823e543928ddf029203b415c8023087a020c7918ac48047003c15c80251ac61c8c6ca87251bbe05240208adf1f2a1c9c3718023007619c45b183cf005900ee00782b9057a29b4012801d1ac61c8c6ca87251bbe052c0a4804115be1164011803b0c3e015405487290e961c9c3718cb1023a17e48d0804b02a22b5c01682c91bb20ea41298565216a0a5c2c8402d89ba1084016404b88b23c84077831f0a8d0106011800f0572268201dc00f00460ae488c402d82a6100c206833307f2376a012ce15003a003c15c814901da00ec8a080231ac6009439189e7200a2dc2012c00f0842008c15c80251c7a0182011c01d0842118c3928ddf0296003c15c8119057a29b444692fe803b003c15c80c8801f007400f8b0d001e008c00e8b1a80470004011801d222d00ae0fb80648047008c00e8421004a2b4a011c01d15c200dc01140259d2237e2011c025003b008c00f800f161e00b4011801d00560104007801f0132007c8cc8b0a808300dc00f8b0b101e2b32015c02b003a008c007801f0132007c5858f490ef2241c95689a88057008c00e86ab003e2c2c2078906803b0074016402780022da200ec027003a07dc015403582e2012a013c023004e0074016801f056e00d443788f2804f008c013814f003e003c04c8090805b008c0164035803e0adc4798995056e007c3558a91084e03cc3f1817d0671009e00f802303ce0b0c3dd89a880470004007803515c6000401a8f050046009c4f182cb1ec1009e02080231e0a00d400e800f04ba018416780272112097c214805d0639008e01a8041004629b400e837f01b6108439d8f4326023f9a020c001019200d601182b7003a003c02c8035008212747e49019155e07dc0288fbf1dd6014c50b4041856e18640278041014a3ebc9418a1700b63c144c8404f856e07dc027403580b2008c00e8063056e00740078037152a00d43f14063856e0dfc01b80350fc6285c0318a8b1526016e271812680b3008c15b800f00b229f4783898a80b3008c02c82b7001e29f202cc0230d560adc6b187231c6637e4034402383ce008c16140578346016a011c0230057003c34f4023804600ac00e800f03ee108430c8de90b722c62026cdf91eca0132027c01f009e0144280912b223a016c02b4051a1e218241318fc8809f10fc5c0912d0265008e011802b003a003c17b82c905e207dc7838f611359008e01581191ac61c9470e80230ea100ae80b800f121e079c161802b0f76405c78288c905b21a0a011c1e7004500ae35590171e0a231200ec01f003a2c34015800f003e0074587402b803a00ac016403f8002277a015c02b003a007c01f8a0305b6013c8cc8bfe809f007c01f801d0056013c4b18a0300762b3c00f82b7154a17a416d889d0c2a37e46fe87731bbe3a9470e8711066e418c3a881d503ae07cc0ca814d037e2f62027c01f10de280a01fc2b70056007400f803e808f273c3f5892c807f29d421987631bea26a2016c01f00bd00ae00f801d0f76017a00ec01d01f60074007802b005a00fc6078c0d093a3ebc94180e91db100b6016802b003a003c01d8421007e303450a8b9705ae044c72d872f01da0f3c9418be6807f00b400e9116805b00740078b1b00560074589811901d6058c05e83a701962c12015c01d004b358c3928ddf1d822432011c88d0009007600e80c1005600740128023007600dc30a8f070f72282a015c01d0182008c012801d056e3c1c210802b02b2234a015c2df024a058c8c68d630e4a377c70e8751000a3b0447a401d804600ac012802d0f6616cc12b8dd71e860cf43b184050592007201dce3d04c61eca016c00101920adc21080ab1b823f9a015c001004a008c015802d056e185478380370f7201ec4cc4037856e047416f8a7302c6463485c825504ae04cc1b1805905fe00fc0bf402d804a18543dc8ade8057009406482b7202e185448580750a6e23a2012c0250046003c015901704ba))) (q (q (ReplayFast.packedGroup 6 0x9417b802b087a212401b8f39002e067c13981dd006220e46d98dbb07262c2c8fa905f00a900c60e891e9095200c201bc01d047a00da015c01d233e00da011c01d01023ebc0038035170210fc18586eb0df1007600e80471dae005c512401d80de06ac003802500760bdc023839f003a18ec011830b2076143c0dc82730175008e03781ab000e00ec023801d0c7600ac31c8025073e16bc2aa800f008a008c24381a70372142421f80950081008e083804d000e0094011823501660e240728474803b06ac003803b00de00ac023845900e6029c00e4073800e0094023839f02f206ac01d88b080df0044023406d808e012a035cd5d0175016600f8001230628fa004c009194d008e0118059049e09346ae806b1aba08dc63e800d049a4754636406b83d6309a02ac5bd1a3e36446ac8bd8800b00ac003800f10ea001c012800500a900b60f6806b048200b2035c1f91889019e035824100cd01ae62581eb1a25015602a8cde80cf21fc63d402b805601760038025073e0142015c02b00ba003c00380d10e6e006c423406583ea468a015c0550055017602a8007004a01741e2800f000e006c3ef405d80ba001c028863d0c6e001c053883080bb11d4003800f1092077202ac0070abe00941cf863b0aba003c02a823923e600348ea884680ab015400380250abe0e7c31d80ad0176003c10581c501f2130a02cc15b03dd0156003855f0c72007c02a801716fe477c0294055800e157c2ae800f04d208d40038025073e089465f404d8002201c0238007004a0e7c0b78175017618ec0b98cf5047e219c8614047800e0142022c07300f500de0038faf0102224401a8f932386359a01ac1cf1cc2072a015c0071022009653a8001002e29b200cc1b5042100261268ce2800f003c00b801f1576001c3148064800f01940038017003e0d34033920f02c9001e003801f002e241a003c065001200640408b811f7e4a347d780110ea649bc0508651000e09ac2eb8bb88033005c00c834d0041006600b801f1576005c004801f00222c343dd8025002e007c0338018804b0bdc07580250012005c00f802b0ea62064026402580ca00240088629003e009404140098576005c0298009003e005c5864009801e1c6401b800f0142007c00485ed0e2a41ec1648017003226f481f891a80331704727929f0ec636540234009806e003c00f8019006a0b8c08f800901fe005c022883f1086030a022c11f0466011406188a10512216a022c16f0baa11d201ac00f003e005c0354019806e003c050801f008a0b8c0368019002e207401a90a300ba015402c803d0c5d017602e88e3052a28d202cc1e10f32131c32c40558372482438290a3001602d48fb820e80330b8c01b800f003e026c00c8017006a428c03e850f00aa473402e403582de00d202ac0930c5d011600f8045011100de00780a1006e3eac21f879522e6046c10281ff026604ec20c81170c2201546d6806f096208341a5834307ba083c00c857b0922353a02ac43f0276045c099800f1eba1d3a01bc00f0142007c04b82e104a213a453983a909a200dc04c80b5017202c422d805500b21344007857b013a3ebc0738320813b134487f910d00f50266007809704a2028417083a909d2134401b85f9001e02647d780811b4a4bb442480cc8133134433a910d01ad025e00780991f5e020404b820711223e4a04cc00f003e0bdc17180838112005c04140978626003c050808125da2e043288fb71b2637ac0e7408381062d441428b8e812b08d492985ad0c1501de2798e9a80eb01dc1af406b80d609d4592406b80ea0a7c0354093807a06e2048c891027101be21f806f0c12182c4058b80806b481401a4089802e128a041c29d210d01ee448813280eb025c496406b971e16145024067959a0b5c4d44065802e008202ec06914b5013605080110bda06c421f913f22e643ac71c8fd10ada164c2cb801500d5005e026801100ca003c00b805d0142477c04a405d9e0e460c02e8b5e80cb0134008800f00d213ba00bc421001e005c0958065227e16cc77486bc802f003c03380170142477c38a82c90121005e007801700cf0134007806680d710fc08d805100de353c051821680cf01a422e8067036202842b691df00d644fc875806f00ae00443e8406f84ca08bc099406b80de0044041406780ce01a4015406780ea0044035404d809a003c0448d630e46460c6ca8f9521821084026800f00f602248c18d630e4a13ac39180930e4e1b8c70e8ddf0d92175c04a806716ae40645ac40959ac61c8c6ca8f95230641049168b2880cf1084128903b04460acc5ae8b3d09ba0f3c0a480ed1f5e04cc28780671fda3362049c0a1227e1e548b985b31bd60ffc0ff928a811301ec026800f014210840348089137e3ca45068f39159e0a24505913f087e1e548b980931f55022603d800f009a022404a80690132027414489ac813b3ce44cf409980d2267204ac06902da025450889c301f20a749288f4b130e02a41dd926c812b10840348f291c9e1dac395870708c2117c7ea83bb078e26dc18282311375022603d804d001e028489f843f0f2a45cc0ce8fab0112024e0508deb03fe0aec08d8133027642d441c8e7f0c76200c08b80c521520f12044c04d014237ac2ed8495091a124c2bd81ff023604ec02881171a9e0eaa03dc00f009a) (ReplayFast.packedGroup 6 0x52000c0010026002401c8053001e0414073806080270074004c01300a60004037800f0416029400b824f0486002464a8d2f00e2039c6b9801a8027014c000806f001e082c0528017049e090c00581ed18fe01ec68b4001800230e2004c0010016003c02980070012004c621824d049608fc6298c31038207ba009c009000e00f400940098012001c00cc00f0416002c04240178016349c0f68d568013002400180068013002400ac053108e01dc05d40098c76011a001c00b1125000600080a9001630cc00080a900160142000c015007a003c001819109321aa48e880a9002600244058001002e00bc01a4017811a00240038053006a00cc05786770cf61b643338309002e35442708058802f014c28b858d0a823552000c00f00061aa46658001002a00f40548013001200cc017808d043e02ba00ac03d001e000c0c8847b0d5202a400980091016002c6908d25002a163400b800101a6316402d84891a0d005e0058d21001234942c68007015216941ca822c8007002c0018cb8802b002c054803d00260024692836d06f60df468e90ef1a35004e00780970051000e0d5800f101607ac00480150006000400b858d0b1e352c10c86b702d2004a00bc1eb001202346a885170d5d004e0698c5a800700540f58009011a06ac007880b00a6000c6a884c1002e07642398012802f1ac41a984cf0d6e065c141821a80271304000821b04e21aec144873d0031000e00a81eb038606ac007880b00a6004c37486b10d6a0d4c26786670d6e086c141819708e2000c36e401583d6002404681c3001e202c6878d110b1a126c28b80130ac6000e28b81f306da0dec35690ef064a35240018d0c8027003c40581f300a606ac0e184a71a82342c24d86e90d620d4c39e86b700320a6c10d400b804a0054005806500ce009400981190086005a009c0010026009400a800b000e003c01080571e9e014a009c0130056002c0328027037200c2013c0130056002c03281cc802700ac013857f002600b487f4031804a0054005800700a600047a78a42805b00940058065009100ae012801500160194033402780da187c90e800b0ca217dc012801500ca00240038067005a167410091bb0451005e00580090b3a005a012c00f0206002c032801da1ba014a005c045012a009404e80270016014c00e80f9006d0096013804d010601b403a80251f76182400284fd09e600aa013c06d001e078c04480990146422c0298475001e006c0964023802a02aa00ec069002b01b400a803b004e0074011800f011601ca00ec031003a008c007804d014201b401381af00c500c600e843f009a012c013803f0062039474a404b802a10fc00785f11cbe047413e84cb221a024488340278046011401340359a8616346a0402588961292011c0150f6610fc00780531dd6182476785eb00461324035402380a6003c09c880b046a11d200ac43f00a601f400a86091d9e04e40e48846802b01b403e801d01020114012800900fe021c7e9804f087e003c026863d004618dc2e585c5002a3a540fd814106d20154297808f006a012a00ac43f001e08d411c88250be20d9400a408180fa10fc029800f1f463c8c08c8117004a438400587de80fb01f40408b8080fb020421f860b001e224421f8f3b1f3200940058f9280f709641684077801e214a03ac03b00d9019e029806700ea36f403040518012014203ac06700a602ec007800923e6214c424848d03ca0142033c053108e023c255800f2021015e4f18f071789013e21f80768097202c307403f803a30d2001c1b3000500b60d580568017013c016809b0016003c0528053012618ec03e922100cd00b601f800f014a014c25c807d005900fe04d800b0df6003c052809300a607e46268241186100a661c81f919bd006e764801a804f001c01485b300a6007c07c804b084200fc80e802680973ba40294029804a001c02585c51cbe17c40078e3d23e62244883835c804b003c0538025015600a472f8073a1c212ec9674025800e01cc007804d00a600940d7807b05da040c07c8c6080e701cc08b92f880e710fc03a80a7001e013403981d100fe02b2039c43f00ea003c0268073015b07ec4248fca8053029c00480ad097202c401480b3002f080400b40b3801e0134003804b0c7a226c01a90f0816316cc034805301f2318c632858d1ca62422056c06100a5029e0568dbd014d02b6055800f00a602b4029800f0266202c3ef40ad80c201cc405810501c635ba055c00f08a5029e0c08052811f1f7c029407b8002440a004c06d00f6014c31d800880d3003c081405d871a0e1a029c05d001e023a020c06900a50096003804a802f030400b8040800f001c012401b83ce006a052c1e71069028e0f38874813b079c899409b83ce417204cc1e70a55025e0f391d4812b079c36a409383ce417a044c1e71e79020e0f380a680fb079c12d407b84120092039c185004901be103802480cb07f4012405583b60092028c20f0049013e0f38050808b079c0274041803e2c2201dc00f007600740078007004a0e7c020804502061f7a022c00f04d6494c4234041801e1c6400b80528077001c01290ab219606b49814037800e00940328c74806b041c3c74031820e4602015c1071f01008e0838de2803b01740038051047a008c0088ed7003a02047d78007006a)) (q (ReplayFast.packedGroup 1 0x304c02940038002001c03c4001808a0004005800f00da004400280030052035c06f8c330c72017404b809f001a050c8f18040800701b400c80030c76) (ReplayFast.packedGroup 0 0x230002001c00f805f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27126 : (runProg 6 (evenMask 217) (s27126,get4 s27126 0) p27126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h42 h64 h72 h78 h80 h87 h88 h92 h93 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u24 := (R (R (R (R (R Z7342 u16 16) u64 64) u80 80) u88 88) u128 128)
  have u28 := (R (R (R (R (R Z7361 u16 16) u64 64) u80 80) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u128 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4372 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z1129 94),Z5296,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R (R u42 (R Z2180 u41 41) 42) u46 46),Z5865,(R (R u42 (R Z2180 u41 41) 42) u46 46),(R (R u42 (R Z2180 u41 41) 42) u46 46)⟩,(R u28 Z3056 28)⟩,⟨⟨(R u72 Z184 72),Z4596,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1412,Z5435,Z1412,Z1412⟩,⟨(R u113 Z2509 113),Z7246,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3385⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z4970 u23 23) u87 87),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5568 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2672,(R (R Z7485 u64 64) u128 128),Z2672,Z2672⟩,Z3708⟩,⟨⟨Z907,Z5200,Z907,Z907⟩,⟨(R Z1965 u46 46),Z5683,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R Z2839 u87 87),Z4054⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4406 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z5332 u23 23) u87 87),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z6873 u64 64) u128 128),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z232 65),Z4700,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1430 28),Z5487,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u49 Z2528 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩,⟨⟨(R u107 Z554 107),Z4989,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1828 107),Z5590,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨(R Z983 u87 87),(R (R Z5225 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2012,Z5758,Z2012,Z2012⟩,(R (R Z2890 u88 88) u128 128),Z4108⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1310 28),Z5378,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R Z2294 u106 106),Z6944,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4732,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),(R (R Z5519 u23 23) u87 87),(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,⟨(R u49 Z2579 49),(R (R Z7370 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3560⟩,⟨⟨(R u109 Z659 109),Z5020,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1876,Z5625,Z1876,Z1876⟩,⟨Z2759,(R (R Z7826 u64 64) u128 128),Z2759,Z2759⟩,Z3800⟩,⟨⟨(R u28 Z1009 28),Z5244,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2052,Z5785,Z2052,Z2052⟩,(R u42 Z2965 42),Z4240⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4508,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1351 94),Z5413,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z7180 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3321⟩,⟨⟨(R u1 Z414 1),Z4945,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1605,(R (R Z5549 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2647,(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),Z2647,Z2647⟩,Z3653⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5041,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u109 Z1924 109),Z5652,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2785,Z3868⟩,⟨⟨(R Z1091 u87 87),Z5273,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u72 Z2084 72),Z5813,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u43 Z3005 43),(R (R Z4313 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4384 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1139 94),Z5306,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u43 Z2222 43),Z5869,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z191,Z4612,Z191,Z191⟩,⟨(R u28 Z1417 28),Z5442,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u113 Z2513 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩,⟨⟨Z512,(R (R Z4975 u23 23) u87 87),Z512,Z512⟩,⟨Z1754,(R (R Z5577 u23 23) u87 87),Z1754,Z1754⟩,⟨Z2676,Z7516,Z2676,Z2676⟩,Z3715⟩,⟨⟨Z924,Z5207,Z924,Z924⟩,⟨Z1979,Z5691,Z1979,Z1979⟩,(R u24 Z2847 24),(R (R Z4067 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4410 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1267 29),(R (R Z5337 u23 23) u87 87),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 Z2247 43),Z6904,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3153 u93 93)⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u28 Z1437 28),Z5502,(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u113 Z2549 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩,⟨⟨Z559,Z4994,Z559,Z559⟩,⟨Z1841,Z5596,Z1841,Z1841⟩,⟨(R u113 Z2720 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3761⟩,⟨⟨(R Z988 u87 87),(R (R Z5230 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2021 u47 47),Z5764,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u49 Z2908 49),(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,Z5382,Z1317,Z1317⟩,⟨(R u109 Z2316 109),Z6969,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u72 Z333 72),Z4925,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1572,(R (R Z5524 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2604 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3589⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5025,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1884,Z5631,Z1884,Z1884⟩,⟨Z2771,(R (R Z7836 u64 64) u128 128),Z2771,Z2771⟩,Z3823⟩,⟨⟨Z1031,Z5249,Z1031,Z1031⟩,⟨Z2060,Z5789,Z2060,Z2060⟩,Z2979,Z4252⟩⟩,⟨⟨⟨Z161,Z4554,Z161,Z161⟩,⟨Z1360,(R (R Z5418 u23 23) u87 87),Z1360,Z1360⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7186 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3337⟩,⟨⟨(R u65 Z449 65),(R (R Z4952 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5554 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2653,Z7412,Z2653,Z2653⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5050,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1936 109),Z5667,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2804,Z3876⟩,⟨⟨(R u24 Z1096 24),Z5277,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2089,Z5819,Z2089,Z2089⟩,(R u43 Z3018 43),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4392 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1212 24),Z5310,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u107 Z2228 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u1 Z206 1),Z4632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 Z1421 28),Z5449,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u113 Z2517 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460⟩,⟨⟨(R u43 Z530 43),Z4979,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1781 u106 106),(R (R Z5581 u23 23) u87 87),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2680,(R (R Z7563 u64 64) u128 128),Z2680,Z2680⟩,Z3721⟩,⟨⟨Z933,Z5213,Z933,Z933⟩,⟨Z1990,Z5700,Z1990,Z1990⟩,(R Z2861 u64 64),Z4074⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4416 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1296,Z5347,Z1296,Z1296⟩,⟨(R u43 Z2251 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u72 Z276 72),Z4716,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R Z5509 u23 23) u87 87),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u113 Z2553 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩,⟨⟨Z606,Z5000,Z606,Z606⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,⟨Z2734,(R (R Z7732 u64 64) u128 128),Z2734,Z2734⟩,Z3765⟩,⟨⟨(R u28 (R u24 Z994 24) 28),(R (R Z5234 u23 23) u87 87),(R u28 (R u24 Z994 24) 28),(R u28 (R u24 Z994 24) 28)⟩,⟨(R Z2043 u111 111),Z5769,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2942 u105 105),Z4206⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4480,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,Z5392,Z1327,Z1327⟩,⟨(R u109 Z2327 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u72 Z383 72),Z4932,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1578,(R (R Z5529 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2614 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3596⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5031,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1888,Z5644,Z1888,Z1888⟩,⟨Z2775,(R (R Z7845 u64 64) u128 128),Z2775,Z2775⟩,Z3842⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5254,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,Z2990,Z4293⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4562,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1371,(R (R Z5423 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u49 Z2490 49),Z7198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨(R u14 Z471 14),Z4958,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5558 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2662,(R (R Z7422 u64 64) u128 128),Z2662,Z2662⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5054,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,Z5671,Z1949,Z1949⟩,Z2821,Z3881⟩,⟨⟨Z1102,Z5282,Z1102,Z1102⟩,⟨(R u72 Z2093 72),Z5834,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u107 Z3035 107),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4402 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),(R (R Z5327 u23 23) u87 87),(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,⟨(R u107 Z2239 107),Z6801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z225 65),Z4648,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1425 28),Z5474,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨Z2522,(R (R Z7292 u64 64) u128 128),Z2522,Z2522⟩,Z3465⟩,⟨⟨(R u107 Z545 107),Z4984,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u43 Z1792 43),(R (R Z5585 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2694 49),Z7608,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3735⟩,⟨⟨(R Z959 u23 23),Z5219,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1994,Z5753,Z1994,Z1994⟩,Z2878,Z4092⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1305 u93 93),Z5362,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2275 107),(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u72 Z289 72),Z4724,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u94 Z1558 94),(R (R Z5514 u23 23) u87 87),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3546⟩,⟨⟨(R Z615 u92 92),Z5016,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1862,Z5620,Z1862,Z1862⟩,⟨Z2750,Z7818,Z2750,Z2750⟩,Z3793⟩,⟨⟨(R u28 Z1004 28),Z5239,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z2048 u111 111),Z5773,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u42 Z2958 42),Z4220⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z5396,Z1341,Z1341⟩,⟨(R u109 Z2363 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4938 u23 23) u87 87),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1585 29),(R (R Z5543 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2634,(R (R Z7390 u16 16) u80 80),Z2634,Z2634⟩,Z3635⟩,⟨⟨Z764,Z5035,Z764,Z764⟩,⟨(R u45 Z1904 45),Z5648,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2781,(R (R Z7852 u64 64) u128 128),Z2781,Z2781⟩,Z3860⟩,⟨⟨(R Z1065 u23 23),Z5268,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2080,Z5807,Z2080,Z2080⟩,(R Z2996 u106 106),Z4298⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4584,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1408 u92 92),(R (R Z5428 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2505 49),Z7216,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3378⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4965,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1678,(R (R Z5563 u23 23) u87 87),Z1678,Z1678⟩,⟨Z2667,Z7464,Z2667,Z2667⟩,Z3683⟩,⟨⟨Z894,Z5195,Z894,Z894⟩,⟨Z1956,Z5678,Z1956,Z1956⟩,(R Z2835 u87 87),Z3885⟩,⟨⟨(R u24 Z1111 24),Z5289,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u42 Z2175 42),Z5848,(R u42 Z2175 42),(R u42 Z2175 42)⟩,(R u107 Z3044 107),Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4374 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 Z1130 94),Z5303,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u43 Z2212 43),Z5866,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u72 Z185 72),Z4604,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u28 Z1414 28),Z5438,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2510 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3433⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4971 u23 23) u87 87),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5569 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2673,(R (R Z7487 u64 64) u128 128),Z2673,Z2673⟩,Z3710⟩,⟨⟨Z920,Z5203,Z920,Z920⟩,⟨(R Z1967 u46 46),Z5685,(R Z1967 u46 46),(R Z1967 u46 46)⟩,Z2840,Z4056⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4407 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R (R Z5333 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z6883 u64 64) u128 128),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z233 65),Z4701,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1431 28),Z5491,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u49 Z2529 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3493⟩,⟨⟨(R u107 Z556 107),Z4990,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7628,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩,⟨⟨(R Z984 u87 87),(R (R Z5226 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z2017 u47 47),Z5759,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R (R Z2891 u88 88) u128 128),Z4112⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1311 28),Z5379,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u45 Z2309 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩,⟨⟨(R u72 Z328 72),Z4922,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R (R Z5520 u23 23) u87 87),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u49 Z2588 49),(R (R Z7373 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3581⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5021,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1879,Z5627,Z1879,Z1879⟩,⟨Z2762,(R (R Z7829 u64 64) u128 128),Z2762,Z2762⟩,Z3810⟩,⟨⟨Z1018,Z5245,Z1018,Z1018⟩,⟨Z2054,Z5786,Z2054,Z2054⟩,Z2968,Z4244⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4509,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1352 94),Z5414,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z7183 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3322⟩,⟨⟨(R u65 Z434 65),Z4947,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1608,(R (R Z5550 u23 23) u87 87),Z1608,Z1608⟩,⟨Z2648,(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),Z2648,Z2648⟩,Z3654⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5047,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u109 Z1925 109),Z5663,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2786,Z3873⟩,⟨⟨(R Z1093 u93 93),Z5274,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u72 Z2085 72),Z5814,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u43 Z3009 43),(R (R Z4314 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4386 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z5307,Z1140,Z1140⟩,⟨(R u43 Z2223 43),Z5870,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u1 Z195 1),Z4616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1418 28),Z5445,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2514 113),Z7278,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨(R u43 Z519 43),(R (R Z4976 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1778 u106 106),(R (R Z5578 u23 23) u87 87),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2677,(R (R Z7551 u64 64) u128 128),Z2677,Z2677⟩,Z3716⟩,⟨⟨Z930,(R (R Z5208 u23 23) u87 87),Z930,Z930⟩,⟨Z1982,Z5692,Z1982,Z1982⟩,(R u24 Z2850 24),(R (R Z4068 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4411 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1278,(R (R Z5338 u23 23) u87 87),Z1278,Z1278⟩,⟨(R u43 Z2248 43),Z6906,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3158⟩,⟨⟨(R u14 Z256 14),Z4708,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1477 29),Z5503,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2550 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩,⟨⟨Z565,Z4995,Z565,Z565⟩,⟨Z1843,Z5597,Z1843,Z1843⟩,⟨(R u113 Z2725 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3762⟩,⟨⟨Z989,(R (R Z5231 u23 23) u87 87),Z989,Z989⟩,⟨Z2032,Z5765,Z2032,Z2032⟩,(R u113 Z2928 113),(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4468,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1321 28),Z5385,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2317 109),Z6988,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u72 Z335 72),Z4927,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u29 Z1573 29),(R (R Z5525 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3591⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5026,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1885,Z5635,Z1885,Z1885⟩,⟨Z2772,(R (R Z7839 u64 64) u128 128),Z2772,Z2772⟩,Z3829⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5250,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2061,Z5792,Z2061,Z2061⟩,Z2983,(R (R Z4258 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4556,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u28 Z1362 28),(R (R Z5419 u23 23) u87 87),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3351⟩,⟨⟨(R Z455 u105 105),Z4953,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R Z1621 u93 93),(R (R Z5555 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2654,Z7415,Z2654,Z2654⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5051,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z5668,Z1939,Z1939⟩,Z2815,Z3878⟩,⟨⟨(R u24 Z1098 24),Z5278,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u72 Z2090 72),Z5821,(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u107 Z3028 107),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4394 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1214 24),Z5311,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u107 Z2229 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R u1 Z207 1),Z4636,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 Z1422 28),Z5451,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2518 113),Z7288,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3462⟩,⟨⟨(R u43 Z531 43),Z4981,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1782 u106 106),(R (R Z5582 u23 23) u87 87),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2681,Z7584,Z2681,Z2681⟩,Z3722⟩,⟨⟨Z934,Z5214,Z934,Z934⟩,⟨Z1991,Z5701,Z1991,Z1991⟩,Z2867,Z4076⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1301 u93 93),Z5349,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2252 43),(R (R Z6917 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u72 Z277 72),Z4718,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R Z5511 u23 23) u87 87),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u113 Z2554 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3524⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5012,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1858,Z5613,Z1858,Z1858⟩,⟨Z2736,(R (R Z7802 u64 64) u128 128),Z2736,Z2736⟩,Z3769⟩,⟨⟨(R u24 Z996 24),Z5235,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2044 u111 111),Z5770,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2946,Z4208⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4484,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1338 94),Z5393,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7036 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u72 Z386 72),Z4933,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1579,(R (R Z5530 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5032,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1889,Z5645,Z1889,Z1889⟩,⟨Z2776,(R (R Z7847 u64 64) u128 128),Z2776,Z2776⟩,Z3854⟩,⟨⟨Z1042,Z5255,Z1042,Z1042⟩,⟨Z2077,Z5799,Z2077,Z2077⟩,(R Z2993 u106 106),Z4294⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4572,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1397,(R (R Z5424 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u49 Z2491 49),Z7200,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4961,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1625,(R (R Z5559 u23 23) u87 87),Z1625,Z1625⟩,⟨Z2663,Z7440,Z2663,Z2663⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5055,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1950,Z5673,Z1950,Z1950⟩,Z2827,Z3882⟩,⟨⟨Z1105,Z5283,Z1105,Z1105⟩,⟨(R u72 Z2094 72),Z5836,(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R u107 Z3037 107),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4403 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R (R Z5328 u23 23) u87 87),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨(R u107 Z2240 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z226 65),Z4656,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1426 28),Z5478,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2523 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3467⟩,⟨⟨(R u107 Z547 107),Z4986,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u43 Z1804 43),(R (R Z5586 u23 23) u87 87),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2699 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3737⟩,⟨⟨Z960,Z5221,Z960,Z960⟩,⟨Z1995,Z5754,Z1995,Z1995⟩,(R Z2887 u128 128),Z4104⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4436,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1306 u93 93),Z5373,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2276 107),Z6933,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z298 u78 78),Z4728,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1560 94),(R (R Z5516 u23 23) u87 87),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u113 Z2558 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5017,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1863,Z5622,Z1863,Z1863⟩,⟨Z2754,Z7819,Z2754,Z2754⟩,Z3794⟩,⟨⟨(R u28 (R u24 Z1006 24) 28),Z5240,(R u28 (R u24 Z1006 24) 28),(R u28 (R u24 Z1006 24) 28)⟩,⟨Z2049,Z5779,Z2049,Z2049⟩,Z2959,Z4224⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z5409,Z1342,Z1342⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z7169 u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3317⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4939,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u29 Z1588 29),(R (R Z5546 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2636,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),Z2636,Z2636⟩,Z3639⟩,⟨⟨Z767,Z5037,Z767,Z767⟩,⟨(R u45 Z1905 45),Z5649,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2782,Z3861⟩,⟨⟨Z1078,Z5269,Z1078,Z1078⟩,⟨Z2081,Z5810,Z2081,Z2081⟩,(R Z2997 u106 106),Z4304⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4586,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1409 u92 92),(R (R Z5429 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2506 113),Z7223,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3380⟩,⟨⟨Z488,(R (R Z4966 u23 23) u87 87),Z488,Z488⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5564 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2668,(R (R Z7467 u64 64) u128 128),Z2668,Z2668⟩,Z3684⟩,⟨⟨Z904,Z5196,Z904,Z904⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,(R Z2836 u87 87),Z3886⟩,⟨⟨Z1114,Z5290,Z1114,Z1114⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),Z5850,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,(R u107 Z3045 107),(R (R Z4369 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4376 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1131,Z5304,Z1131,Z1131⟩,⟨(R u43 Z2213 43),Z5867,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u72 Z186 72),Z4608,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 Z1415 28),Z5439,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2511 113),Z7272,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4972 u23 23) u87 87),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1731,(R (R Z5570 u23 23) u87 87),Z1731,Z1731⟩,⟨Z2674,(R (R Z7488 u64 64) u128 128),Z2674,Z2674⟩,Z3712⟩,⟨⟨Z921,Z5204,Z921,Z921⟩,⟨(R Z1969 u46 46),Z5686,(R Z1969 u46 46),(R Z1969 u46 46)⟩,Z2841,Z4060⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4408 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R (R Z5335 u23 23) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z6901 u16 16) u80 80),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z237 65),Z4702,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 Z1432 28),Z5499,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u49 Z2530 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩,⟨⟨(R u107 Z557 107),Z4992,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3759⟩,⟨⟨(R Z985 u87 87),(R (R Z5227 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z2018 u47 47),Z5760,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R Z2892 u88 88) u128 128),Z4116⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4456,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,Z5380,Z1315,Z1315⟩,⟨(R (R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46) u47 47),Z6960,(R (R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46) u47 47),(R (R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46) u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u72 Z330 72),(R (R Z4923 u23 23) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u94 (R (R Z1570 u78 78) u93 93) 94),(R (R Z5522 u23 23) u87 87),(R u94 (R (R Z1570 u78 78) u93 93) 94),(R u94 (R (R Z1570 u78 78) u93 93) 94)⟩,⟨(R u113 Z2602 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3583⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5022,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1880,Z5629,Z1880,Z1880⟩,⟨Z2764,(R (R Z7832 u64 64) u128 128),Z2764,Z2764⟩,Z3811⟩,⟨⟨Z1019,Z5246,Z1019,Z1019⟩,⟨Z2055,Z5787,Z2055,Z2055⟩,Z2973,Z4246⟩⟩,⟨⟨⟨Z139,Z4511,Z139,Z139⟩,⟨Z1353,Z5415,Z1353,Z1353⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z7184 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3325⟩,⟨⟨(R u65 Z437 65),Z4949,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1617,(R (R Z5551 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2650,Z7405,Z2650,Z2650⟩,Z3656⟩,⟨⟨(R Z776 u111 111),Z5048,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u109 Z1930 109),Z5664,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,Z3874⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5275,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2086,Z5815,Z2086,Z2086⟩,(R u43 Z3011 43),(R (R Z4315 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4388 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1141 94),Z5308,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2224 43),Z5871,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1419 28),Z5446,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u113 Z2515 113),Z7279,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R u43 Z522 43),(R (R Z4977 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1779 u106 106),(R (R Z5579 u23 23) u87 87),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2678,(R (R Z7556 u64 64) u128 128),Z2678,Z2678⟩,Z3718⟩,⟨⟨Z931,Z5209,Z931,Z931⟩,⟨Z1983,Z5698,Z1983,Z1983⟩,(R u24 Z2853 24),Z4070⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4412 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1283,(R (R Z5339 u23 23) u87 87),Z1283,Z1283⟩,⟨(R u43 Z2249 43),Z6913,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u14 Z267 14),Z4710,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5505,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3517⟩,⟨⟨(R u28 Z579 28),Z4997,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1847,Z5608,Z1847,Z1847⟩,⟨(R u113 Z2726 113),Z7728,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3763⟩,⟨⟨(R u24 Z990 24),(R (R Z5232 u23 23) u87 87),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2038,Z5766,Z2038,Z2038⟩,(R u113 Z2934 113),Z4202⟩⟩,⟨⟨⟨Z87,Z4474,Z87,Z87⟩,⟨(R u28 Z1322 28),Z5388,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2325 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z352 u87 87),Z4928,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u29 Z1575 29),(R (R Z5527 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2612 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3593⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z5027,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1886,Z5636,Z1886,Z1886⟩,⟨Z2773,(R (R Z7842 u64 64) u128 128),Z2773,Z2773⟩,Z3830⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5251,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2063,Z5794,Z2063,Z2063⟩,Z2985,Z4268⟩⟩,⟨⟨⟨Z165,Z4558,Z165,Z165⟩,⟨(R u28 Z1368 28),(R (R Z5421 u23 23) u87 87),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z7189,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3352⟩,⟨⟨Z459,Z4954,Z459,Z459⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5556 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2659,Z7419,Z2659,Z2659⟩,Z3671⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5052,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,Z5669,Z1943,Z1943⟩,Z2818,Z3879⟩,⟨⟨(R u24 Z1099 24),Z5280,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u72 Z2091 72),Z5822,(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R u107 Z3031 107),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4396 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1216 24),Z5312,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u1 Z213 1),Z4640,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1423 28),Z5453,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u113 Z2519 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3463⟩,⟨⟨(R u43 Z532 43),Z4982,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1784,(R (R Z5583 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2687 49),Z7586,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3724⟩,⟨⟨(R Z957 u23 23),Z5217,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1992,Z5705,Z1992,Z1992⟩,Z2869,Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4420 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1302 u93 93),Z5358,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u72 Z285 72),Z4720,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R (R Z5512 u23 23) u87 87),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u113 Z2555 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3525⟩,⟨⟨(R Z613 u80 80),Z5013,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1859,Z5614,Z1859,Z1859⟩,⟨Z2748,(R (R Z7816 u64 64) u128 128),Z2748,Z2748⟩,Z3773⟩,⟨⟨(R u28 Z998 28),Z5237,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z2046 u111 111),Z5771,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2947,Z4214⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1339 94),Z5394,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u109 Z2357 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u72 Z392 72),Z4934,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1582,(R (R Z5531 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2617 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5033,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1890,Z5646,Z1890,Z1890⟩,⟨Z2777,(R (R Z7848 u64 64) u128 128),Z2777,Z2777⟩,Z3858⟩,⟨⟨(R u29 Z1050 29),Z5256,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2078,Z5800,Z2078,Z2078⟩,Z2994,Z4295⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4576,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1403,(R (R Z5426 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u49 Z2495 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨(R u42 Z475 42),Z4962,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u28 (R u24 Z1630 24) 28),(R (R Z5561 u23 23) u87 87),(R u28 (R u24 Z1630 24) 28),(R u28 (R u24 Z1630 24) 28)⟩,⟨Z2665,Z7442,Z2665,Z2665⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5056,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1953,Z5675,Z1953,Z1953⟩,Z2830,Z3883⟩,⟨⟨(R u24 Z1107 24),Z5284,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u72 Z2095 72),Z5837,(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R u107 Z3041 107),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4404 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),(R (R Z5330 u23 23) u87 87),(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z6863,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z227 65),Z4693,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1428 28),Z5481,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2525 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨(R u107 Z548 107),Z4987,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1815 107),Z5588,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2700 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3739⟩,⟨⟨Z970,(R (R Z5222 u23 23) u87 87),Z970,Z970⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,(R (R Z2888 u88 88) u128 128),Z4105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5375,Z1307,Z1307⟩,⟨(R u107 Z2277 107),Z6935,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u94 Z3203 94)⟩,⟨⟨Z300,Z4729,Z300,Z300⟩,⟨(R u94 Z1563 94),(R (R Z5517 u23 23) u87 87),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨Z2574,(R (R Z7351 u16 16) u80 80),Z2574,Z2574⟩,Z3553⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5018,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1869,Z5623,Z1869,Z1869⟩,⟨Z2756,Z7821,Z2756,Z2756⟩,Z3795⟩,⟨⟨(R u28 (R u24 Z1007 24) 28),Z5242,(R u28 (R u24 Z1007 24) 28),(R u28 (R u24 Z1007 24) 28)⟩,⟨Z2050,Z5783,Z2050,Z2050⟩,(R u42 Z2962 42),Z4234⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4504,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z5410,Z1343,Z1343⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩,Z3318⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4943,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1591,(R (R Z5547 u23 23) u87 87),Z1591,Z1591⟩,⟨Z2645,(R (R Z7392 u16 16) u80 80),Z2645,Z2645⟩,Z3641⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5039,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1913,Z5650,Z1913,Z1913⟩,Z2783,Z3863⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5270,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u72 Z2082 72),Z5811,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z2998 u106 106),Z4308⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4588,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1410 u92 92),(R (R Z5430 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2507 113),Z7225,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨Z499,(R (R Z4967 u23 23) u87 87),Z499,Z499⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5565 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2669,(R (R Z7473 u64 64) u128 128),Z2669,Z2669⟩,Z3686⟩,⟨⟨Z905,Z5198,Z905,Z905⟩,⟨Z1962,Z5680,Z1962,Z1962⟩,(R Z2837 u87 87),Z3906⟩,⟨⟨(R u94 Z1126 94),Z5291,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),Z5852,(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,Z3047,(R (R Z4370 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4382 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1138 94),Z5305,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u43 Z2214 43),Z5868,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z187,Z4610,Z187,Z187⟩,⟨(R u28 Z1416 28),Z5440,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u113 Z2512 113),Z7276,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4974 u23 23) u87 87),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u42 Z1742 42),(R (R Z5571 u23 23) u87 87),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨Z2675,(R (R Z7500 u64 64) u128 128),Z2675,Z2675⟩,Z3713⟩,⟨⟨Z922,Z5206,Z922,Z922⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,(R u24 Z2844 24),(R (R Z4066 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4409 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1266 29),(R (R Z5336 u23 23) u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u43 (R u42 Z2246 42) 43),Z6902,(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z239 65),Z4703,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1433 28),Z5500,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3498⟩,⟨⟨(R u107 Z558 107),Z4993,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1838,Z5595,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3760⟩,⟨⟨Z986,(R (R Z5228 u23 23) u87 87),Z986,Z986⟩,⟨(R Z2020 u47 47),Z5761,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u49 Z2902 49),Z4120⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,Z5381,Z1316,Z1316⟩,⟨(R u109 Z2315 109),Z6967,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u72 Z331 72),Z4924,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R (R Z5523 u23 23) u87 87),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3585⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5024,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1882,Z5630,Z1882,Z1882⟩,⟨Z2768,Z7833,Z2768,Z2768⟩,Z3817⟩,⟨⟨Z1025,Z5248,Z1025,Z1025⟩,⟨Z2057,Z5788,Z2057,Z2057⟩,Z2976,Z4248⟩⟩,⟨⟨⟨Z141,Z4512,Z141,Z141⟩,⟨(R Z1357 u92 92),Z5417,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7185 u16 16) u80 80),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3328⟩,⟨⟨(R u65 Z440 65),Z4950,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5552 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2651,(R (R Z7410 u64 64) u128 128),Z2651,Z2651⟩,Z3658⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5049,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),Z5665,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2795,Z3875⟩,⟨⟨Z1095,Z5276,Z1095,Z1095⟩,⟨(R u72 Z2088 72),Z5816,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u43 Z3016 43),(R (R Z4316 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4390 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z5309,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z5872,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u1 Z201 1),Z4624,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1420 28),Z5447,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u113 Z2516 113),Z7281,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458⟩,⟨⟨(R u43 Z525 43),(R (R Z4978 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1780,(R (R Z5580 u23 23) u87 87),Z1780,Z1780⟩,⟨Z2679,(R (R Z7560 u64 64) u128 128),Z2679,Z2679⟩,Z3719⟩,⟨⟨Z932,Z5210,Z932,Z932⟩,⟨Z1989,Z5699,Z1989,Z1989⟩,(R u24 Z2859 24),Z4072⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4414 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1284,Z5340,Z1284,Z1284⟩,⟨(R u43 Z2250 43),Z6915,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z270 u8 8),Z4712,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5507,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u113 Z2552 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3519⟩,⟨⟨(R Z587 u16 16),Z4999,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1850,Z5610,Z1850,Z1850⟩,⟨Z2731,(R (R Z7729 u64 64) u128 128),Z2731,Z2731⟩,Z3764⟩,⟨⟨(R u28 Z991 28),(R (R Z5233 u23 23) u87 87),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2041,Z5767,Z2041,Z2041⟩,(R u113 Z2937 113),Z4204⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4476,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1323 28),Z5389,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2326 109),Z7023,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3252⟩,⟨⟨(R u72 Z380 72),Z4929,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1576 29),(R (R Z5528 u23 23) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2613 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3595⟩,⟨⟨Z724,Z5028,Z724,Z724⟩,⟨Z1887,Z5643,Z1887,Z1887⟩,⟨Z2774,Z7844,Z2774,Z2774⟩,Z3831⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5253,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2066,Z5795,Z2066,Z2066⟩,Z2987,Z4276⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4560,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u28 Z1369 28),(R (R Z5422 u23 23) u87 87),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z7191,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3357⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4957,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨(R Z1623 u87 87),(R (R Z5557 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2661,Z7421,Z2661,Z2661⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5053,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1947,Z5670,Z1947,Z1947⟩,Z2819,Z3880⟩,⟨⟨Z1101,Z5281,Z1101,Z1101⟩,⟨Z2092,Z5833,Z2092,Z2092⟩,(R u107 Z3033 107),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4401 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1219 24),(R (R Z5313 u23 23) u87 87),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2238 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z221 65),Z4644,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1424 28),Z5473,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2521 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3464⟩,⟨⟨(R u107 Z542 107),Z4983,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1789 43),(R (R Z5584 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3733⟩,⟨⟨(R Z958 u23 23),Z5218,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1993,Z5707,Z1993,Z1993⟩,Z2872,Z4088⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4424,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,Z5361,Z1304,Z1304⟩,⟨(R u107 Z2274 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u94 Z3191 94)⟩,⟨⟨(R u72 Z286 72),Z4722,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u94 Z1556 94),(R (R Z5513 u23 23) u87 87),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u113 Z2556 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3545⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5014,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1861,Z5615,Z1861,Z1861⟩,⟨Z2749,(R (R Z7817 u64 64) u128 128),Z2749,Z2749⟩,Z3774⟩,⟨⟨(R u28 (R u24 Z1000 24) 28),Z5238,(R u28 (R u24 Z1000 24) 28),(R u28 (R u24 Z1000 24) 28)⟩,⟨(R Z2047 u111 111),Z5772,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u42 Z2952 42),Z4216⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4494,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1340 94),Z5395,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u109 Z2358 109),(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4935,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u29 Z1584 29),(R (R Z5542 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2628,(R (R Z7389 u16 16) u80 80),Z2628,Z2628⟩,Z3633⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5034,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u45 Z1892 45),Z5647,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2780,(R (R Z7851 u64 64) u128 128),Z2780,Z2780⟩,Z3859⟩,⟨⟨(R u29 Z1051 29),Z5257,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u72 Z2079 72),Z5801,(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R Z2995 u106 106),Z4296⟩⟩,⟨⟨⟨Z175,Z4582,Z175,Z175⟩,⟨(R Z1407 u92 92),(R (R Z5427 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2496 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3375⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4963,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R Z5562 u23 23) u87 87),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2666,(R (R Z7443 u64 64) u128 128),Z2666,Z2666⟩,Z3682⟩,⟨⟨Z883,(R (R Z5194 u23 23) u87 87),Z883,Z883⟩,⟨Z1955,Z5677,Z1955,Z1955⟩,Z2834,Z3884⟩,⟨⟨(R u24 Z1108 24),Z5288,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2096,Z5847,Z2096,Z2096⟩,(R u107 Z3042 107),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4405 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R (R Z1225 u8 8) u23 23) 24),(R (R Z5331 u23 23) u87 87),(R u24 (R (R Z1225 u8 8) u23 23) 24),(R u24 (R (R Z1225 u8 8) u23 23) 24)⟩,⟨Z2242,(R (R Z6868 u64 64) u128 128),Z2242,Z2242⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z231 65),Z4696,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u28 Z1429 28),Z5484,(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u49 Z2527 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3489⟩,⟨⟨(R u107 Z551 107),Z4988,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1827 107),Z5589,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),Z7625,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩,⟨⟨Z971,(R (R Z5223 u23 23) u87 87),Z971,Z971⟩,⟨Z2000,Z5757,Z2000,Z2000⟩,(R Z2889 u88 88),Z4107⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4450,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1309 28),Z5377,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2278 107),Z6942,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u94 Z3204 94)⟩,⟨⟨Z318,Z4731,Z318,Z318⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),(R (R Z5518 u23 23) u87 87),(R u94 (R (R Z1566 u78 78) u93 93) 94),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3557⟩,⟨⟨(R u109 Z657 109),Z5019,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1875,Z5624,Z1875,Z1875⟩,⟨Z2757,Z7823,Z2757,Z2757⟩,Z3799⟩,⟨⟨(R u24 Z1008 24),Z5243,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2051,Z5784,Z2051,Z2051⟩,(R u42 Z2963 42),Z4236⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1350 94),Z5411,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z7175 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3319⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4944,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1604,(R (R Z5548 u23 23) u87 87),Z1604,Z1604⟩,⟨Z2646,(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),Z2646,Z2646⟩,Z3652⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5040,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u109 Z1918 109),Z5651,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2784,Z3866⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5272,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,Z2999,Z4312⟩⟩,⟨⟨⟨Z181,Z4592,Z181,Z181⟩,⟨(R Z1411 u92 92),Z5434,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3384⟩,⟨⟨(R Z506 u78 78),(R (R Z4969 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5567 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2671,Z7484,Z2671,Z2671⟩,Z3707⟩,⟨⟨Z906,Z5199,Z906,Z906⟩,⟨(R Z1964 u46 46),Z5682,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R Z2838 u87 87),Z3962⟩,⟨⟨Z1127,Z5295,Z1127,Z1127⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),Z5863,(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,Z3052,(R (R Z4371 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27126 ok27126)
