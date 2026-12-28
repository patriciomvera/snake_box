import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30086 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 21918930974) (lf 3589) (lf 3589)) (node (lf 23802500751) (lf 15413589088280) (lf 23802500751) (lf 23802500751)) (node (lf 8177644761352328) (lf 12806281786422) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15195757105) (lf 12251946837012) (lf 15195757105) (lf 15195757105))) (node (node (lf 90767) (lf 12530341407790) (lf 90767) (lf 90767)) (node (lf 93751) (lf 13765121708062) (lf 93751) (lf 93751)) (node (lf 45639) (lf 24996012090) (lf 45639) (lf 45639)) (node (lf 13449173378055230) (lf 16799270754340) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 81439) (lf 15419385626688) (lf 81439) (lf 81439)) (node (lf 25684698795) (lf 14591099705384) (lf 25684698795) (lf 25684698795)) (node (lf 47693) (lf 7895895551027278) (lf 47693) (lf 47693)) (node (lf 214325) (lf 13080339183664) (lf 214325) (lf 214325))) (node (node (lf 14107824677) (lf 8947708622027800) (lf 14107824677) (lf 14107824677)) (node (lf 34275679903) (lf 31496236) (lf 34275679903) (lf 34275679903)) (node (lf 60657319) (lf 8174062599686152) (lf 60657319) (lf 60657319)) (node (lf 202089) (lf 16248963387452) (lf 202089) (lf 202089)))) (node (node (node (lf 10231303) (lf 15419376713758) (lf 10231303) (lf 10231303)) (node (lf 8386960926004366) (lf 17475181273112) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732934) (lf 24457025590) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64874163) (lf 6203878945082404) (lf 64874163) (lf 64874163))) (node (node (lf 22293011) (lf 23396675630) (lf 22293011) (lf 22293011)) (node (lf 33200369319) (lf 7895889108576286) (lf 33200369319) (lf 33200369319)) (node (lf 108183) (lf 7473268886903872) (lf 108183) (lf 108183)) (node (lf 34560655552) (lf 12666679619622) (lf 34560655552) (lf 34560655552))) (node (node (lf 38679904286) (lf 26886336584) (lf 38679904286) (lf 38679904286)) (node (lf 17070637) (lf 17477328756776) (lf 17070637) (lf 17070637)) (node (lf 17622443342040) (lf 15346490689544) (lf 17622443342040) (lf 17622443342040)) (node (lf 207167) (lf 17623370747952) (lf 207167) (lf 207167))) (node (node (lf 31321318057) (lf 14588952205336) (lf 31321318057) (lf 31321318057)) (node (lf 34544644785) (lf 34124394540) (lf 34544644785) (lf 34544644785)) (node (lf 31332602024) (lf 8316174478635016) (lf 31332602024) (lf 31332602024)) (node (lf 215971) (lf 17623911290942) (lf 215971) (lf 215971)))) (node (node (node (lf 9293627404848132) (lf 14182428744744) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 10703754299202600) (lf 21226346526) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 15187877453) (lf 17479207804982) (lf 15187877453) (lf 15187877453)) (node (lf 66973427) (lf 6908253586874404) (lf 66973427) (lf 66973427))) (node (node (lf 41758355) (lf 15419383005238) (lf 41758355) (lf 41758355)) (node (lf 7664849433) (lf 14591099689000) (lf 7664849433) (lf 7664849433)) (node (lf 31765017) (lf 26872944712) (lf 31765017) (lf 31765017)) (node (lf 206095) (lf 16791219232810) (lf 206095) (lf 206095))) (node (node (lf 30645766818) (lf 27700027470) (lf 30645766818) (lf 30645766818)) (node (lf 8471211551) (lf 14180660309036) (lf 8471211551) (lf 8471211551)) (node (lf 120515) (lf 16247773255728) (lf 120515) (lf 120515)) (node (lf 212301) (lf 16793100385330) (lf 212301) (lf 212301))) (node (node (lf 31455794850) (lf 7049401782529048) (lf 31455794850) (lf 31455794850)) (node (lf 15696547384002) (lf 13767269191726) (lf 15696547384002) (lf 15696547384002)) (node (lf 28628557) (lf 8319473013542920) (lf 28628557) (lf 28628557)) (node (lf 215423) (lf 16799288580200) (lf 215423) (lf 215423)))) (node (node (node (lf 10611334667) (lf 26886311980) (lf 10611334667) (lf 10611334667)) (node (lf 16655124874386) (lf 12528180554782) (lf 16655124874386) (lf 16655124874386)) (node (lf 58963) (lf 14593515624506) (lf 58963) (lf 58963)) (node (lf 66975467) (lf 13078728570916) (lf 66975467) (lf 66975467))) (node (node (lf 29173822089) (lf 25007284282) (lf 29173822089) (lf 29173822089)) (node (lf 25818393768) (lf 12804391203880) (lf 25818393768) (lf 25818393768)) (node (lf 63003) (lf 17481623724104) (lf 63003) (lf 63003)) (node (lf 208165) (lf 8317828309491754) (lf 208165) (lf 208165))) (node (node (lf 8104935117636742) (lf 17484863044704) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212411) (lf 14182002491436) (lf 34276212411) (lf 34276212411)) (node (lf 61196965) (lf 16386402865235) (lf 61196965) (lf 61196965)) (node (lf 210263) (lf 17623372845112) (lf 210263) (lf 210263))) (node (node (lf 14911036971) (lf 13214560583704) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872648) (lf 8951010109725742) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17075330607) (lf 15962004813838) (lf 17075330607) (lf 17075330607)) (lf 13770107686936)))) (node (node (node (node (lf 75399) (lf 12528863702046) (lf 75399) (lf 75399)) (node (lf 32128197295) (lf 7473263518194712) (lf 32128197295) (lf 32128197295)) (node (lf 20748875) (lf 7894517940256822) (lf 20748875) (lf 20748875)) (node (lf 15195230801) (lf 8316176089247764) (lf 15195230801) (lf 15195230801))) (node (node (lf 54878863) (lf 13217536180270) (lf 54878863) (lf 54878863)) (node (lf 5588619561984091174) (lf 13765131145246) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 61011) (lf 7261750335934528) (lf 61011) (lf 61011)) (node (lf 34560931519) (lf 6696735304340518) (lf 34560931519) (lf 34560931519))) (node (node (lf 16530959) (lf 26222850112) (lf 16530959) (lf 16530959)) (node (lf 13081846043802) (lf 17477328738344) (lf 13081846043802) (lf 13081846043802)) (node (lf 49759) (lf 27680366670) (lf 49759) (lf 49759)) (node (lf 213303) (lf 16241447172144) (lf 213303) (lf 213303))) (node (node (lf 14107824649) (lf 11565293129752) (lf 14107824649) (lf 14107824649)) (node (lf 8740698681) (lf 27678252076) (lf 8740698681) (lf 8740698681)) (node (lf 16270021161) (lf 8174200038640648) (lf 16270021161) (lf 16270021161)) (node (lf 205711) (lf 16386939738172) (lf 205711) (lf 205711)))) (node (node (node (lf 39657095) (lf 26213937182) (lf 39657095) (lf 39657095)) (node (lf 6589012521) (lf 7048440515153950) (lf 6589012521) (lf 6589012521)) (node (lf 28105873095) (lf 7895480012938294) (lf 28105873095) (lf 28105873095)) (node (lf 64349396) (lf 17614509198372) (lf 64349396) (lf 64349396))) (node (node (lf 28628560531) (lf 12806293058614) (lf 28628560531) (lf 28628560531)) (node (lf 8668436978558118) (lf 15414398599198) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126615) (lf 7895893671979072) (lf 126615) (lf 126615)) (node (lf 203659) (lf 13078997006374) (lf 203659) (lf 203659))) (node (node (lf 22051) (lf 27700010060) (lf 22051) (lf 22051)) (node (lf 97855) (lf 13767268129836) (lf 97855) (lf 97855)) (node (lf 54887) (lf 15972884860936) (lf 54887) (lf 54887)) (node (lf 215361) (lf 34423791664) (lf 215361) (lf 215361))) (node (node (lf 8174891678910600) (lf 17475181238296) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17618139967664) (lf 7260510969424942) (lf 17618139967664) (lf 17618139967664)) (node (lf 28628523) (lf 15961199507464) (lf 28628523) (lf 28628523)) (node (lf 199555) (lf 16795521032260) (lf 199555) (lf 199555)))) (node (node (node (lf 44372615) (lf 26216554536) (lf 44372615) (lf 44372615)) (node (lf 50684591) (lf 21235783710) (lf 50684591) (lf 50684591)) (node (lf 13040392777) (lf 7472306008916026) (lf 13040392777) (lf 13040392777)) (node (lf 17487962426550) (lf 16791217659940) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 48049799) (lf 17479217511478) (lf 48049799) (lf 48049799)) (node (lf 31752761) (lf 17477328721960) (lf 31752761) (lf 31752761)) (node (lf 59093705) (lf 7895482428857416) (lf 59093705) (lf 59093705)) (node (lf 210207) (lf 8315766725174314) (lf 210207) (lf 210207))) (node (node (lf 5298136284355380230) (lf 15421659725908) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062196767) (lf 24459111468) (lf 17062196767) (lf 17062196767)) (node (lf 100003) (lf 32797402680) (lf 100003) (lf 100003)) (node (lf 210255) (lf 13081412925496) (lf 210255) (lf 210255))) (node (node (lf 14642600491) (lf 12527375248408) (lf 14642600491) (lf 14642600491)) (node (lf 52792967) (lf 13767278628910) (lf 52792967) (lf 52792967)) (node (lf 15195216429) (lf 5992632319232014) (lf 15195216429) (lf 15195216429)) (node (lf 11222520970264) (lf 16799558065260) (lf 11222520970264) (lf 11222520970264)))) (node (node (node (lf 9505146765057546) (lf 27691621420) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 14968341) (lf 12803049026590) (lf 14968341) (lf 14968341)) (node (lf 108179) (lf 17479744657466) (lf 108179) (lf 108179)) (node (lf 17488499299514) (lf 16239836559396) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14868143221896) (lf 17479754382394) (lf 14868143221896) (lf 14868143221896)) (node (lf 25818386584) (lf 12804402738216) (lf 25818386584) (lf 25818386584)) (node (lf 113307) (lf 27678252108) (lf 113307) (lf 113307)) (node (lf 204071) (lf 16799272327210) (lf 204071) (lf 204071))) (node (node (lf 7661178405) (lf 34142485616) (lf 7661178405) (lf 7661178405)) (node (lf 25954180767) (lf 25801293868) (lf 25954180767) (lf 25954180767)) (node (lf 64342725) (lf 32811099756) (lf 64342725) (lf 64342725)) (node (lf 210267) (lf 34423795768) (lf 210267) (lf 210267))) (node (node (lf 8468585999) (lf 13214570020888) (lf 8468585999) (lf 8468585999)) (node (lf 31327621831) (lf 15416546082862) (lf 31327621831) (lf 31327621831)) (node (lf 17074789935) (lf 8319473818849294) (lf 17074789935) (lf 17074789935)) (lf 14594741413912)))) (node (node (node (node (lf 99987) (lf 13216058474526) (lf 99987) (lf 99987)) (node (lf 32123999911) (lf 7895888303269912) (lf 32123999911) (lf 32123999911)) (node (lf 14651005509) (lf 7472855227863094) (lf 14651005509) (lf 14651005509)) (node (lf 12955629021876304) (lf 16237689075732) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 54878857) (lf 26218108974) (lf 54878857) (lf 54878857)) (node (lf 25684176563) (lf 14589757528094) (lf 25684176563) (lf 25684176563)) (node (lf 6165082517612825622) (lf 13769696645184) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9024756340350174) (lf 7330466323521574) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 15281266963606) (lf 14183098522696) (lf 15281266963606) (lf 15281266963606)) (node (lf 17205014647962) (lf 7895890450753576) (lf 17205014647962) (lf 17205014647962)) (node (lf 115423) (lf 8952252160589908) (lf 115423) (lf 115423)) (node (lf 212283) (lf 16793099861040) (lf 212283) (lf 212283))) (node (node (lf 24876765863) (lf 8948395816800280) (lf 24876765863) (lf 24876765863)) (node (lf 17071665) (lf 28483561516) (lf 17071665) (lf 17071665)) (node (lf 6489413298765205544) (lf 8174474916549640) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 216433) (lf 67233852) (lf 216433) (lf 216433)))) (node (node (node (lf 52252295) (lf 26216519720) (lf 52252295) (lf 52252295)) (node (lf 15183667759) (lf 11566107873310) (lf 15183667759) (lf 15183667759)) (node (lf 8389164252632262) (lf 7895892329801782) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 126583) (lf 7330053738222628) (lf 126583) (lf 126583))) (node (node (lf 77335) (lf 13768365740086) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 17475986583582) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374409) (lf 15418962001984) (lf 23374409) (lf 23374409)) (node (lf 222127) (lf 8177090283216934) (lf 222127) (lf 222127))) (node (node (lf 87715) (lf 30115938380) (lf 87715) (lf 87715)) (node (lf 17062723131) (lf 15416541862956) (lf 17062723131) (lf 17062723131)) (node (lf 124645) (lf 28362962980) (lf 124645) (lf 124645)) (node (lf 222127) (lf 16792295075890) (lf 222127) (lf 222127))) (node (node (lf 7931189803) (lf 7048852026711064) (lf 7931189803) (lf 7931189803)) (node (lf 102083) (lf 12530330135598) (lf 102083) (lf 102083)) (node (lf 62248651) (lf 7331424369671176) (lf 62248651) (lf 62248651)) (node (lf 213919) (lf 34423801924) (lf 213919) (lf 213919)))) (node (node (node (lf 44380809) (lf 23396637740) (lf 44380809) (lf 44380809)) (node (lf 15494707) (lf 7048852832017438) (lf 15494707) (lf 15494707)) (node (lf 11829656495364168) (lf 13768879804474) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 13237654827085880) (lf 8315765919867940) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 6564361) (lf 13768902611002) (lf 6564361) (lf 6564361)) (node (lf 16257413673) (lf 7049403930012712) (lf 16257413673) (lf 16257413673)) (node (lf 47699) (lf 7895894745720904) (lf 47699) (lf 47699)) (node (lf 220447) (lf 13079533877290) (lf 220447) (lf 220447))) (node (node (lf 24607806119) (lf 28496949332) (lf 24607806119) (lf 24607806119)) (node (lf 17062190623) (lf 14181197181996) (lf 17062190623) (lf 17062190623)) (node (lf 27576901) (lf 31733897276) (lf 27576901) (lf 27576901)) (node (lf 218447) (lf 34408003640) (lf 218447) (lf 218447))) (node (node (lf 8200149541) (lf 12802243720216) (lf 8200149541) (lf 8200149541)) (node (lf 10890808901) (lf 14591905011758) (lf 10890808901) (lf 10890808901)) (node (lf 62248164) (lf 8314800894396430) (lf 62248164) (lf 62248164)) (lf 13423691717656))) (node (node (node (lf 54337159) (lf 30107549740) (lf 54337159) (lf 54337159)) (node (lf 16020005) (lf 12803060560926) (lf 16020005) (lf 16020005)) (node (lf 11969020535546900) (lf 8951011720338490) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 51034765372) (lf 8316590553594916) (lf 51034765372) (lf 51034765372))) (node (node (lf 81563) (lf 25789759523) (lf 81563) (lf 81563)) (node (lf 8471737883) (lf 13766463885352) (lf 8471737883) (lf 8471737883)) (node (lf 128667) (lf 28483561548) (lf 128667) (lf 128667)) (node (lf 203051) (lf 6697286402335792) (lf 203051) (lf 203051))) (node (node (lf 6587436553) (lf 6414433812757528) (lf 6587436553) (lf 6587436553)) (node (lf 25684700831) (lf 15420031537196) (lf 25684700831) (lf 25684700831)) (node (lf 29151847) (lf 67234015) (lf 29151847) (lf 29151847)) (node (lf 211297) (lf 14319978842172) (lf 211297) (lf 211297))) (node (node (lf 6319525391) (lf 7261744967225368) (lf 6319525391) (lf 6319525391)) (node (lf 31329718981) (lf 17478134063150) (lf 31329718981) (lf 31329718981)) (node (lf 17486886587598) (lf 34423774222) (lf 17486886587598) (lf 17486886587598)) (lf 26212360216)))) (node (node (node (node (lf 9710085) (lf 26213914654) (lf 9710085) (lf 9710085)) (node (lf 32123997839) (lf 15413593292824) (lf 32123997839) (lf 32123997839)) (node (lf 11688645605233732) (lf 8950598866604086) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 13026617316910130) (lf 8319474624155668) (lf 13026617316910130) (lf 13026617316910130))) (node (node (lf 47000211) (lf 15416559452206) (lf 47000211) (lf 47000211)) (node (lf 25684176551) (lf 17475986561054) (lf 25684176551) (lf 25684176551)) (node (lf 126681) (lf 15418957797440) (lf 126681) (lf 126681)) (node (lf 8989227831901374) (lf 12254362756134) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 25443865) (lf 15420049113160) (lf 25443865) (lf 25443865)) (node (lf 17070651) (lf 15415740776488) (lf 17070651) (lf 17070651)) (node (lf 115297) (lf 30096285792) (lf 115297) (lf 115297)) (node (lf 197951) (lf 8388197859500080) (lf 197951) (lf 197951))) (node (node (lf 31319216805) (lf 13214557427736) (lf 31319216805) (lf 31319216805)) (node (lf 11263474171670576) (lf 30096277548) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 31333140680) (lf 16791210319880) (lf 31333140680) (lf 31333140680)) (node (lf 203659) (lf 16798740697150) (lf 203659) (lf 203659)))) (node (node (node (lf 9804452357) (lf 12804414010408) (lf 9804452357) (lf 9804452357)) (node (lf 15183667753) (lf 12528165345310) (lf 15183667753) (lf 15183667753)) (node (lf 8389164117101710) (lf 15417619824694) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31780407) (lf 6274934884556836) (lf 31780407) (lf 31780407))) (node (node (lf 40185491) (lf 14180682603574) (lf 40185491) (lf 40185491)) (node (lf 14970393) (lf 13216704911400) (lf 14970393) (lf 14970393)) (node (lf 31769177) (lf 17480549982272) (lf 31769177) (lf 31769177)) (node (lf 208137) (lf 34423786534) (lf 208137) (lf 208137))) (node (node (lf 5263725831013024772) (lf 34142485580) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740691487) (lf 12806265531436) (lf 8740691487) (lf 8740691487)) (node (lf 124647) (lf 16247770109988) (lf 124647) (lf 124647)) (node (lf 214345) (lf 16379155085362) (lf 214345) (lf 214345))) (node (node (lf 5372024291182003210) (lf 11977619430424) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5840188786643076100) (lf 7471892081439790) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62772907) (lf 8317823746088968) (lf 62772907) (lf 62772907)) (node (lf 221565) (lf 16799282288720) (lf 221565) (lf 221565)))) (node (node (node (lf 13766483841670) (lf 25007256620) (lf 13766483841670) (lf 13766483841670)) (node (lf 32662972051) (lf 7049402587835422) (lf 32662972051) (lf 32662972051)) (node (lf 59089609) (lf 13768889241658) (lf 59089609) (lf 59089609)) (node (lf 65147) (lf 8175440747327524) (lf 65147) (lf 65147))) (node (node (lf 24870465173) (lf 14593536337978) (lf 24870465173) (lf 24870465173)) (node (lf 25952611993) (lf 12529522732072) (lf 25952611993) (lf 25952611993)) (node (lf 42571) (lf 15420035743816) (lf 42571) (lf 42571)) (node (lf 198949) (lf 32793720874) (lf 198949) (lf 198949))) (node (node (lf 31052353159) (lf 30115946592) (lf 31052353159) (lf 31052353159)) (node (lf 5733016363415919646) (lf 24995984428) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 26511909) (lf 67223100) (lf 26511909) (lf 26511909)) (node (lf 214357) (lf 16793907267640) (lf 214357) (lf 214357))) (node (node (lf 89647) (lf 12802253157400) (lf 89647) (lf 89647)) (node (lf 14112033289) (lf 17478134044718) (lf 14112033289) (lf 14112033289)) (node (lf 62248164) (lf 8315213211259918) (lf 62248164) (lf 62248164)) (lf 13425302336536))) (node (node (node (lf 23529856647) (lf 42790956) (lf 23529856647) (lf 23529856647)) (node (lf 21173666604068) (lf 7472302250819614) (lf 21173666604068) (lf 21173666604068)) (node (lf 7755433910044820) (lf 8951424037201978) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 130687) (lf 8317827504185380) (lf 130687) (lf 130687))) (node (node (lf 49102491) (lf 14182435036224) (lf 49102491) (lf 49102491)) (node (lf 5658706694147429402) (lf 13766473322536) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25475661) (lf 17484844941388) (lf 25475661) (lf 25475661)) (node (lf 203057) (lf 6697698719199280) (lf 203057) (lf 203057))) (node (node (lf 7663276581) (lf 7469964983286808) (lf 7663276581) (lf 7663276581)) (node (lf 34275686047) (lf 27669338156) (lf 34275686047) (lf 34275686047)) (node (lf 61198023) (lf 5851894024521736) (lf 61198023) (lf 61198023)) (node (lf 218465) (lf 15970863194172) (lf 218465) (lf 218465))) (node (node (lf 14914706983) (lf 13764327936024) (lf 14914706983) (lf 14914706983)) (node (lf 31329718921) (lf 7260786921075766) (lf 31329718921) (lf 31329718921)) (node (lf 17486885526702) (lf 16789602846740) (lf 17486885526702) (lf 17486885526702)) (lf 26212364312))))) (node (node (node (node (node (lf 5637) (lf 26213898270) (lf 5637) (lf 5637)) (node (lf 32124526251) (lf 20430493720) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701663880) (lf 8949636793922614) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15195755089) (lf 16791481902100) (lf 15195755089) (lf 15195755089))) (node (node (lf 107151) (lf 13424771230766) (lf 107151) (lf 107151)) (node (lf 8470687283) (lf 7261745772531742) (lf 8470687283) (lf 8470687283)) (node (lf 61017) (lf 17479744675898) (lf 61017) (lf 61017)) (node (lf 6885977045520137278) (lf 17623904475172) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8140303) (lf 25812590656) (lf 8140303) (lf 8140303)) (node (lf 25684694683) (lf 15415736571944) (lf 25684694683) (lf 25684694683)) (node (lf 59095765) (lf 14596207323214) (lf 59095765) (lf 59095765)) (node (lf 219445) (lf 13492657616944) (lf 219445) (lf 219445))) (node (node (lf 14103628297) (lf 11565284741144) (lf 14103628297) (lf 14103628297)) (node (lf 6768549873409182) (lf 34124372012) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 119401) (lf 17614233421832) (lf 119401) (lf 119401)) (node (lf 207209) (lf 16386402865212) (lf 207209) (lf 207209)))) (node (node (node (lf 37556871) (lf 21918965790) (lf 37556871) (lf 37556871)) (node (lf 8386960926002318) (lf 17475181277208) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020121941324106766) (lf 24459122742) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65922739) (lf 6485353923890212) (lf 65922739) (lf 65922739))) (node (node (lf 22295061) (lf 26218131502) (lf 22295061) (lf 22295061)) (node (lf 33199842983) (lf 14589764872222) (lf 33199842983) (lf 33199842983)) (node (lf 126687) (lf 7895481355115584) (lf 126687) (lf 126687)) (node (lf 34560655552) (lf 6697697377021990) (lf 34560655552) (lf 34560655552))) (node (node (lf 38679904280) (lf 26894725192) (lf 38679904280) (lf 38679904280)) (node (lf 33341) (lf 17477328760872) (lf 33341) (lf 33341)) (node (lf 17622443342032) (lf 15349175054344) (lf 17622443342032) (lf 17622443342032)) (node (lf 209815) (lf 8390122004863024) (lf 209815) (lf 209815))) (node (node (lf 31321313929) (lf 15413589071896) (lf 31321313929) (lf 31321313929)) (node (lf 25953923248) (lf 6556823522405422) (lf 25953923248) (lf 25953923248)) (node (lf 120427) (lf 17616917786632) (lf 120427) (lf 120427)) (node (lf 217465) (lf 17624179727422) (lf 217465) (lf 217465)))) (node (node (node (lf 9293627408781830) (lf 14591120418856) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 10703754299201576) (lf 14177439078430) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 13040393801) (lf 17479207809078) (lf 13040393801) (lf 13040393801)) (node (lf 66973415) (lf 7330466055086116) (lf 66973415) (lf 66973415))) (node (node (lf 48049811) (lf 24470413366) (lf 48049811) (lf 48049811)) (node (lf 16255315497) (lf 15415736555560) (lf 16255315497) (lf 16255315497)) (node (lf 59093717) (lf 26875041864) (lf 59093717) (lf 59093717)) (node (lf 213273) (lf 17615852953642) (lf 213273) (lf 213273))) (node (node (lf 59853474) (lf 27700031566) (lf 59853474) (lf 59853474)) (node (lf 17062196791) (lf 14592978742316) (lf 17062196791) (lf 17062196791)) (node (lf 120483) (lf 32804528176) (lf 120483) (lf 120483)) (node (lf 215373) (lf 16799274424370) (lf 215373) (lf 215373))) (node (node (lf 16105367754402) (lf 12527365811224) (lf 16105367754402) (lf 16105367754402)) (node (lf 30657317570) (lf 7261747920015406) (lf 30657317570) (lf 30657317570)) (node (lf 29678181) (lf 17623360262152) (lf 29678181) (lf 29678181)) (node (lf 217471) (lf 17623922301032) (lf 217471) (lf 217471)))) (node (node (node (lf 10615537167) (lf 26894700588) (lf 10615537167) (lf 10615537167)) (node (lf 8527424342803602) (lf 12528182651934) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109267) (lf 15418152491066) (lf 109267) (lf 109267)) (node (lf 66975419) (lf 13491047004196) (lf 66975419) (lf 66975419))) (node (node (lf 12664958429320) (lf 26221273146) (lf 12664958429320) (lf 12664958429320)) (node (lf 25818393752) (lf 7471891276133416) (lf 25818393752) (lf 25818393752)) (node (lf 6237280849675981850) (lf 17481623728200) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 197927) (lf 8319477576945706) (lf 197927) (lf 197927))) (node (node (lf 8104935922943110) (lf 42791024) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25954184879) (lf 14594320924716) (lf 25954184879) (lf 25954184879)) (node (lf 64346853) (lf 32809996371) (lf 64346853) (lf 64346853)) (node (lf 214359) (lf 8390123078604856) (lf 214359) (lf 214359))) (node (node (lf 8468586023) (lf 7261195211407384) (lf 8468586023) (lf 8468586023)) (node (lf 5912387943877871624) (lf 7895891256059950) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 15195741743) (lf 16236883769358) (lf 15195741743) (lf 15195741743)) (lf 21917374488)))) (node (node (node (node (lf 83591) (lf 13424767036446) (lf 83591) (lf 83591)) (node (lf 32124526223) (lf 14176642702360) (lf 32124526223) (lf 32124526223)) (node (lf 31461054146) (lf 13218596552758) (lf 31461054146) (lf 31461054146)) (node (lf 15195230769) (lf 16792287211540) (lf 15195230769) (lf 15195230769))) (node (node (lf 90761) (lf 13426113413166) (lf 90761) (lf 90761)) (node (lf 5588619561984091158) (lf 13765133242398) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 60999) (lf 7472856570040384) (lf 60999) (lf 60999)) (node (lf 34560929471) (lf 8174478943081510) (lf 34560929471) (lf 34560929471))) (node (node (lf 5155429569463331854) (lf 17480559688768) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205419664554) (lf 14178790186024) (lf 17205419664554) (lf 17205419664554)) (node (lf 48719) (lf 17482429030478) (lf 48719) (lf 48719)) (node (lf 214327) (lf 32795293744) (lf 214327) (lf 214327))) (node (node (lf 24874667685) (lf 7892864646271000) (lf 24874667685) (lf 24874667685)) (node (lf 8740698673) (lf 27680349228) (lf 8740698673) (lf 8740698673)) (node (lf 15194165801) (lf 17614501858312) (lf 15194165801) (lf 15194165801)) (node (lf 211313) (lf 32811046972) (lf 211313) (lf 211313)))) (node (node (node (lf 43851399) (lf 17476666063902) (lf 43851399) (lf 43851399)) (node (lf 8737021485) (lf 11566098436126) (lf 8737021485) (lf 8737021485)) (node (lf 32132931275) (lf 14180669234230) (lf 32132931275) (lf 32132931275)) (node (lf 32946899156) (lf 6485628801799204) (lf 32946899156) (lf 32946899156))) (node (node (lf 55913107) (lf 13425310200886) (lf 55913107) (lf 55913107)) (node (lf 8668436978558102) (lf 15414400696350) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8670640303869078) (lf 14594328275008) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 206083) (lf 16240104994854) (lf 206083) (lf 206083))) (node (node (lf 26147) (lf 28496930892) (lf 26147) (lf 26147)) (node (lf 8740697655) (lf 23373831212) (lf 8740697655) (lf 8740697655)) (node (lf 6381115388755739682) (lf 14523474927652) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217409) (lf 12668290232370) (lf 217409) (lf 217409))) (node (node (lf 8175442375036040) (lf 6415533324393496) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34410426544) (lf 7471617203530798) (lf 34410426544) (lf 34410426544)) (node (lf 29152811) (lf 16236078462984) (lf 29152811) (lf 29152811)) (node (lf 201607) (lf 8319481066606660) (lf 201607) (lf 201607)))) (node (node (node (lf 52761223) (lf 22591369256) (lf 52761223) (lf 52761223)) (node (lf 50684585) (lf 21237880862) (lf 50684585) (lf 50684585)) (node (lf 15187876425) (lf 7894518477127738) (lf 15187876425) (lf 15187876425)) (node (lf 25854794584152) (lf 17615851380772) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 6414433838244998) (lf 17480967322678) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 14963225) (lf 6767379195386920) (lf 14963225) (lf 14963225)) (node (lf 59093657) (lf 14183085153352) (lf 59093657) (lf 59093657)) (node (lf 215327) (lf 12667216490538) (lf 215327) (lf 215327))) (node (node (lf 5299825684777029154) (lf 15421668114516) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8470158879) (lf 17479207775276) (lf 8470158879) (lf 8470158879)) (node (lf 8530729332999330) (lf 32804532280) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 213327) (lf 13493731358776) (lf 213327) (lf 213327))) (node (node (lf 8199099941) (lf 12527377345560) (lf 8199099941) (lf 8199099941)) (node (lf 54365831) (lf 13767280726062) (lf 54365831) (lf 54365831)) (node (lf 28625485) (lf 6203738553337870) (lf 28625485) (lf 28625485)) (node (lf 13421544225816) (lf 17624191786092) (lf 13421544225816) (lf 13421544225816)))) (node (node (node (lf 9505146765057542) (lf 27700010028) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 16016933) (lf 7471889933956126) (lf 16016933) (lf 16016933)) (node (lf 109141) (lf 7473268081597498) (lf 109141) (lf 109141)) (node (lf 32299581) (lf 32792148004) (lf 32299581) (lf 32299581))) (node (node (lf 14868143220872) (lf 17480968371258) (lf 14868143220872) (lf 14868143220872)) (node (lf 95803) (lf 7050091124785192) (lf 95803) (lf 95803)) (node (lf 108187) (lf 27680349260) (lf 108187) (lf 108187)) (node (lf 207143) (lf 17623906048042) (lf 207143) (lf 207143))) (node (node (lf 5513169417) (lf 34134097016) (lf 5513169417) (lf 5513169417)) (node (lf 34276212399) (lf 26863505452) (lf 34276212399) (lf 34276212399)) (node (lf 64342693) (lf 34421659731) (lf 64342693) (lf 64342693)) (node (lf 212315) (lf 16243326221372) (lf 212315) (lf 212315))) (node (node (lf 14914708015) (lf 13214572118040) (lf 14914708015) (lf 14914708015)) (node (lf 31325523593) (lf 15416548180014) (lf 31325523593) (lf 31325523593)) (node (lf 34288293551) (lf 16798728114190) (lf 34288293551) (lf 34288293551)) (lf 15419375140888)))) (node (node (node (node (lf 26080781446) (lf 13426109218846) (lf 26080781446) (lf 26080781446)) (node (lf 32128196267) (lf 14588959565848) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283113540) (lf 7895067696074806) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12955629021863984) (lf 32787953684) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 27963497608) (lf 14182430317614) (lf 27963497608) (lf 27963497608)) (node (lf 24878343847) (lf 15414394394654) (lf 24878343847) (lf 24878343847)) (node (lf 111315) (lf 8950600208781376) (lf 111315) (lf 111315)) (node (lf 9024756340341950) (lf 8174891259944998) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 15281266963598) (lf 14183106911304) (lf 15281266963598) (lf 15281266963598)) (node (lf 8809174868251802) (lf 14591107049512) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114383) (lf 28485673044) (lf 114383) (lf 114383)) (node (lf 215355) (lf 8317004481071152) (lf 215355) (lf 215355))) (node (node (lf 24874667657) (lf 11977602127896) (lf 24874667657) (lf 24874667657)) (node (lf 17070649) (lf 28485658668) (lf 17070649) (lf 17070649)) (node (lf 6489413298764681256) (lf 12112897269768) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 218023) (lf 16793908840510) (lf 218023) (lf 218023)))) (node (node (node (lf 6977933276680327) (lf 11979780283432) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8737020457) (lf 11566109970462) (lf 8737020457) (lf 8737020457)) (node (lf 7825252091006094) (lf 14592986097718) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31780467) (lf 8174478674646052) (lf 31780467) (lf 31780467))) (node (node (lf 8139287) (lf 13770115551286) (lf 8139287) (lf 8139287)) (node (lf 94777) (lf 11979749611560) (lf 94777) (lf 94777)) (node (lf 31765077) (lf 15418964099136) (lf 31765077) (lf 31765077)) (node (lf 198921) (lf 16798734405670) (lf 198921) (lf 198921))) (node (node (lf 91811) (lf 51175500) (lf 91811) (lf 91811)) (node (lf 8740695599) (lf 23383268396) (lf 8740695599) (lf 8740695599)) (node (lf 117443) (lf 29973575716) (lf 117443) (lf 117443)) (node (lf 206149) (lf 17616928796722) (lf 206149) (lf 206149))) (node (node (lf 5370334616419582986) (lf 11977609993240) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 104131) (lf 8949360842271790) (lf 104131) (lf 104131)) (node (lf 62248619) (lf 17617723096072) (lf 62248619) (lf 62248619)) (node (lf 215421) (lf 8319482677219408) (lf 215421) (lf 215421)))) (node (node (node (lf 52769417) (lf 26218093612) (lf 52769417) (lf 52769417)) (node (lf 30174771) (lf 7471065300229150) (lf 30174771) (lf 30174771)) (node (lf 30253883081) (lf 7261749530628154) (lf 30253883081) (lf 30253883081)) (node (lf 13237654827085880) (lf 16791486096420) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14955029) (lf 13770116599866) (lf 14955029) (lf 14955029)) (node (lf 16257413657) (lf 12529513294888) (lf 16257413657) (lf 16257413657)) (node (lf 47691) (lf 14595402016840) (lf 47691) (lf 47691)) (node (lf 203041) (lf 14316489177130) (lf 203041) (lf 203041))) (node (node (lf 23532490375) (lf 28505337940) (lf 23532490375) (lf 23532490375)) (node (lf 5730834862954798110) (lf 14593515615276) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 27576869) (lf 64071228) (lf 27576869) (lf 27576869)) (node (lf 209233) (lf 8175855748545592) (lf 209233) (lf 209233))) (node (node (lf 14642600485) (lf 7260782894543896) (lf 14642600485) (lf 14642600485)) (node (lf 14112034373) (lf 15416541878318) (lf 14112034373) (lf 14112034373)) (node (lf 62248164) (lf 17614234994702) (lf 62248164) (lf 62248164)) (lf 12528862129176))) (node (node (node (lf 45956751) (lf 30115938348) (lf 45956751) (lf 45956751)) (node (lf 16019989) (lf 7050089782607902) (lf 16019989) (lf 16019989)) (node (lf 32940337813) (lf 7895892866672698) (lf 32940337813) (lf 32940337813)) (node (lf 26129804081212) (lf 17617730436132) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 79507) (lf 25812572224) (lf 79507) (lf 79507)) (node (lf 8202774059) (lf 7261747114709032) (lf 8202774059) (lf 8202774059)) (node (lf 8811378329097370) (lf 28485658700) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 207147) (lf 8315767530480688) (lf 207147) (lf 207147))) (node (node (lf 14105727527) (lf 6555171302161432) (lf 14105727527) (lf 14105727527)) (node (lf 34275686071) (lf 26872942636) (lf 34275686071) (lf 34275686071)) (node (lf 27577895) (lf 5780013451320328) (lf 27577895) (lf 27577895)) (node (lf 213345) (lf 15969252575292) (lf 213345) (lf 213345))) (node (node (lf 14910510631) (lf 7472851201331224) (lf 14910510631) (lf 14910510631)) (node (lf 31325522569) (lf 17478134067246) (lf 31325522569) (lf 31325522569)) (node (lf 17486886587566) (lf 6274108103346196) (lf 17486886587566) (lf 17486886587566)) (lf 20432569880)))) (node (node (node (node (lf 18106885) (lf 14182426123294) (lf 18106885) (lf 18106885)) (node (lf 6697148857535630) (lf 15413595389976) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 11688645606021700) (lf 14180660320310) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 64875251) (lf 16799266560020) (lf 64875251) (lf 64875251))) (node (node (lf 47001235) (lf 15419380908078) (lf 47001235) (lf 47001235)) (node (lf 25684176535) (lf 7473264323501086) (lf 25684176535) (lf 25684176535)) (node (lf 111255) (lf 25799202880) (lf 111255) (lf 111255)) (node (lf 34560918209) (lf 6697285060158502) (lf 34560918209) (lf 34560918209))) (node (node (lf 25461279) (lf 15420057501768) (lf 25461279) (lf 25461279)) (node (lf 16021037) (lf 15415742873640) (lf 16021037) (lf 16021037)) (node (lf 12391577405141072) (lf 17484844949600) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 201023) (lf 8319478382252080) (lf 201023) (lf 201023))) (node (node (lf 24874666633) (lf 13764315338776) (lf 24874666633) (lf 24874666633)) (node (lf 25954185905) (lf 17484844941356) (lf 25954185905) (lf 25954185905)) (node (lf 31333140648) (lf 17615844040712) (lf 31333140648) (lf 31333140648)) (node (lf 211321) (lf 17623374417982) (lf 211321) (lf 211321)))) (node (node (node (lf 9808654857) (lf 13426111840296) (lf 9808654857) (lf 9808654857)) (node (lf 10700453750265896) (lf 12803044300830) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 107089) (lf 15417621921846) (lf 107089) (lf 107089)) (node (lf 31254071) (lf 6486041118662692) (lf 31254071) (lf 31254071))) (node (node (lf 41759383) (lf 14182432414774) (lf 41759383) (lf 41759383)) (node (lf 31748663) (lf 13766462822440) (lf 31748663) (lf 31748663)) (node (lf 25473561) (lf 14183076239432) (lf 25473561) (lf 25473561)) (node (lf 197903) (lf 6274935689863210) (lf 197903) (lf 197903))) (node (node (lf 44124834) (lf 14596229081166) (lf 44124834) (lf 44124834)) (node (lf 17062723119) (lf 13218583964716) (lf 17062723119) (lf 17062723119)) (node (lf 118467) (lf 28366108720) (lf 118467) (lf 118467)) (node (lf 216393) (lf 32795818034) (lf 216393) (lf 216393))) (node (node (lf 25010198178) (lf 11977621527576) (lf 25010198178) (lf 25010198178)) (node (lf 30791799493) (lf 12805208044590) (lf 30791799493) (lf 30791799493)) (node (lf 65918635) (lf 8388192490790920) (lf 65918635) (lf 65918635)) (node (lf 210303) (lf 17623916009552) (lf 210303) (lf 210303)))) (node (node (node (lf 11279883) (lf 26221245484) (lf 11279883) (lf 11279883)) (node (lf 12806297306258) (lf 12528171117598) (lf 12806297306258) (lf 12806297306258)) (node (lf 108115) (lf 13768891338810) (lf 108115) (lf 108115)) (node (lf 63035) (lf 8316178236731428) (lf 63035) (lf 63035))) (node (node (lf 24870465161) (lf 14594750326842) (lf 24870465161) (lf 24870465161)) (node (lf 24878338713) (lf 12529524829224) (lf 24878338713) (lf 24878338713)) (node (lf 63059) (lf 15420037840968) (lf 63059) (lf 63059)) (node (lf 199973) (lf 34404333610) (lf 199973) (lf 199973))) (node (node (lf 6415535501558918) (lf 30107562080) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25954186935) (lf 17479744648236) (lf 25954186935) (lf 25954186935)) (node (lf 62247653) (lf 16243326232126) (lf 62247653) (lf 62247653)) (node (lf 217429) (lf 8317830188539960) (lf 217429) (lf 217429))) (node (node (lf 6589011495) (lf 12802255254552) (lf 6589011495) (lf 6589011495)) (node (lf 14114132489) (lf 7895478939196462) (lf 14114132489) (lf 14114132489)) (node (lf 121572) (lf 12113702576142) (lf 121572) (lf 121572)) (lf 13216056901656))) (node (node (node (lf 27829026447) (lf 51179564) (lf 27829026447) (lf 27829026447)) (node (lf 21173666604052) (lf 7894514719031326) (lf 21173666604052) (lf 21173666604052)) (node (lf 8600134121530516) (lf 15418156695610) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13449173917031518) (lf 8319476771639332) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 79509) (lf 14594341644352) (lf 79509) (lf 79509)) (node (lf 5660817894048293930) (lf 13766475419688) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 49757) (lf 31514700) (lf 49757) (lf 49757)) (node (lf 208177) (lf 8175442357940272) (lf 208177) (lf 208177))) (node (node (lf 6587435529) (lf 7892177451498520) (lf 6587435529) (lf 6587435529)) (node (lf 25683648159) (lf 28476217388) (lf 25683648159) (lf 25683648159)) (node (lf 61197991) (lf 6203737748031496) (lf 61197991) (lf 61197991)) (node (lf 220075) (lf 16245742149692) (lf 220075) (lf 220075))) (node (node (lf 14910508559) (lf 8950594840072216) (lf 14910508559) (lf 14910508559)) (node (lf 8177645701663940) (lf 7471893155181622) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8953285932850350) (lf 17614236567572) (lf 8953285932850350) (lf 8953285932850350)) (lf 17476664491032))))) (node (node (node (node (node (lf 5639) (lf 11979107884062) (lf 5639) (lf 5639)) (node (lf 25682075303) (lf 20432590872) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701662856) (lf 7050093003833398) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15195755057) (lf 17616115622932) (lf 15195755057) (lf 15195755057))) (node (node (lf 46472841) (lf 12805219316782) (lf 46472841) (lf 46472841)) (node (lf 8470160935) (lf 7472852006637598) (lf 8470160935) (lf 8470160935)) (node (lf 45591) (lf 17479744679994) (lf 45591) (lf 45591)) (node (lf 34560931575) (lf 34423785508) (lf 34560931575) (lf 34560931575))) (node (node (lf 16530971) (lf 26222846016) (lf 16530971) (lf 16530971)) (node (lf 33738815147) (lf 22577977384) (lf 33738815147) (lf 33738815147)) (node (lf 115421) (lf 14596209420366) (lf 115421) (lf 115421)) (node (lf 220469) (lf 14317294483504) (lf 220469) (lf 220469))) (node (node (lf 14107828777) (lf 6415121007530008) (lf 14107828777) (lf 14107828777)) (node (lf 8950050334534830) (lf 14596199980076) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 16267923017) (lf 6203875186985992) (lf 16267923017) (lf 16267923017)) (node (lf 209257) (lf 32809996348) (lf 209257) (lf 209257)))) (node (node (node (lf 43848327) (lf 26213933086) (lf 43848327) (lf 43848327)) (node (lf 8386960790473870) (lf 11566090047518) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485732878) (lf 17479207786550) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32946899156) (lf 7329778860313636) (lf 32946899156) (lf 32946899156))) (node (node (lf 22292997) (lf 17478143769646) (lf 22292997) (lf 22292997)) (node (lf 25683644055) (lf 14589766969374) (lf 25683644055) (lf 25683644055)) (node (lf 114327) (lf 14182011411520) (lf 114327) (lf 114327)) (node (lf 67485888) (lf 8175441015762982) (lf 67485888) (lf 67485888))) (node (node (lf 18979) (lf 17481633430600) (lf 18979) (lf 18979)) (node (lf 17070637) (lf 12530312829996) (lf 17070637) (lf 17070637)) (node (lf 17622443339984) (lf 14527762571272) (lf 17622443339984) (lf 17622443339984)) (node (lf 211265) (lf 16799273900080) (lf 211265) (lf 211265))) (node (node (lf 6486041818646664) (lf 20430477336) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34410429624) (lf 7049404735319086) (lf 34410429624) (lf 34410429624)) (node (lf 29153899) (lf 13487288907784) (lf 29153899) (lf 29153899)) (node (lf 219513) (lf 34423798846) (lf 219513) (lf 219513)))) (node (node (node (lf 9293627408781828) (lf 15419379335208) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25950510761) (lf 14589757511710) (lf 25950510761) (lf 25950510761)) (node (lf 15187877449) (lf 7050093540704314) (lf 15187877449) (lf 15187877449)) (node (lf 66973367) (lf 8174890991509540) (lf 66973367) (lf 66973367))) (node (node (lf 41758343) (lf 26220224566) (lf 41758343) (lf 41758343)) (node (lf 16255315481) (lf 22577961000) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 17481623705672) (lf 56994505) (lf 56994505)) (node (lf 218393) (lf 12254899627050) (lf 218393) (lf 218393))) (node (node (lf 85543) (lf 17482438736974) (lf 85543) (lf 85543)) (node (lf 8471207455) (lf 15417615608876) (lf 8471207455) (lf 8471207455)) (node (lf 124611) (lf 15967641970232) (lf 124611) (lf 124611)) (node (lf 216397) (lf 17623908145202) (lf 216397) (lf 216397))) (node (node (lf 6588487205) (lf 7471614250740760) (lf 6588487205) (lf 6588487205)) (node (lf 20746823) (lf 7472854154121262) (lf 20746823) (lf 20746823)) (node (lf 29678157) (lf 16799263414280) (lf 29678157) (lf 29678157)) (node (lf 219519) (lf 16799557016680) (lf 219519) (lf 219519)))) (node (node (node (lf 9502945590383622) (lf 42768428) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 16020019) (lf 8949358694788126) (lf 16020019) (lf 16020019)) (node (lf 108227) (lf 24993896506) (lf 108227) (lf 108227)) (node (lf 65922747) (lf 14315683870756) (lf 65922747) (lf 65922747))) (node (node (lf 14863981684872) (lf 25007288378) (lf 14863981684872) (lf 14863981684872)) (node (lf 24878076056) (lf 7894103744345128) (lf 24878076056) (lf 24878076056)) (node (lf 113355) (lf 14596199980108) (lf 113355) (lf 113355)) (node (lf 200999) (lf 8389846321647658) (lf 200999) (lf 200999))) (node (node (lf 86569) (lf 51179632) (lf 86569) (lf 86569)) (node (lf 25954184863) (lf 15418957791276) (lf 25954184863) (lf 25954184863)) (node (lf 62245573) (lf 32810051176) (lf 62245573) (lf 62245573)) (node (lf 217431) (lf 16799275997240) (lf 217431) (lf 217431))) (node (node (lf 6589009423) (lf 7472301445513240) (lf 6589009423) (lf 6589009423)) (node (lf 31325523653) (lf 14591914453038) (lf 31325523653) (lf 31325523653)) (node (lf 17074804303) (lf 32786380814) (lf 17074804303) (lf 17074804303)) (lf 26212341784)))) (node (node (node (node (lf 99975) (lf 12803741611038) (lf 99975) (lf 99975)) (node (lf 25681548967) (lf 14176644799512) (lf 25681548967) (lf 25681548967)) (node (lf 10891859525) (lf 13768342933558) (lf 10891859525) (lf 10891859525)) (node (lf 15195218481) (lf 17616920932372) (lf 15195218481) (lf 15195218481))) (node (node (lf 107145) (lf 13767291998254) (lf 107145) (lf 107145)) (node (lf 5588619149531696150) (lf 8950595645378590) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 36375) (lf 7895069038252096) (lf 36375) (lf 36375)) (node (lf 34560925375) (lf 6274935152992294) (lf 34560925375) (lf 34560925375))) (node (node (lf 25677346447) (lf 17480969944128) (lf 25677346447) (lf 25677346447)) (node (lf 17205419664538) (lf 14178792283176) (lf 17205419664538) (lf 17205419664538)) (node (lf 65119) (lf 15421646356564) (lf 65119) (lf 65119)) (node (lf 220471) (lf 34405906480) (lf 220471) (lf 220471))) (node (node (lf 22726658697) (lf 11565302566936) (lf 22726658697) (lf 22726658697)) (node (lf 17071677) (lf 17482429013036) (lf 17071677) (lf 17071677)) (node (lf 16267907625) (lf 11700580406280) (lf 16267907625) (lf 16267907625)) (node (lf 213361) (lf 34421659708) (lf 213361) (lf 213361)))) (node (node (node (lf 52240007) (lf 17480961031198) (lf 52240007) (lf 52240007)) (node (lf 15179472429) (lf 7259546749259806) (lf 15179472429) (lf 15179472429)) (node (lf 32132931215) (lf 14180671331382) (lf 32132931215) (lf 32132931215)) (node (lf 32946899156) (lf 11704338502692) (lf 32946899156) (lf 32946899156))) (node (node (lf 55915157) (lf 13218609922102) (lf 55915157) (lf 55915157)) (node (lf 8668024526163094) (lf 21237915678) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111193) (lf 14594330372160) (lf 111193) (lf 111193)) (node (lf 218023) (lf 34403285030) (lf 218023) (lf 218023))) (node (node (lf 84643) (lf 28505319500) (lf 84643) (lf 84643)) (node (lf 8740697647) (lf 14179586563116) (lf 8740697647) (lf 8740697647)) (node (lf 118501) (lf 15348108648484) (lf 118501) (lf 118501)) (node (lf 219457) (lf 6697698987634738) (lf 219457) (lf 219457))) (node (node (lf 8175442375035016) (lf 6556270813797400) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 35395) (lf 7893829671742510) (lf 35395) (lf 35395)) (node (lf 62773995) (lf 32784807944) (lf 62773995) (lf 62773995)) (node (lf 211325) (lf 8390124689217604) (lf 211325) (lf 211325)))) (node (node (node (lf 27017941639) (lf 26216558632) (lf 27017941639) (lf 27017941639)) (node (lf 25816292520) (lf 17475986544670) (lf 25816292520) (lf 25816292520)) (node (lf 15192072781) (lf 13219133423674) (lf 15192072781) (lf 15192072781)) (node (lf 25854794584120) (lf 6486178557617188) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 78361) (lf 13219146793018) (lf 78361) (lf 78361)) (node (lf 31748649) (lf 11979766914088) (lf 31748649) (lf 31748649)) (node (lf 56988313) (lf 14183087250504) (lf 56988313) (lf 56988313)) (node (lf 217375) (lf 8175441552633898) (lf 217375) (lf 217375))) (node (node (lf 5299825134215644166) (lf 28496945236) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062194735) (lf 13768878748716) (lf 17062194735) (lf 17062194735)) (node (lf 117349) (lf 34418290744) (lf 117349) (lf 117349)) (node (lf 215375) (lf 16242520913976) (lf 215375) (lf 215375))) (node (node (lf 14641550885) (lf 8949357889481752) (lf 14641550885) (lf 14641550885)) (node (lf 8106588688450694) (lf 8950597792862254) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28613165) (lf 11289068849166) (lf 28613165) (lf 28613165)) (node (lf 21917358104) (lf 34423822444) (lf 21917358104) (lf 21917358104)))) (node (node (node (lf 41754247) (lf 28496930860) (lf 41754247) (lf 41754247)) (node (lf 16016917) (lf 7894102402167838) (lf 16016917) (lf 16016917)) (node (lf 11969020535546948) (lf 14181206105146) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 51034773596) (lf 34402760740) (lf 51034773596) (lf 51034773596))) (node (node (lf 79387) (lf 13769707917376) (lf 79387) (lf 79387)) (node (lf 8471737907) (lf 13216717504552) (lf 8471737907) (lf 8471737907)) (node (lf 128715) (lf 17482429013068) (lf 128715) (lf 128715)) (node (lf 197931) (lf 34423788586) (lf 197931) (lf 197931))) (node (node (lf 14103629349) (lf 34142485624) (lf 14103629349) (lf 14103629349)) (node (lf 34276212383) (lf 14183076237356) (lf 34276212383) (lf 34276212383)) (node (lf 60132005) (lf 67233875) (lf 60132005) (lf 60132005)) (node (lf 218459) (lf 32798964796) (lf 218459) (lf 218459))) (node (node (lf 14911036943) (lf 8950045084254232) (lf 14911036943) (lf 14911036943)) (node (lf 31327621829) (lf 8952247060316206) (lf 31327621829) (lf 31327621829)) (node (lf 34288291503) (lf 16799264987150) (lf 34288291503) (lf 34288291503)) (lf 20430472728)))) (node (node (node (node (lf 9703941) (lf 13765814292510) (lf 9703941) (lf 9703941)) (node (lf 32123999887) (lf 14588961663000) (lf 32123999887) (lf 32123999887)) (node (lf 11687544482993220) (lf 13768352370742) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12955629020815408) (lf 34398566420) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 39660179) (lf 14591925725230) (lf 39660179) (lf 39660179)) (node (lf 24878343831) (lf 21235800094) (lf 24878343831) (lf 24878343831)) (node (lf 114393) (lf 14182002497600) (lf 114393) (lf 114393)) (node (lf 9024756338244798) (lf 8315628749348902) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 15281266961550) (lf 14595415386184) (lf 15281266961550) (lf 15281266961550)) (node (lf 17070651) (lf 14591109146664) (lf 17070651) (lf 17070651)) (node (lf 130783) (lf 17483234336852) (lf 130783) (lf 130783)) (node (lf 219451) (lf 8177091625394224) (lf 219451) (lf 219451))) (node (node (lf 31321313959) (lf 12527360038936) (lf 31321313959) (lf 31321313959)) (node (lf 17070641) (lf 17483234322476) (lf 17070641) (lf 17070641)) (node (lf 31333388969) (lf 7330462296989704) (lf 31333388969) (lf 31333388969)) (node (lf 219505) (lf 8319480261300286) (lf 219505) (lf 219505)))) (node (node (node (lf 70153) (lf 13423695911976) (lf 70153) (lf 70153)) (node (lf 15179471401) (lf 8948396622106654) (lf 15179471401) (lf 15179471401)) (node (lf 8389164252632206) (lf 14592988194870) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33354359) (lf 16790412350500) (lf 33354359) (lf 33354359))) (node (node (lf 14430743) (lf 24470394934) (lf 14430743) (lf 14430743)) (node (lf 17068599) (lf 12529507522600) (lf 17068599) (lf 17068599)) (node (lf 23374361) (lf 8952249476235328) (lf 23374361) (lf 23374361)) (node (lf 201993) (lf 17623368126502) (lf 201993) (lf 201993))) (node (node (lf 84517) (lf 51179596) (lf 84517) (lf 84517)) (node (lf 8740695583) (lf 23385365548) (lf 8740695583) (lf 8740695583)) (node (lf 117411) (lf 15972892200996) (lf 117411) (lf 117411)) (node (lf 209221) (lf 13080607619122) (lf 209221) (lf 209221))) (node (node (lf 5372024291182269986) (lf 7471064494922776) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 100933) (lf 12805196510254) (lf 100933) (lf 100933)) (node (lf 65920747) (lf 7331836686534664) (lf 65920747) (lf 65920747)) (node (lf 217469) (lf 8389851421921360) (lf 217469) (lf 217469)))) (node (node (node (lf 52777609) (lf 24470383660) (lf 52777609) (lf 52777609)) (node (lf 15492627) (lf 11978424736798) (lf 15492627) (lf 15492627)) (node (lf 54894281) (lf 7472855764734010) (lf 54894281) (lf 54894281)) (node (lf 25854790905912) (lf 17616119817252) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 14955017) (lf 26221254714) (lf 14955017) (lf 14955017)) (node (lf 16255308313) (lf 7471616398224424) (lf 16255308313) (lf 16255308313)) (node (lf 63069) (lf 14595404113992) (lf 63069) (lf 63069)) (node (lf 205089) (lf 15965762910250) (lf 205089) (lf 205089))) (node (node (lf 24606232199) (lf 17483252431956) (lf 24606232199) (lf 24606232199)) (node (lf 5733016363415923758) (lf 15418152481836) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 28625477) (lf 67151420) (lf 28625477) (lf 28625477)) (node (lf 211285) (lf 8316593237949496) (lf 211285) (lf 211285))) (node (node (lf 14645748269) (lf 7471889128649752) (lf 14645748269) (lf 14645748269)) (node (lf 14114132549) (lf 23383283758) (lf 14114132549) (lf 14114132549)) (node (lf 62248164) (lf 16789869710350) (lf 62248164) (lf 62248164)) (lf 13424765463576))) (node (node (node (lf 54345359) (lf 42786860) (lf 54345359) (lf 54345359)) (node (lf 14961173) (lf 13215365890078) (lf 14961173) (lf 14961173)) (node (lf 32939281045) (lf 14593522968634) (lf 32939281045) (lf 32939281045)) (node (lf 26129804081212) (lf 8176265381054500) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 95899) (lf 25789761088) (lf 95899) (lf 95899)) (node (lf 8202774043) (lf 7472853348814888) (lf 8202774043) (lf 8202774043)) (node (lf 113245) (lf 17483234322508) (lf 113245) (lf 113245)) (node (lf 198961) (lf 16791489242160) (lf 198961) (lf 198961))) (node (node (lf 14107824679) (lf 7047752515075096) (lf 14107824679) (lf 14107824679)) (node (lf 25684696735) (lf 26875039788) (lf 25684696735) (lf 25684696735)) (node (lf 29150759) (lf 7328125834763272) (lf 29150759) (lf 29150759)) (node (lf 215393) (lf 16244131530812) (lf 215393) (lf 215393))) (node (node (lf 8468059663) (lf 7895063669542936) (lf 8468059663) (lf 8468059663)) (node (lf 31329723081) (lf 7049680686969910) (lf 31329723081) (lf 31329723081)) (node (lf 16455422287022) (lf 6485214337452052) (lf 16455422287022) (lf 16455422287022)) (lf 21917397016)))) (node (node (node (node (lf 3936775) (lf 14594742986782) (lf 3936775) (lf 3936775)) (node (lf 8386960926004390) (lf 8952244107526168) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 106063) (lf 14592978753590) (lf 106063) (lf 106063)) (node (lf 65923827) (lf 17623900280852) (lf 65923827) (lf 65923827))) (node (node (lf 7400970914441363) (lf 23396671534) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33201943223) (lf 14177448008734) (lf 33201943223) (lf 33201943223)) (node (lf 108231) (lf 25801300032) (lf 108231) (lf 108231)) (node (lf 67501280) (lf 8175028698899494) (lf 67501280) (lf 67501280))) (node (node (lf 25461273) (lf 26886332488) (lf 25461273) (lf 25461273)) (node (lf 31291) (lf 8952246255009832) (lf 31291) (lf 31291)) (node (lf 34553049809) (lf 17484844953696) (lf 34553049809) (lf 34553049809)) (node (lf 203071) (lf 8389847126954032) (lf 203071) (lf 203071))) (node (node (lf 31321313957) (lf 20421040152) (lf 31321313957) (lf 31321313957)) (node (lf 34544647865) (lf 31514668) (lf 34544647865) (lf 34544647865)) (node (lf 16042568028328) (lf 7330599735944200) (lf 16042568028328) (lf 16042568028328)) (node (lf 213369) (lf 8390123883911230) (lf 213369) (lf 213369)))) (node (node (node (lf 9291426234108932) (lf 13766486691880) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 5480322201191733288) (lf 13215362734110) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 10892384841) (lf 8952248134058038) (lf 10892384841) (lf 10892384841)) (node (lf 33353271) (lf 12116655366180) (lf 33353271) (lf 33353271))) (node (node (lf 40185479) (lf 14594749278262) (lf 40185479) (lf 40185479)) (node (lf 8739122713) (lf 22568523816) (lf 8739122713) (lf 8739122713)) (node (lf 31765065) (lf 14595394672712) (lf 31765065) (lf 31765065)) (node (lf 203023) (lf 12117460672554) (lf 203023) (lf 203023))) (node (node (lf 30645766818) (lf 15420862808142) (lf 30645766818) (lf 30645766818)) (node (lf 17062723103) (lf 13768341875756) (lf 17062723103) (lf 17062723103)) (node (lf 118435) (lf 29976721456) (lf 118435) (lf 118435)) (node (lf 218441) (lf 34406430770) (lf 218441) (lf 218441))) (node (node (lf 16105367754402) (lf 8948808133663768) (lf 16105367754402) (lf 16105367754402)) (node (lf 28506688194) (lf 8949635720180782) (lf 28506688194) (lf 28506688194)) (node (lf 61707947) (lf 16795505303560) (lf 61707947) (lf 61707947)) (node (lf 211867) (lf 17624184446032) (lf 211867) (lf 211867)))) (node (node (node (lf 19668491) (lf 25812566060) (lf 19668491) (lf 19668491)) (node (lf 16655125669538) (lf 7260508821941278) (lf 16655125669538) (lf 16655125669538)) (node (lf 43603) (lf 8950599403475002) (lf 43603) (lf 43603)) (node (lf 33355323) (lf 16792291405860) (lf 33355323) (lf 33355323))) (node (node (lf 24870464137) (lf 15418170064954) (lf 24870464137) (lf 24870464137)) (node (lf 25952604825) (lf 8949360036965416) (lf 25952604825) (lf 25952604825)) (node (lf 42523) (lf 8952250549977160) (lf 42523) (lf 42523)) (node (lf 202021) (lf 8316591358901290) (lf 202021) (lf 202021))) (node (node (lf 8104935923207842) (lf 30115950688) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25954186927) (lf 13769684058156) (lf 25954186927) (lf 25954186927)) (node (lf 64344805) (lf 32804535358) (lf 64344805) (lf 64344805)) (node (lf 218453) (lf 8319479455993912) (lf 218453) (lf 218453))) (node (node (lf 8468586027) (lf 8949632767390744) (lf 8468586027) (lf 8468586027)) (node (lf 5912387943877872708) (lf 14179595492398) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 122479) (lf 8316175283941390) (lf 122479) (lf 122479)) (lf 13426107645976))) (node (node (node (lf 14179607584390) (lf 34134096940) (lf 14179607584390) (lf 14179607584390)) (node (lf 21173128153108) (lf 13215375327262) (lf 21173128153108) (lf 21173128153108)) (node (lf 8600133718083732) (lf 15418158792762) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 13449173917023294) (lf 16798733881380) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 113301) (lf 14594751899712) (lf 113301) (lf 113301)) (node (lf 5660817894048293914) (lf 8950596987555880) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 24422989) (lf 34124390476) (lf 24422989) (lf 24422989)) (node (lf 211253) (lf 8316179847344176) (lf 211253) (lf 211253))) (node (node (lf 14105727525) (lf 10878107794456) (lf 14105727525) (lf 14105727525)) (node (lf 34275684015) (lf 30089975852) (lf 34275684015) (lf 34275684015)) (node (lf 62770855) (lf 11288263542792) (lf 62770855) (lf 62770855)) (node (lf 202083) (lf 16383181627452) (lf 202083) (lf 202083))) (node (node (lf 23802500775) (lf 14176633788440) (lf 23802500775) (lf 23802500775)) (node (lf 7614145052117128) (lf 7894105623393334) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15195757161) (lf 16791213465620) (lf 15195757161) (lf 15195757161)) (lf 17480959458328))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13423693290526) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 32124526247) (lf 17475181254680) (lf 32124526247) (lf 32124526247)) (node (lf 104011) (lf 13218587115574) (lf 104011) (lf 104011)) (node (lf 15195742769) (lf 12664263700500) (lf 15195742769) (lf 15195742769))) (node (node (lf 54861449) (lf 13425308103726) (lf 54861449) (lf 54861449)) (node (lf 5586648824694721558) (lf 7895064474849310) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 42567) (lf 13769685110848) (lf 42567) (lf 42567)) (node (lf 34560931567) (lf 6274522836128806) (lf 34560931567) (lf 34560931567))) (node (node (lf 16530967) (lf 25812594752) (lf 16530967) (lf 16530967)) (node (lf 33737762475) (lf 22580074536) (lf 33737762475) (lf 33737762475)) (node (lf 113365) (lf 15420841050190) (lf 113365) (lf 113365)) (node (lf 210231) (lf 15966568216624) (lf 210231) (lf 210231))) (node (node (lf 14105727497) (lf 7048439709847576) (lf 14105727497) (lf 14105727497)) (node (lf 98881) (lf 15420836846636) (lf 98881) (lf 98881)) (node (lf 16270021193) (lf 7329775102217224) (lf 16270021193) (lf 16270021193)) (node (lf 207213) (lf 34420609084) (lf 207213) (lf 207213)))) (node (node (node (lf 52236935) (lf 21918969886) (lf 52236935) (lf 52236935)) (node (lf 90673) (lf 6766965536346142) (lf 90673) (lf 90673)) (node (lf 6020685853485730830) (lf 7473267544726582) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64349412) (lf 8174203796737060) (lf 64349412) (lf 64349412))) (node (node (lf 40184467) (lf 17480965225518) (lf 40184467) (lf 40184467)) (node (lf 6697699689188502) (lf 8951420279105566) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 102039) (lf 14182013508672) (lf 102039) (lf 102039)) (node (lf 199555) (lf 16792291930150) (lf 199555) (lf 199555))) (node (node (lf 20003) (lf 17481641819208) (lf 20003) (lf 20003)) (node (lf 31277) (lf 12805191785516) (lf 31277) (lf 31277)) (node (lf 52837) (lf 15352396292104) (lf 52837) (lf 52837)) (node (lf 213313) (lf 17623907620912) (lf 213313) (lf 213313))) (node (node (lf 8175442375036068) (lf 20432574488) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 34410429616) (lf 12530318601262) (lf 34410429616) (lf 34410429616)) (node (lf 28628555) (lf 14311925774344) (lf 28628555) (lf 28628555)) (node (lf 221561) (lf 8317831799152708) (lf 221561) (lf 221561)))) (node (node (node (lf 40178311) (lf 22591365160) (lf 40178311) (lf 40178311)) (node (lf 46489257) (lf 15414394378270) (lf 46489257) (lf 46489257)) (node (lf 15192072783) (lf 13219123986490) (lf 15192072783) (lf 15192072783)) (node (lf 64868023) (lf 8315628480913444) (lf 64868023) (lf 64868023))) (node (node (lf 48053911) (lf 26220228662) (lf 48053911) (lf 48053911)) (node (lf 17068569) (lf 22580058152) (lf 17068569) (lf 17068569)) (node (lf 56994457) (lf 7473269960645704) (lf 56994457) (lf 56994457)) (node (lf 220441) (lf 6697285597029418) (lf 220441) (lf 220441))) (node (node (lf 7394316839) (lf 17482447125582) (lf 7394316839) (lf 7394316839)) (node (lf 17062196783) (lf 24457014316) (lf 17062196783) (lf 17062196783)) (node (lf 124579) (lf 15972897443896) (lf 124579) (lf 124579)) (node (lf 218445) (lf 34423792690) (lf 218445) (lf 218445))) (node (node (lf 8200149547) (lf 7893826718952472) (lf 8200149547) (lf 8200149547)) (node (lf 54366919) (lf 7895066622332974) (lf 54366919) (lf 54366919)) (node (lf 29678125) (lf 17623897135112) (lf 29678125) (lf 29678125)) (node (lf 221567) (lf 34423820392) (lf 221567) (lf 221567)))) (node (node (node (lf 9505146761122822) (lf 51157036) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 14968357) (lf 7049677465744414) (lf 14968357) (lf 14968357)) (node (lf 124627) (lf 24995993658) (lf 124627) (lf 124627)) (node (lf 65918651) (lf 15964957603876) (lf 65918651) (lf 65918651))) (node (node (lf 14868143221908) (lf 26221277242) (lf 14868143221908) (lf 14868143221908)) (node (lf 13219017609368) (lf 12804400641064) (lf 13219017609368) (lf 13219017609368)) (node (lf 128733) (lf 15420836846668) (lf 128733) (lf 128733)) (node (lf 202023) (lf 17623369175082) (lf 202023) (lf 202023))) (node (node (lf 6587436581) (lf 34134097008) (lf 6587436581) (lf 6587436581)) (node (lf 34276212407) (lf 25799196716) (lf 34276212407) (lf 34276212407)) (node (lf 62245541) (lf 34420609107) (lf 62245541) (lf 62245541)) (node (lf 218455) (lf 17623909718072) (lf 218455) (lf 218455))) (node (node (lf 14911036967) (lf 7894513913724952) (lf 14911036967) (lf 14911036967)) (node (lf 27030030985) (lf 8951422426589230) (lf 27030030985) (lf 27030030985)) (node (lf 17074802255) (lf 34396993550) (lf 17074802255) (lf 17074802255)) (lf 14182424550424)))) (node (node (node (node (lf 83603) (lf 13425303909406) (lf 83603) (lf 83603)) (node (lf 23533014671) (lf 8951007156935704) (lf 23533014671) (lf 23533014671)) (node (lf 14649955909) (lf 7261748993757238) (lf 14649955909) (lf 14649955909)) (node (lf 15194169905) (lf 13076581087252) (lf 15194169905) (lf 15194169905))) (node (node (lf 107185) (lf 13770113454126) (lf 107185) (lf 107185)) (node (lf 5588619561984085014) (lf 14177439094814) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 60951) (lf 13769694548032) (lf 60951) (lf 60951)) (node (lf 34290392767) (lf 6486041387098150) (lf 34290392767) (lf 34290392767))) (node (node (lf 15277104901262) (lf 26894702664) (lf 15277104901262) (lf 15277104901262)) (node (lf 17205419660442) (lf 8951009304419368) (lf 17205419660442) (lf 17205419660442)) (node (lf 48671) (lf 15421648453716) (lf 48671) (lf 48671)) (node (lf 210235) (lf 8316592164207664) (lf 210235) (lf 210235))) (node (node (lf 31317118629) (lf 11565304664088) (lf 31317118629) (lf 31317118629)) (node (lf 17071673) (lf 15421642156076) (lf 17071673) (lf 17071673)) (node (lf 6489131342348980264) (lf 7330049980126216) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 215409) (lf 34422185020) (lf 215409) (lf 215409)))) (node (node (node (lf 43855495) (lf 22591330344) (lf 43855495) (lf 43855495)) (node (lf 15179472425) (lf 7892865451577374) (lf 15179472425) (lf 15179472425)) (node (lf 32132404879) (lf 8951011183467574) (lf 32132404879) (lf 32132404879)) (node (lf 64342228) (lf 6696735035905060) (lf 64342228) (lf 64342228))) (node (node (lf 28494080658) (lf 13426115510326) (lf 28494080658) (lf 28494080658)) (node (lf 8668436978551958) (lf 17475986579486) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 25473621) (lf 8951424842508352) (lf 25473621) (lf 25473621)) (node (lf 220075) (lf 8175853332626470) (lf 220075) (lf 220075))) (node (node (lf 85667) (lf 30107549772) (lf 85667) (lf 85667)) (node (lf 8740697631) (lf 14591904996396) (lf 8740697631) (lf 8740697631)) (node (lf 120549) (lf 15349182394404) (lf 120549) (lf 120549)) (node (lf 220481) (lf 8316180115779634) (lf 220481) (lf 220481))) (node (node (lf 87595) (lf 6767377047903256) (lf 87595) (lf 87595)) (node (lf 101059) (lf 12530328038446) (lf 101059) (lf 101059)) (node (lf 65919723) (lf 34395420680) (lf 65919723) (lf 65919723)) (node (lf 212349) (lf 16799279142980) (lf 212349) (lf 212349)))) (node (node (node (lf 27022135943) (lf 17480963652648) (lf 27022135943) (lf 27022135943)) (node (lf 91699) (lf 6767377853209630) (lf 91699) (lf 91699)) (node (lf 15192072777) (lf 8950049647657018) (lf 15192072777) (lf 15192072777)) (node (lf 25854794575928) (lf 12254094320676) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 6565385) (lf 13426116558906) (lf 6565385) (lf 6565385)) (node (lf 31748633) (lf 11979769011240) (lf 31748633) (lf 31748633)) (node (lf 15422343712920) (lf 8951013599386696) (lf 15422343712920) (lf 15422343712920)) (node (lf 218399) (lf 8316179042037802) (lf 218399) (lf 218399))) (node (node (lf 5299825684776764422) (lf 28505333844) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062194719) (lf 24984450092) (lf 17062194719) (lf 17062194719)) (node (lf 28627557) (lf 31730751548) (lf 28627557) (lf 28627557)) (node (lf 216399) (lf 32797390904) (lf 216399) (lf 216399))) (node (node (lf 14645746219) (lf 7049676660438040) (lf 14645746219) (lf 14645746219)) (node (lf 102985) (lf 14179586578478) (lf 102985) (lf 102985)) (node (lf 6561189211801688108) (lf 8174063404992526) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 26212325400) (lf 34423823470) (lf 26212325400) (lf 26212325400)))) (node (node (node (lf 45948551) (lf 28505319468) (lf 45948551) (lf 45948551)) (node (lf 13388309) (lf 12803058463774) (lf 13388309) (lf 13388309)) (node (lf 6128138514200037396) (lf 14181208202298) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 51034773564) (lf 8175853064191012) (lf 51034773564) (lf 51034773564))) (node (node (lf 15482395) (lf 13770118172736) (lf 15482395) (lf 15482395)) (node (lf 8471737899) (lf 13216719601704) (lf 8471737899) (lf 8471737899)) (node (lf 104091) (lf 15421642156108) (lf 104091) (lf 104091)) (node (lf 199979) (lf 12255704933424) (lf 199979) (lf 199979))) (node (node (lf 7663276583) (lf 10878089968664) (lf 7663276583) (lf 7663276583)) (node (lf 25684700847) (lf 14595394670636) (lf 25684700847) (lf 25684700847)) (node (lf 118375) (lf 67234003) (lf 118375) (lf 118375)) (node (lf 207763) (lf 34409577532) (lf 207763) (lf 207763))) (node (node (lf 8468059687) (lf 13764316401688) (lf 8468059687) (lf 8468059687)) (node (lf 28104297097) (lf 23385399342) (lf 28104297097) (lf 28104297097)) (node (lf 34288279215) (lf 17623898707982) (lf 34288279215) (lf 34288279215)) (lf 20430489112)))) (node (node (node (node (lf 18092549) (lf 13770109259806) (lf 18092549) (lf 18092549)) (node (lf 32128196263) (lf 8951419473799192) (lf 32128196263) (lf 32128196263)) (node (lf 11688645606021706) (lf 13768354467894) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12955628752379952) (lf 16793092520980) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 40708755) (lf 14594747181102) (lf 40708755) (lf 40708755)) (node (lf 33200369331) (lf 21237897246) (lf 33200369331) (lf 33200369331)) (node (lf 111303) (lf 14594320930880) (lf 111303) (lf 111303)) (node (lf 9024755801373886) (lf 17615851905062) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 17055257) (lf 14595423774792) (lf 17055257) (lf 17055257)) (node (lf 8740173357) (lf 8951421621282856) (lf 8740173357) (lf 8740173357)) (node (lf 114335) (lf 17483234340948) (lf 114335) (lf 114335)) (node (lf 220475) (lf 8317829114798128) (lf 220475) (lf 220475))) (node (node (lf 31317118601) (lf 12802238994456) (lf 31317118601) (lf 31317118601)) (node (lf 17068593) (lf 30094180396) (lf 17068593) (lf 17068593)) (node (lf 31332864681) (lf 8174887233413128) (lf 31332864681) (lf 31332864681)) (node (lf 210291) (lf 8389849006002238) (lf 210291) (lf 210291)))) (node (node (node (lf 9804452359) (lf 13424769657896) (lf 9804452359) (lf 9804452359)) (node (lf 15183667757) (lf 11978407434270) (lf 15183667757) (lf 15183667757)) (node (lf 8389164252630158) (lf 8951423500331062) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 31780455) (lf 17615046071332) (lf 31780455) (lf 31780455))) (node (node (lf 14433815) (lf 26220206134) (lf 14433815) (lf 14433815)) (node (lf 14970409) (lf 12804386478120) (lf 14970409) (lf 14970409)) (node (lf 25473609) (lf 25801318464) (lf 25473609) (lf 25473609)) (node (lf 206089) (lf 16799271278630) (lf 206089) (lf 206089))) (node (node (lf 11817509) (lf 34134096972) (lf 11817509) (lf 11817509)) (node (lf 17062723127) (lf 17478134029356) (lf 17062723127) (lf 17062723127)) (node (lf 120551) (lf 16246159497252) (lf 120551) (lf 120551)) (node (lf 213321) (lf 16241715607602) (lf 213321) (lf 213321))) (node (node (lf 5372023466279846922) (lf 7893276963134488) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 11428729413) (lf 7260785847333934) (lf 11428729413) (lf 11428729413)) (node (lf 62772939) (lf 8177086256685064) (lf 62772939) (lf 62772939)) (node (lf 219517) (lf 8390126299830352) (lf 219517) (lf 219517)))) (node (node (node (lf 27022144137) (lf 26220194860) (lf 27022144137) (lf 27022144137)) (node (lf 32664022707) (lf 6556821374921758) (lf 32664022707) (lf 32664022707)) (node (lf 59089615) (lf 7895068232945722) (lf 59089615) (lf 59089615)) (node (lf 128635) (lf 12666411184164) (lf 128635) (lf 128635))) (node (node (lf 5047131659050690568) (lf 14182433463354) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25952612009) (lf 7893828866436136) (lf 25952612009) (lf 25952612009)) (node (lf 47643) (lf 8951425916250184) (lf 47643) (lf 47643)) (node (lf 206113) (lf 16240641865770) (lf 206113) (lf 206113))) (node (node (lf 24607805063) (lf 30107557984) (lf 24607805063) (lf 24607805063)) (node (lf 5733016363415923742) (lf 24993887276) (lf 5733016363415923742) (lf 5733016363415923742)) (node (lf 28625445) (lf 67216956) (lf 28625445) (lf 28625445)) (node (lf 212309) (lf 16793101958200) (lf 212309) (lf 212309))) (node (node (lf 14645746213) (lf 7894101596861464) (lf 14645746213) (lf 14645746213)) (node (lf 10890807817) (lf 23385380910) (lf 10890807817) (lf 10890807817)) (node (lf 121578) (lf 11701385712654) (lf 121578) (lf 121578)) (lf 12803740038168))) (node (node (node (lf 54353551) (lf 51175468) (lf 54353551) (lf 54353551)) (node (lf 16009749) (lf 7261196016713758) (lf 16009749) (lf 16009749)) (node (lf 8600134121530564) (lf 14593525065786) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 51031095356) (lf 8177090014781476) (lf 51031095356) (lf 51031095356))) (node (node (lf 41760403) (lf 26222827584) (lf 41760403) (lf 41760403)) (node (lf 8471209515) (lf 7895065817026600) (lf 8471209515) (lf 8471209515)) (node (lf 25475669) (lf 30094180428) (lf 25475669) (lf 25475669)) (node (lf 201009) (lf 12668021796912) (lf 201009) (lf 201009))) (node (node (lf 14103629321) (lf 10878098357272) (lf 14103629321) (lf 14103629321)) (node (lf 34275686063) (lf 17481623703596) (lf 34275686063) (lf 34275686063)) (node (lf 62771943) (lf 7328538151626760) (lf 62771943) (lf 62771943)) (node (lf 217441) (lf 34411153468) (lf 217441) (lf 217441))) (node (node (lf 14910510607) (lf 13764325838872) (lf 14910510607) (lf 14910510607)) (node (lf 31327621769) (lf 12806270252086) (lf 31327621769) (lf 31327621769)) (node (lf 17486886575278) (lf 11289874155540) (lf 17486886575278) (lf 17486886575278)) (lf 20432586264)))) (node (node (node (node (lf 10228231) (lf 15415081746462) (lf 10228231) (lf 10228231)) (node (lf 8385998717799566) (lf 20432609304) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14919441935) (lf 15417615620150) (lf 14919441935) (lf 14919441935)) (node (lf 64349875) (lf 34423777300) (lf 64349875) (lf 64349875))) (node (node (lf 76309) (lf 26218127406) (lf 76309) (lf 76309)) (node (lf 24878337687) (lf 14177450105886) (lf 24878337687) (lf 24878337687)) (node (lf 126675) (lf 17480549963840) (lf 126675) (lf 126675)) (node (lf 67501248) (lf 17616120341542) (lf 67501248) (lf 67501248))) (node (node (lf 38671498264) (lf 26894721096) (lf 38671498264) (lf 38671498264)) (node (lf 16021037) (lf 22580092968) (lf 16021037) (lf 16021037)) (node (lf 15491736383696) (lf 34124394608) (lf 15491736383696) (lf 15491736383696)) (node (lf 205119) (lf 16798737027120) (lf 205119) (lf 205119))) (node (node (lf 31317117577) (lf 14176633772056) (lf 31317117577) (lf 31317117577)) (node (lf 34544647857) (lf 34124390444) (lf 34544647857) (lf 34544647857)) (node (lf 31333126312) (lf 7331012052807688) (lf 31333126312) (lf 31333126312)) (node (lf 214393) (lf 16799277570110) (lf 214393) (lf 214393)))) (node (node (node (lf 9293625257364484) (lf 13770111881256) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 10703752285149224) (lf 13765120645150) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 13040393805) (lf 24459141174) (lf 13040393805) (lf 13040393805)) (node (lf 31247927) (lf 6697147352768548) (lf 31247927) (lf 31247927))) (node (node (lf 48050839) (lf 15417633194038) (lf 48050839) (lf 48050839)) (node (lf 16257413687) (lf 14178781255720) (lf 16257413687) (lf 16257413687)) (node (lf 23368217) (lf 15420031539272) (lf 23368217) (lf 23368217)) (node (lf 204047) (lf 8174891796815914) (lf 204047) (lf 204047))) (node (node (lf 30645766818) (lf 27691638862) (lf 30645766818) (lf 30645766818)) (node (lf 8471211567) (lf 24447577132) (lf 8471211567) (lf 8471211567)) (node (lf 124651) (lf 16246162642992) (lf 124651) (lf 124651)) (node (lf 211277) (lf 8316592432643122) (lf 211277) (lf 211277))) (node (node (lf 31452649122) (lf 6556820569615384) (lf 31452649122) (lf 31452649122)) (node (lf 30654171842) (lf 13217522810926) (lf 30654171842) (lf 30654171842)) (node (lf 29678187) (lf 17620139024392) (lf 29678187) (lf 29678187)) (node (lf 213375) (lf 8390129521055848) (lf 213375) (lf 213375)))) (node (node (node (lf 73231) (lf 26222821420) (lf 73231) (lf 73231)) (node (lf 16654588003474) (lf 7471615056047134) (lf 16654588003474) (lf 16654588003474)) (node (lf 42563) (lf 14181197191226) (lf 42563) (lf 42563)) (node (lf 66975475) (lf 17616925126692) (lf 66975475) (lf 66975475))) (node (node (lf 29173822101) (lf 15419384053818) (lf 29173822101) (lf 29173822101)) (node (lf 13219017609368) (lf 7049678807921704) (lf 13219017609368) (lf 13219017609368)) (node (lf 63051) (lf 26875060296) (lf 63051) (lf 63051)) (node (lf 207141) (lf 8176266186360874) (lf 207141) (lf 207141))) (node (node (lf 8104385361822854) (lf 17484854656096) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25954186911) (lf 25789759532) (lf 25954186911) (lf 25954186911)) (node (lf 61196997) (lf 16248963387475) (lf 61196997) (lf 61196997)) (node (lf 221525) (lf 16798739124280) (lf 221525) (lf 221525))) (node (node (lf 6589011471) (lf 7050088977301528) (lf 6589011471) (lf 6589011471)) (node (lf 5911824443228325896) (lf 14179597589550) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 17075330639) (lf 16792285638670) (lf 17075330639) (lf 17075330639)) (lf 13765812719640))) (node (node (node (lf 73353) (lf 34142485548) (lf 73353) (lf 73353)) (node (lf 21173666596884) (lf 13215377424414) (lf 21173666596884) (lf 21173666596884)) (node (lf 45651) (lf 8952248670928954) (lf 45651) (lf 45651)) (node (lf 13449173914926142) (lf 17623367602212) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 57750676) (lf 15418975371328) (lf 57750676) (lf 57750676)) (node (lf 5660817894048289818) (lf 14178781272104) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 47701) (lf 34124394572) (lf 47701) (lf 47701)) (node (lf 212277) (lf 16792294551600) (lf 212277) (lf 212277))) (node (node (lf 7661177353) (lf 10878109891608) (lf 7661177353) (lf 7661177353)) (node (lf 34275683999) (lf 29399084) (lf 34275683999) (lf 34275683999)) (node (lf 64868007) (lf 7329637663262728) (lf 64868007) (lf 64868007)) (node (lf 207203) (lf 34414305340) (lf 207203) (lf 207203))) (node (node (lf 25682075307) (lf 14588952221720) (lf 25682075307) (lf 25682075307)) (node (lf 8177095005538440) (lf 12806279689270) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 15195757137) (lf 6486176410133524) (lf 15195757137) (lf 15195757137)) (lf 11566791020574))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a03d0a7cbf26d3a0ce1499b0e1489b6200c84ae140a0426bf824a1da8ab200d829e6c783962ad8db23d4836b3718dda0da4ab78109afe09282720fc82ca6db9b7a2ad8db90a7c26683385266c385226d8a03a2fc9b4e00c850217583868109afe0928b662b7837e38e81021018f326ba9b76373829d2fccbf26dc4dbb3158b362cf88e62bc87f92fce0ce00c852214a83866d3a0426bf83ae6d89a4e0409fca6ba871a08494792b7c1026ba871a08486a52a6c26630f84bd294c26631184bd1e0cede3994403100837d11ec7360c8840a12643f38109afe2a9824a09c9b3a0fc44332988a7e2ec43f30b69b0d0a5cac6313403300c9b6e81c9b7900cc266831a0426bf8aa60e1847a6d387366d8843209985021499b0e2b982da00c8db23d4829500ce0426bf824a00c82710a5e0426bf824a3718dda0a5836a0ec83f111ec432099a0426bf824a832850214885266d89b0e00c847a6db8aa62b982da09c8db23d48dc60a583b20f783f30fc8bf26c7447b832852e14a83860999a4a69383426de8c3e8128aba04c8c561748a0e263a0b223c4033099a0426bf80326bb81328129b7910cc2668109afe10c9b1e0e59b4d10cdb4e8109afe0eba05e6dc429f2ba80420a7436b0f785de0da8366294800a0a743d71e480250e1db2a8109afe0e182ce6c382ca14982660be9b6e2bd82c201780620049a4a69384be2988c4225585ca2668b390e1db2a0e185261e085d60f5847a6c78a9a830a0426bf838a0ec82660929fa636e9aee6dd803210c82726ba8db202d8f52376836511edb2a0e187820f583b28109afe108841a6dd9b626d383a211e9fae3029b6e2ad832a82543d71758526099a0426bfa0c22b782b60b1832a2be9b6e6dd8aa63028dba6c786026d39b620e883d611e4dbb099a0426bf824a0e283c22d5836a3788f3236e827200c9fa66bb4adf149826600484bd1f2c01213147830e1852683246ab09984ba29f838111ec7821c58db682284790e1db2a0999b0e1aa83b280383ce0f19b766d88b7218083851aadb2a1aa8f5236c9b4e1e0e0426bf824a0e89b7a30f87826dc8aae09ca02a00d9b6a2b488ea31547830998c3e82ea0426bf824a6929a4e2b18ade09ca02a2ac8aa67e99b6a6db852e1d788ea1f287812b7cac68109afe00d80326daa0ae6bb46ab6c39b2a8338e323768dc6099a0426bf824a140a0be14882922b78a522ba9b6200280426dd9aea834836e6c78b7210a83861759b4e1c586aa33c8be5834e0428349afd833c266833a0c212f60d30e89b4d833e04204ca029832c266831c4ba830cc3e6de60bf8109afe09285021499b0e0b3829582ec52a04d84bd82dcabe17085d214a852e06fa0b31f289562bc8b3981ccaba81c607726289552a6ca9a81d60af23a8c5d82ac0620b05b3b097a0426bf9b4e80a84d66ce9b7a1498c3e7e94f0337c8f323c060a72b38285828cac20a1609f3de8f35826cb762794d8f3238481358cd6236360972bd8b351e1c75e1e160930188955823c0560af608b3d58ded2fccbf26dd427b0968279821c13281260833d48dc50a0c25a2b5828181fcaee2cd4d533548dcd36acf1236a4c8f3718f5237a42b32a580260ac8a960098c8e81ec1921574d4f3768d4e37a847d81ddb7a81ccc3e313606f3d58ddd80ec3de80e9b1d81ac1ea186603b0ec83f280e60672b582870968285818c75e2b6877d817cb660e0605b0968ac209e60573d48dd9810c25a8106053262a04f28388f5812cc3e1304277096827509fc25a2b6827d811cb7a0e060436de8ad60a1603f2d98bb13becd523be8a5580edb7680dcb720df4bb7281898628f4baf2eb8a5e2ed603309480420f88299364cf7a364602f2bb8b31365c9223658f423b1602b6bf9b4e13b9aed809c26607981ea130601b8069f8d808c03e2b98299807d58e2c596e9806df9a2fe9f9d514c3560d28ac22cc4d5f3cf8f423944b432d094525458b125444d5b3d18f4a3568d5e39d8d8a1f0891a06b60173d1a0133c98e75803db0e6ca83b66c7600b288899222c8a3d801c0da7f64b432d094662c394612d0cb162c695592cfcb422968b3d800ca2223189862555fff0b982ce6c05fdb078821d1f8ca267f647cb1f887ca2554ccb2dd837d202c6223338cca2a547ff202892e1ff5ffb1d788ea2b487857fdc25a2b682857fccb6e2da89e57fbc1e60095feb26681d12c9cee62c8cf623ab4a4f2c98a4e2c85fe73d88ee57f8c81220a4d0b28a895634289e57f7c8423a8cd5e3a85fdb1e3886d34accc634a5fd73318c461304bf32dc83852fbcbf229b8bed7f4cd9e3bd8f89185c3760df81ea2dd81d72de89e5071c1d624d81c5184c61627886117f3caba2cc5fcb07c82217f1c56a1959fc312885157efc4a218a84f57eec9821628c9d7eccc062ff9f0153fc1ca07380a217053d77ec94fe65982324f55fb37ec955608b94357edc1e20885fb308e82364bf5faf6dd9b723009b297eaca8629782857e9c13212f5fa30928271) (ReplayFast.packedGroup 6 0x22e89fa32a88e22f6cb223ce44b322d817e55b944a417906208d957216ca0fe249898e266958255d8bda071808e7fb811a009957a1de813a12c876e2248c527d44bdb563a0fe263958227b899a55d956e51289722878bda3ab8f623b98a36224957984bc08e00960ff55b944a08d957222d85b205f905e41881ce83f81d183bd56e5128a1e56389ea2828a0e561958255e897208c88ba4c1a0ee26695761db88922368b2628d60ef55b944a282958608d957222d82324c185b205f958e25c957a27a8a1e07381d22f680a63ab95763d888923b98a3555bc8b65638a2e078a106063822255ca0ee19486fe55b95922868c6a32e8cfa3dd8f7a3cda12e4c189821698c9d84be12e5618a0a28b88b6063905e418899684c8a3d84dc592327613328b81e2087a0060439fe6072612f28b88b606381e2088a10655c821e417906208e93068019fe603f802607188d2148813984aca46044874d83dcc6a6cf6053231a05182bc51655ac5fa3848e173d88e2122de0f65618a0a288a0ae51288b6563956a31c8e164c1898280295767ee8f363ce8f7a3d88f763aba03a5648d36290898655e9582280a0e722e876e236603b32ca029385e0f65618a0a288956a82b944a05b88b656389962908d365648cb21a7a02a3e08f42385a0e683d958622d8a2228289962908d36564a0ae512956a32ca02a3dd8f7a3aa958e07fa03a04f9582847c8ba25989fe2384e0f3de8e0d83de0ae51289f6563897255a8a1e31c957a15d8c9e3cf8f423ba8a362269589839c1ea7f0956d82bc8b682b95928358182062905e4188025796c4a279660af82b9586418905e22d80464c18cb2563956a31c9fba3cd8f7a3dda0f6562404728281e228b81762659fb67f68a421ce804607f60af32c8a1a078958e55a8c7282b93068398cfa8478f75839ca2e83960af27d958e25c8cb22868a2e55a8c7205d9fb61948cfa3dd8f7a3aa8ee228d81e282b9582849ca0e80e60af27da0ad827cc9e8278e0d813e05e3cd55671e28ec33de8ec22484ef3231a04d397ce623974e7704f81fd22dd56a563957215f8c723bc944a287816e08b82364c195862658a222828a3e802887622b9576562957e25e8b0e1e28ca63cd8f463de8f263b08e7624887ba22e88b61da958205688f13bcd56a563957215f8ef25599585848cf863a7cf263a7556728281e228b958e55a8c72802957625e95662ed8a3e560893626588ba7f6930603a816a55f8a161e289223b0a11f3de8f367ee5567563897a28b887622b958a55f957a2c38a161e288123298f363de8e92211884202f8bc62ef822684795653bcca2e55a958e55c857e31c905e4188a1225c823a4c181768019fda03a957e848898e266958255d89ee2218a363bc8ef63d28c9d848dfe617081cd847c7025645fc331c85767f0611b563887622c88ae55e957655f8b8a2c38bbe308611728b86f27f2611325ea10f2c38ca582eca1a1a8a0b9842c6b61d16107078a0b1840c96e2278a3583fc08e7f960fb24587c183dca2e2868c7a33e8cf619486861a68bbe55b956655f81f203d822583cca2e83c4947251895283cc6be7f240332318031368ce6236860ef1b89fc983ac10e07460e7194869a08980e655960e3145a0df3d08e156badaea3dd60db28a86da34989e208860d728a86da7ed60d328a8cc61bc8d31833c0ea21948f723188f523bc8c623b60cb3bd8ef1831c7922554bdb04f815a56088ba25788e12a5cbd62f68a95830ccb618c8ce182fc4a279a60bb2f08cfd82dc572145404707480467f960af25788ba23888da04fa0ad82cca2e1b2818e08860af21d8a2e07881fe272957a1db887e55d957e03a878e2196007062a00582aca0a07f4e1b3988e19822c64669260876ca8ead81cc17205e8025817cf7a3dd60432868c7a19b8cf980fc1f228b9fca186818206384bd80ec15a07f602b2868c7a1a78cf9803cc7a19b9b3d7f9c14e0095faf1e388056dfcf623d74eb33ac8ce23d08f656dec4a213d5b771f19b733ab9b6f3d88e6d6dacf423ac5b631b8818e7f25b3f2868cb26928cfa6cecf5e6cacf623df5b1f2bb8d216c3dfe63d75aff05f81cd367cef63675aef3bc8ef63d25aeb3de8e49693c17e3228555692ccb23384e6705d9fc92edca222ed427300d827138ec98a28388f1108c42280d4e370208dc73718f523594b032c08afe2554ddf3318c8a3494ddb0978b0282a4d8b3bd8d89373caba2cd4dbb1118b720e0c2620e04bf32cd8b6729c8c4d2b7cac62e98ab729f8c4d1f2e08a36d45472d9837d001e0426bf80066cf84e26d344b70998c4215187ca0b043f3099a0850e1cb560fb80b60db436b09980250d9c1320a7c26612d403328188f5001c38600187426df4007810a02a2fc9b4e8109afe0a79b6a2ad9b1e0e59a4e692838600c8bf20a79b6a2ad9b1e099a0ce1499b0e1489b6280e9b4e14085d68109afe092836a3d48db200183f26db834282d40078109afe09280060d98dde3d58e362b74ab7)) (q (ReplayFast.packedGroup 6 0x8c947a00190ba42fa1d7801a1d53abc9fa1db8eae2374f2b2108c223a8cea23ca5b6f1ee9b6e209412f04b821d875c106874e19a7f661cf31aa1cb32c8cf9871c9367f661c33d98ce186fca0e85ec8f223d8c5f2b4877d001d332001859e5b440074cc80065b48c5e00193322eda179864cbda2364c5f2ed96c625a89fe2388b223ce8a0a80296ba32a8b0e5b34c533178a62314607b2828a25001d33242e90be5b2800681e947a078a006864897684a60bb2c88ee628d400782e93325b290ba42f813e08c800651e617b05196c51f2dfa21f2848582ed6ca82e96c681e947a42f90ba858e006078a18982ed6ca4cc897682ea12b27b8a362c988e182ec1a24cc607b08c9331001c1e2801a1ae009800680dc18204e400f0038a55808ccba33e5fff3228d257efcabe1df558b0a884453dec2a21574f630aaa0793d5cc9624587b93d4c8122104f4326f8ce53cfcbc21a68d013ccc2a21534f2f2ef88413c9ccb282e404f064804e255418706180253c4c8822e288262108e9239f4f0b263a1793bfca2284a4ef727da161356c97e356461709886153b7cc7a5624edb15a9fbd09ccab209c4e63098a0351dcc2e27ff436f0bba0210a4c24e0a4429b0938299094c2520db437309483711d6c75a1dc48472858845236c8ba2364a372848a3533eca1a33e4217287821533fca1a33f4cf72868cf5341ca1a341484f285884d210ca16210484b285884938bce6238b4e0b3988e09271cef62714ecf3bd8ecd39ecef639e4d6b3cc8d6936dcf5636d4e8b3c98e893b1cf423b14ed73d08f3d380cf423804ecb3d88ec93a0cf623a04dff3d88dfd30ccf7a30c4ed33de8ed1387cf7a3874e473918f093a9ce463a94e6b3918e6936bcede36b4d833b78d8135bcede35b4e3f3c48e3d38ccf5238c4d773d48d7530ccf2e30c4a573bf8a55271ceda2714ed33b489c53b2ced627149233b289213b1cec62484ecf3b38921840ca12840615b078a08f05d8221340ca1a3405fbb31c9fb9321ca2a3214e3b266a1592bfc8c638e44b72bf84b50e1c2520e144030988401812c25e82344230988421801ca2e8015fdb28b9fd97f5c2668124ccb0988cc934aca2a34a4a470999fd504ec8d204e42c309782c10b1c25e0b14377098837528fca222914a272888a3d0afc25e0af42bb09782b90adc25e0ad48fb23188f923cc8c623c48171d988151dec75e1de477f1d7877d219ca262194a4b2888a491e6c7621e6437b09883790dfc2620df486b2898869218ca26218486f289886d21cca2621c4d3328a8d31348ca2a34844c309984c1131c26613144bf09984bd12ec26612e5fa70999fa508aca2e08a421f28b821d088ca2e0884d2728a8d2534bca2a34b6047098a04586ec0267f9817207261b72828a43288899229061b31949fb728b9fb586bca2e80180fe00981827f661ab1e388aa20161a72048825868c0e607c86ea089ca2e089619f8138c9d6c7ca2a6c7619b0608025865ca722cd619386296c5863c9f632c8c6a8585b1f06386fe7ed4c873219b1d862ca0e07fa1870558025860c952073617f289878e255617b07381d2054a12d85dc76a1fe61731f589553a3cef63a3616f3ae8f6d6dbdb6e3a04eaf6dc87b9361ceae2478f6236181ad2bcc7fe1fe8aba2bc8b3585ac94e201616325ca161859c55233861633d78ce1857cf3a3254d5f35787316badaea1cc4e733d08e71856c17602981c9855c87a5be61533298f363ddcf7a2868f7633e5b2b32e8a1a1a18c7a33e4e236ca8e21833ca2e1e388aa833614f161a14b31c8ca5237c8ba23761472888a41850cb122c696e584fc78a1f0613b30ba11b3cf8f423c74d5722696bd003c00e3b78d55377ca2a37760ff0c49b0559dcc6231c895605f967583ec1c683bc1ca7f7c17e1705fcb1fe894e0724ebb3bd8eb97d4ca222658a413a4cf7a3a445470988545562c69a5625b638178f153c8cf263c84e671bc8a2a399559328b8e65563ca2e7f2558b0a3851d3d7cc9e154c5523d7558755d95836df8e4d55fcbda327557b20389e5418c9fe41845533d88f39153c54e2548551418ccb231a88ba259906155dccb618e8ce155ce0fa325556f056817e26381cd512c9ce2748619238c8ba238530728b9b61417c0de0494ddf1b98ddd22dc0a67fa44b3563956e51284b24c18232260958622d898656088ba27f905e3d88eae05188e1417d58e55b944a12c930608c958683ba00a55d822e55c958a2c38a222608f3a39b8c9632a891631a81aa56487c234d887629148b755b944a12c930608c958683ba00a55d8a2208b95722878a4228f8d3621d88ae564958a55e957e84688121e28bbe7f78f2912ce0ee55b944a28788b6563817e12c95862888996290905e55c85b234d81ce564958a04f815a31a8cb256088ba25989fe418c8e23ab8eba3d88ef63ce8f7e3db8c9633d8bfa336505f12c9586288a0ee2658a3e22d817e563a00a55d958a55e897a2c3905e04681c9417d58e04f815a5608592) (ReplayFast.packedGroup 6 0x6b886156f2cc521ae865232b860a8dca3768e18a02511a14628f895a041a19e6f297298dcc9fe259a25e7c89e527768c6a31c838e5a5634f16e815e04aa0f204c81fa8d781ea04f85ae159861a32b8c528d395628e389fe259a372897a00a2458c6a31c983261298822258b0e3ab638f8e18a028e3986e5ca942e1938b9a7ee855233a638f8e1a38e8cf96858e3e2021a7a38e4d0638760e93fe88099e9558d5625488a028e1556327f95618e4c9fa31ca25d8d3da3a8d3a39255292fe525896a193a23285b9a498e4cc528e49a3a8e5896a88c8eaa6daa05e3d9a03a338864e5a463976799a2661a97262e2869e1938bae7b563934e5934e1a7a38f1939ed98e1d2f255394be522864e7ee8552692624707e861568ec9fe28099e5558d55631a8c725325557259a25d511c6521afa3868e2944650d987668e955625aa245511c95e55894464e592fe891e24680e5563257823255894c632c8c7a88ca08633e638b50a9a1e08c95498e1e3728dda38625ca3818e1d42268898625508cb288063838e082328df942d8e0d54e8dfccb2867e19e33e637b4e2823252f637731a8c7261b6373259a3728978c6a31ca36608c94c98dcc9668d8a25d8dbcc9e8dadaee28d636731a8c724e6636331a8c7261e635f16e86c28c08132057635b3109fa58d5cc3e7e963531868cca1845bcb1939e1676c9bca8d483be5f36353193896627f88e23af9b6a3828f6613f83a633a634f68b94465d099fe27f896a88c864e2e69b6a3d98ce98d2d73a67da33f2eb864e2e69f158c3c4d67a3630b15983668c2a30e25aa346078a33d8c2cc528c263478c389fe88c8eaa6daa05e3d99576642980280e94e18d0cb7a0de633f1598366314a30a8c3896a27fa2323aa9b6a8178f6655d990a6008c7a33ea03a194a32e5384e1b3868f8d8cec9668cdc9fe897633331a813e16e85668c993aa7eea2023cd94d68178cfa194a32f088a32b060815d8c9e31a6caa05e37e5807601942e61b98f27eea31a3828f4d601c96627fa25e2388c726da98068c8cf6655d4e073ae8e058c7c6867f0631b18e9b79893c76e89361a71dba1a58c5e04e6ca60e363ba0e250a630b4ed863a8c263133d795758c3d8ee838d86a68b9b2a1a1816a1288c7a8388f818c2d3961289e758c1c0ae16d817e7fa630307aa2d53ddcf763b862ff258a1e98b6c48a8b662fb366884d8bdccba1a38cf98bcc4d217e62ef1d989e58bac68e88662e731a8c9d8b8c48a8b7c2a20d362db0a883558b5ccc618662d316a8b1232a625b2f78d31370ce6a37056cf26596bd252caca1df483731c85763284007001883605689495b1cb0e25e8c6a28688121e28bbe2108e9a3a7a2b23e189b633d494b001894a20d8a0626588f223d8ad2802a2595b0c79a25556bf282a1455aecf5a33648375b1894a2828836258a2d25ae4837001894a2658a0a28988765b196be27ea2d65b088a65ae96ce1db8b8a236a1e220d62d7001894a2658a0a28988765b196be8b5876e80296b98b5c9fa7f8a1e223662d380289498b3c8da2f68c958b2ccb63b462b33b58e723b18ca61f08162159a2b18b1cece3d262c305ba03a31e8ec63e05fcf2ae8b667f361bf17e8e2f38b8f71368cda23d350bb30e8c4d252d0ba252800642fc15a263a1bd42ec006029894a001898e05690ba42fa2bf35581c98aec57632762b73318d318acc06a07462af05f81d18aacb121668ca98a9ced639c8f558a8c0a6071629f077a29b2048ed18a5c93225481c98a4c78a3d460bb27b895e224876e82e628f038802503cc0f200956cb2c6a14d252c94a5ae96ca5b189ee25796be2c9c8921db8b2628d628b02881c58a1e0067f9628302881d189fcc7a8724adb2b6878589ec1767f6627725481d189cce9e3bb626f05d81d184cc5c207456d31daa191252d6c625296c9355c17a86e494b5b3800626680a6355894a5b4567705da131252c9ee257800628da12a3ba813e3b581ca0718942252894e1599676327626b1bf8221899c59e32762633a78f863405b771db89fa6dd88dd897d57e238625b1df88f1895cc467e9625385b8cd9893ce8220d624b286816a31e8ece3e28cf5848c8428488cf5891cf7e2c888e1890c952088623f2648a252d3cb4e003623b2e2a23720b89be336623327f8146238622f32286fe34c622b32ca20f31aa20d889c6f2888ccc63494d9b3a78d99831c052831621f25d814684a621b2f08cfd885ccb233d62132478c9d883cbbe33d620b26f8cf5248dfe23a28921881cc6a33d620380aa04e7ee61ff2ae9fce29c8c4987edb72236617785d88d9217dff22178815852c58a85261f71e388654ccc78a21140074cc80065af96ce22596ba87cca0a8024187064818551eccb23364b272c988d94ccd6ca0018d565b34007001947a5b388b25ae96d25af88ae5b09332167897e2048a022e28b0e32a8f3a87bce8220b61eb1db88de879c826878ce8a3ad61df3839fc1876c84e8488cfd82ee0ba237547b4cc96ca))) (q (q (ReplayFast.packedGroup 6 0x8c299dd80de19a835554320d85ae4bd986216e8eae550a0368c698e580dd86231ca3a215994e227a99de6de971d370cdc21d652f716b8eae20d92f63148146709a03619396898bee0f2836a25f062802580dcc724bd814616e88368e88eae159a03689789ea538603727fa3297f0c1ee80d52f716e88368e88eae16b938e31c9fc24eba32e8be92f58cbd3ae8c6938d8c9c38a777631b077863a32d94d58bec1e215981fe27aa3117a0dfb67a081820a75fc316e88368e88eae53889ea7f062431af8225836c18283c5fc316e940216b938e31c85664d19b7b1938b9a6b6cc9e1548ced381c8e23819b79635cb1e020984f35b8f05600ce9221f957f204884955ac18a8664f2f22588121e28f2d559c0e608954d7128868255a8e11511cbae7e652ff22b8a3d3fbc96625e93e533acd3633a4fe71b480e608a4ceb33aa14624c89368364ceb27489ce1b6a2421b68d252d3ca165594a4332d8b8a339483716e8eae5118a4220d8cea2d34ecf1db8e2b55f88d9384c16e7f04ceb2598c7215989fe8c44b4f2598c7228294e2159a00a3278f3a2c889fe88c88da4e7876e4e848375118a4231c8eae8698a0a53885ba16ba00a3148b4e53593aa63a98aa287816e2608b0e20d8f363d2a05e80e98f234d8a3e6b688ae3b3878a6354b4f3148a0a53884a218e8b4d31fc8162794b4f07f9e76079829d290cb4e15985ba3ab8a0a869944653898ee33a9a2e16b8c7e851893229099aa28f887655286828e9849622b9a0a1e294e263b81de07f874e27886d634897ca2ee80c631d4ceb552868207784a28e98cba31e85163848e1617e86365c94c7f34da0e12d3c5ba3ab944616b8b4d31de2fa0854b4f8698a0a538856631480ba25a8b4e2828566538a1a602e814670f4b4f34da345050c1e607f40bb22ea3a63fb8fe64ed92fe12881de1a08a1e27f8cb618e85fa3898e2a3878e028378d9e2718f5a8c684f214385160858cea052814231d8c7e02e80422ab8b4d511ceae28294e216e85ae51198024e5986a0518c5252fc63a70954473aba1a628294e216b94465fd94be613873a34d986e314869218e9ed9613c5ae16e8eae869944652f8a0a53897f61598a3e8c886521cda3261b5975604188ae6199686613863611680c66ed63272828a42608986e8dd8cba4e2898233e8f823b5a10e6196323125874d8c2ca028c461a7282980707881fd511ceae2829446538c1ea07f54473ab8c522598a0a16e85ae15994464dfa2322c88f3a80297ea5ff94af2c38ca9511c63a5119c2652b87427c854af16e85ae4ca863a28281fe78581e60a79e761379cd682982867c58a5e0e4838276c52e352b92e2511c63a0519c253abceae8c294e251185ba16ba3a2601a32286994ae4b894bb27f94ba88c61a716b85ba51194e28c298068c8a3a204fa3265fe938e27f8cb618ea2326da8f668698ce98c9c9ee2389b6a3d989ee55d82324df63238de9861601c5ba538a3a28c28c5216b94460d9813e1598c72601a3228c989f68c482324ea6327639a32e8c96323159a3c57f0c6827f0580731ca3a28f197f355094d652dc9f68c44eaf8c294e26018c5216b94460d9813e1598a0a34d8a3e290a14621d895a22b8eae31c94b68ce94d61289e8d52dcc72287816e8f19e8e6b68c9e1288f3662a95666354eaf52da3225fa97f65ff97ee3ab97f18c8ca1e32d863a077a32260e984e28088123389ada8f2c9c63db632327f88e252edb6a8c854b752e94b252f94c252d8eaf2c38ead8a7ccb68a763c731ca3398f0c5ee77663bf2388e0613d632f63984a2618632b8cea31263961a75a28b9a60f54e316e944616b94e2600939661a8cb625a89fe18ea2326da8f6633a987e2e29845538d80651185ba04f85668ca98ee4ed89fe25a88e23ad8ebe3a28e0a8c294e208ca32e2828d3628f8a4222b887662d990263398de2e2a1a58cac4a28ca63332e68ce58cacc5216b94460d9a32718e9e758c2d80616ea32a835580751185ba16b98068c98cb28c2632f8c698f98c9d90a32da309601d44604f85ba16b85666018c6a8cea3328cb89828c993898cbc56604f980631aa33a32c8c9e8c98f368178cfa19486928cb94bd8eec9368516333159813e31aa33a32c944616e85ae5fd93aa8cc81e288094d58ccccb2511a3318edc38a0e983a276b63b30e5839a784419704a81958cbc1e28cb63a325ca3a13abc78a3ab63af03b8125328cec23cd8ca18eae0de3e09b298e9c16e05a92fd8e8c96626094218e7c7ea1f489558e6cbe210f639727b88e16dec6366de638f2f688e1878c9fa20ba1e2238638708c95598dcd44208c955d8d7d4968d3c2324d3634b0e583a2761630f742a30e7c84f773dd8a35867cb060d4556327ba25d511e35e16e813e16b856607ea34e1ce87361ae8c525589a3a5118a3e22b8bae2fb9e527e69f9e300a349558c5ba8d3873a1cda35e16b85665585bcb2599ae327ea25d558c1ea057813207e86ba314812a83c88d204f95626f28622) (ReplayFast.packedGroup 6 0x107837d7e8c02a7e84c8f0108c8d726c42a0df4c8f2b983ca11f8c8e0a65bff0208e6a35c5beb6fa9bfe13b9c996fac4da1359be98fdc6d255963f32f48cfd8fbc78a22188458fac9960734d271248745152c9523488d262be842e15282c58dee37a660888667463e3226a3e18f9c882222997d8f8c88e22799758dec87e22499958dcc96e2218a358bac96e8afc9f628d614332ea2e980dc18e1b2822976ac88e2ef890233d89062458a3689c8841240cf863e28e9e83288422408a35763cbbe3cb8c7a89848f70568a0e26388f223d8ad21df80a68af47e72af87e61df5d772c48b0e57b5d1b8dc9a3561dc56e15c931d4c2c59a15d859e4c25437746943615c9875746c576167938d743cc6a80d4407101837d6c2c15a23c43c7098825e0999d1a7639d0e0f19d756bdc7aa6605af36bd82fa0b9830e6bc5af76bd83060b69b096bde37a6bd5d7f75f9daa733838a7835d7f75f838e0e89c6575fdc8a0e59d7d807c4b2850a01e5ce63df04c84c58f6c10204788658f5c972226a36d773ddce0e59cfd8f4c2323f863cf4c682325185c7f71fa3ce73883aa73063cf0e883a67b55c7f71f9e1e0eb9e018f0e36e41463a742a84a242c638b02e85c971adc6a740839272463838da8ca58dec2ee7105de363e84a261d5d1b77883ba0f79d19778dde20ed9d358ddde6272984ea70163672818986851602331aa0218d1c9f228d633f29a8a8e313632f2998a8a313632b27c889a28d63232c186ad8c7ca0e23b42570938256146630b28394e1895ca02895625f26f8841896c8ae2ed625732c8b8a88aa23b3df9b7e336429730f829586bc9ce274861d866ccb280dcc9e8138cf570be0068625b5b2d8881552fca6e2cc53978c08cc67e9861e2798a7e310861689688154e2c61e89586114dfdfee86253034bda25e08a52e303780254a4c0920094eaf0e08cc22794d2f801a03532fc0ea86b81252daccba3dd48370d480927fb47a707c82251abc936253880102eccbe16e883602ea3a24e292922da87a63ab8c520519c2e175856608c89ee2388b223ce8ebe38293961c382ca5389c26512849e13e9fba1ab8e3237aa21e32a9c3e1d09bfa30783a21214cbf02e938a2da81464a485ba20da3a227b88e22c88f3a1e98eae16b8c527eea3a227b81462388ebe358856608c8b2232f81ae01a8f3a4b89fb624d894e8878caa21d8b061ed8806709863a5fa4cbf058816a7ed92e12dad2924e280ba16e88368e885ae15993022da874227b8c5232f8c723278f4a8328a3634b93b222693a134bc9ee52f4cbf4df863a55d9e163db8f668328ed64e48a363078ca92dac5ae16e929202e88368e8938a4c08c521e99f4a6d68c6231ca36634b937e3498b6a32f84ba0e0a3c27a35b5b27b856616ea3126d6932d4c0d3021e9a3216d6c64e7c8530331487a64a4938a27b80ba16e88368e88eae16b85661d094e2512849e4c09b5a3278f3a37f8b226df88da866933a1939e1613c83a66b6619b226882233b9e8319393496d6cc724e1889a4e4530328d8ee63ba8e826df8ed63278c724e1a23a4e447a74a4938a27b80ba16e88368e885ae15987a61af86c24c0814608c88e24e59e8253253031e986c219480ba4e285ba20da3a24a485ae159a36655893028df93994c0c5663278f3638386c21af873a1949b5a4c0816e3148516687c4da7c847a71ce86524a4938a27b80ba16e88368e88eae16b856668787a68d9a19a8df93b9866e3668c447a716b8eae20d929202e85ba8e8938a1ce9a1e19486da1e9a09e4df60e329f8c55827cc524b9c63a7c847a727b856631c92e61e995614b9cc728c492e51e9cc7227b88ba284856605ba19a827851613684de8388ec238a89ee159a30a3d2a0ca1e99cda0ce9f0d1e9c76a2c187a64e780aa1ff887628d630b31c8c9d838cc72838609f31ca09d866cc728278e11838cf363275e832c88f3a7ee5a1f0518c5270f539731a95614e2c5ba20d80ba4a485ae4e5a3a21599a1e1b086da4e25a1f159a3767a0865227da31268798f17a0e3766d6c652159a37d687c6be8e057f305b95436ca8e1a8c753974a489f602e8c5216e88368e88eae16b85664e5a37a31c8c9e3d2a0ca28d95424ff889a509554308c952222695454e2e37a31c89f68e897f208c93894e5c9f60789fb64bd822607f818a4e5938a550863a70981a203f9b59550d1b646c80254e2d38a4ea94bf31ca3114edd2f64a8e00600940bb02e85ae16e92a24a985664ed94be801a03683854bf4a892a68be53b702e85ba20da3894bdc1ee060822102ec0ba31485ba502a33e4d340bb3ab80ba314929216b8146709864e4bda0f21afa0da538818a4e5d44a12f82664ddca8a00952f708c949502eceae16e85ae31480ba05194be709864e5ac40bb15993964ed80ba18e92f61ce9f214bdc1e24ed939612882267a0867e03993754a4c8363ab85ba4a4943668781463149c2619397314a4c83616e85ae8e892f64a49296550a2fa6188c7215998e6)) (q (ReplayFast.packedGroup 6 0x944c96632747cf2668a3a05687ce072650f22e89fa3b261fb25e8a021dba17787e87b9021c9666b88c9e04f8f3a0728b22253a175000c0860008089326cc9a2418ca96ddc8962c39b756cfcc6a28086466cf650b056929e4a69fe593fc9fa259a4fd941cc7215fa4c5940c592259a4ee9388c7292b97fd93bca1e62c81de93b629f164896627ea29e93fcb0e1dba1938648ca98a7c9fa25988ba28785922e286466b68cde31c8f5a607a29e5fa62cb077a2c993bc9fa22e999632da4ee55d64fb670988268a8c7293854af27e89662389ae22c88c723ce94ae60c64f705f80a216d81d18c8c9662368caa1daa32193cc9668944f7b1be8c8a05f85b63de5017404901600964ef204a3c993ac17a02681c9939ca3a317a4d5938c97a3b364df265a4db282811a28964d70568ef1932c66218ca4c91bac6ea56363bb089822a274a3b91f1c8961f160e3297a0e1934cc6a19e9b3d7c9ca0225c8a363b99b7e3a09f2587dc8aa87d48df31a8cba2efa1211f1c9fa1db89828448b0e3ce8f462c8a01223781a21f164cf22088122e28b0e3a14c833228c8212f64bb2e2a4ba3374f2b2e28b0e22588121e28f29932cc6a27e9b3d931ce768ce48a726488a628964c32e28b9a5244ecf2808ecd025c0961e487fe20088aa2498c7d92fc9820519ae192ec97a2258f663da8ed63c8a4b93a1c97a280876e8a98e8620964bb2e28b0e32a872e30b64b728788122718bae6ad64b30e0844192bca021dba0c285b88d992ac8ae929892e28964a703b8bde21b6017852876a32aa0161ee46f706386f67ed64a322b8a2624b893621989de087418b062812a00963e729e825e0988a862f884394c3cb122c3930d323c2e6323619b31aa199290ca0229054d707794d58b4c9828b4610f25ba10d6ddc9626dd637b8f8a3798ecc88e8f9607f2aea07d3cfcc7a3cf4183060821d8c5c38a8ec4c332308c314bfca0a4bf626b27ba315810ccb2810454b0178549101cb721014fef2608fed88cc18e89a427325aa231092c24a09c649f3108a7e29c8bea3118d31926ca1a418649705da0f1852c986852649332e8662922648f2efa25e33f648b31a8cf9921e1022278eee3c88c2d81dc8c681d6483221a47f1e2884191ec8c6283885f21789e53d7cc6a3d79a493c4c8122808f1191dc1f2087647305da12e074644b1d78a8a2998a0e912646f18c8a41559c1e2559646b078a3f5915c75e1d88a76299898a91564531258755910c75e28e8a660a18a822ec8a8a3169b0a8b5deca74084e27c562c32c49f8188dca762998b357dac95e7d6c9fe3acceb22385f27280a2356c2db0a2e28b9a43b5b0b4998b8e4335ac307a86c28b552d32a28a663164a3b2839b09083c692873419f2ea875e2a28a66287a45234da45a7e4819e4a092ca499923e4b4887a204878a31a8a0225e8cb28488bd244fa462312929e22e876e8b088da4628eaa1b18ec20839f25067ca762a09f922f88a669168b322879f5a49a921e49c92522c38c6a25e888a2ef878a88a9ac27da8f8228e8e728ac8ec684f819e3f25f5b29d8a822f88a662cc875e2e29f5a8cba4664a9922e4aa92762c3a441919c98628188ed910cbbe7df5f5b2a28a662358c4a7d65f931d98a821d88a7622ba4422195f5b2e28a6629d8b321d78a822f89f921db9f567d68b0e4b68bbe4a15f9349392262ef9f91918c75e917ca8a2998986281a449916c75e1d88a76299899222ca4571fd87fa02a8b35914ca8a29d8a668d9a1b63128b32914a45649a921e2c39f8d915cb8a7e664532998a8a312875e499923e4a7876e7d8644f1d78a8a299898e912cc4e23b612b33489e57d9df6678a8c027da60bb25c929e499a12a82e887690b923d911cc6a2da644303b8be6218643f1a79f3190ee37670584ce6fc63d72f988712eaca822998ba96cbc8e62555b1331c85766bcc9f28f547736bc9b2e1dc9c4e0bd9b1190dc75e1d8899a20063d38f492b1181c60627963278c99c9d90aca2a2328762322a42990ce43221f8892489643349488864875b0b2639b0990bc75e1d880a626687f96cbdaf26cb9c8a0b59d250ccc332816642b05f8955909c2323fc642347b876e47e63172578a35894c9fe89488e1852ca0623c45f71bba22117cc5f627085f133bc13e056a11e5514cdf33789aa33b5c9b25ca1296a0cb727265a73260a3168525a671a7869259c5a5b6999a5a0e883ae6a05a5b69683aa69c436f0998262188424f093836d907ca6e0df5a7b09883822a08025699daa269e83a6699641b08e92dd905c22e08d93456a3c532697caf60ae5a532b0833e09e5a470cb9a510c4c3126979a460c19a8d69ad4f21db94e5694caf6690c04a0b04b532d482512e7c0560ad4b4b2d28b9d0c4da420c482fe69a5a436948302690641301282bd903c04a0ad4aeb00f8ae910ac42a03e640b3028ae22c743f701083f62ba640706a80792bacaea0a6640335a8df18ffc4e613a9cd5144dcba7af82fa77f450f144891e14363fb) (ReplayFast.packedGroup 6 0x78a562314a38a7b48d3a1b682261f3c1021d140876478c728b3404f33b804e658897227c94fa352808660587ce6478b26537d0be65547cf1f3997253799560569adf8c19f35537cc6a25ca3067cd95da04f859a55847cf05f8a2a32287ce377989a32d81de322899a05f8972284995613e8ee68d1887e314994a6b7a17d021c04e65880865375ae332c8f75537c97227c991e2248a363ba8ed66de408733b899a31c804e658897227c920a48185763278f4a832a34621d80a623d80866554cef013996253e82324f4440b24ca221013ca02013840a554897233b851a53085b205f956e5518b2622d951133bc97241290463ce8f4a2c8a0ca8d188925448cee962451b31c89728ae440b280851a16c817e55b8c521029a1a25988b666c876e2369b6a3d9957663da55a58c8b3e1668b1a7af440b14685b255b8c5205f8a0225c840a34e88b62eb9ae27e6440b25c851a16c956e31485b2322817e1b3855e693956e2808746358814e2918d321028afa53784962eb82768b59ae32e6a4e9537c17e8c19fea02682bd358c6ce16c8d62071451b1468d3a537987268da3621a785768df89661a59a19537c9721a58c525378f632808bae7e68b9a6c2972243aa58a3d8451b14692b24ab987231ca31a15d98f607aa12668689663b3a33a96599b11a5ca3a283898e935a44e2b48c4e2a388f5146c972280869614654df25c8a021a5c15a04f9d1a8d1887e224887682e814e1a58c72537899a029a58294685661e4a33a94254df31c89726b899a51a5d186863985684b899a1e3a519146c97228094de3148bae146869631ca59215985ba3279ce63d2a0ca8d188928c698b1964c1c68a2a2a204582761d186d60dd9c6a93ad7223d8cb265b94697461918a962a18d146c97207a8cc61b0a302187849e3d8856616e9ce68638c7205b8c9e3cd8f4a383a0ca14685168d1828a1a588928de97921248bde03b8445863d8662c998296b8c5766b85d1b3b98eea2c88ed623898666decc728ae54df28e8a0e263a4d6913a1262b490be313a4ea2a39fed3d8c6c2860a5921d14d63045874513edb7e2c88a0225988da966a50d013c4fa4be955235894c2167804e557a18e19394913afc8c626284af061a17d013d2fa3228a2a1678982412904628084ae53795763db8f668328eba3b5a34609c8c9a224887e5518b06544953a231898a4df804e86a44af1b3a30295684ae51894922eba4c2193826e7c59cd2382cad63134d634be858a31c89822809492930a56513eca027469432260859e13e9a363d7864e5cb44fb50c9b7a61c8c8a1b38a2a16789824ab92b22878a0213e98f60778cb655da3123d68f6e3d989123b48eba3b5881209c8c9a6839a1a4df81921e5a07666c8b1a58c85ae3d844fb6de98721b3859e05989828c0a5ba956849e686963209c81463af8b223828d623ce84fa06b830632665bb28388c632286ce28aa5ab07a8cc68ad861e2799ff22058bde1855b7b16789822808c726de972d959c64e6b664a77a69f1a1ce9ed5746ca0225ca4a608ca5aa34e9d1a95986521ada1ce4ec8f7e96ddb7e55d656731a874e95984928df86a24dc65b33d68692817a1cd96ac6ce96a65af2f7881596ae5662eb934a2e6864e7a685ae4c68276969c26e73465a32e69f99967cb9a337659b2078cd9929c97228082324e48c7205ba5628c493b232781ea3cd8f4a383a05e832a03a8d19d1a21d889221f8cc61b093ee505861a1e3a4a612793721a58515965c13e9626593101a2b5963e06223e658b029899a93aa1b98e4d8828e49a29961c8769465ce726680a693a9ce607257f360a97f262c658326688b6029894e05e8d569469ce6097825a047834995fc5766f2657b23898e995dc98e93565731b18d258b6c5ae8b6656f1e4a51995ac36217f6567159859a1d184964c6656316785764e4655f1a48b69956c5ae125a109955c646954e536953c5523264e57118865a2f1873230a8f22395654b4f893622e280c694f6547118846e4c965431918ce1560c7325608cdd94fcbc655f8ea2309557f2f1957d94ec47211b84b194dcb8a33762cf938a2ce15d8b0e60562cf25e89fa1dba2cd94ccc9694bc55233648df204878a237652b05781fd949de9a76785e6797639b7749f160e59d016ecdbc66e883966ec5d9329e82622a1a399177c5de76e9e7e1799ed5177c5de76b85da76445df17b85de79b65231d888ca255537709993761306193259a191102c40e1028d31355c9363555e278df9a21781c9322548c8a53f5d8383098ad71adc6a76083a60e29dd1760de4a0e69d8104ec17204e5c837819c820eb9e25860c93286060ef05e80657cdc99a029a0ee8a85ce788d899a029a1ba29a8a7a1e18b361ab5b676d99f360c19ce5780d5ee58e8c6a9385df3099825e156471f77c87261c7872e7805df39489df21ca9e91948c7221c69ded947c7920196237029a23690d651b20187fa2af878517dcd4a17d651726681ca07380ae17047cf1f3a075)))) (q (q (q (ReplayFast.packedGroup 6 0x918ab670dca0a28881f6279957b22b88152adca5e2ad4da71c3804e8d98d362ed815681983463698b9a4d2973e260859e8df86520478745369cbae30ea5622a69e9a72d84d67974c3b047a1090d1c70e013a36634d8a02973870e013a36634d8246280a1f62ed88762318cda3db8e8e2828a2207d957a20b424730e8cd229790b9022c3460918da60225c3331a8cb29604da72eb9c322e28da570ccb8a70c4eaf32c8ead70ccbae7b29c361399f15022c246022834670c8a0a07f89e202e856653885ca8e69fff34d86ce7ff639b8e6a5cb2808bae972a5cf2e696ae537973d972e1f69609f1631a863a6415c330919c32022547b1a4973e51e972170cca0a5388bae70c8d367e69c3e7b48b9a069934970ccbae2809c3a70c9c360699ec9949cc7231a95b98e6c96626094257aacc728e65b437ae9cb60c19b416eedeaa0849bb992fc2f278d6393167859a4c561af77e9eba3029ec5022cbae0d1870e0138b8a0228c52369c0ba10ec27670d9f1613b9d01091c346314414b10ca4bd022c70e0138b8a0d18bae0228c527e6408b2eb870e0138b8a0d18d3a02294e21b0a1ae1d18d260df84962978a7e09e8c4a8b5408b0d1870e0138b8a3148bae10e9eca70d879e06982465088da6052859a35a931602280aa6e24da326081663278da208561f732d8cb26415c3b4ec94de5105c332e6973e94296ad6e3d3ae16297f93abe23a8734e0b28aa0463ab4cc330f8e090d1c3462618032852a1f231743472eb8a0e538870e0138b8a3309c3a70c9ece7c683466e381a218e93ad0d1c1160469e4e7dd8c1e7e183461f98afe2cf5c3313a9f9a704e0667414cc328394e22318d3a28a9c128148afe26287761d78c4e42e8a722a38a7e30d8cc21d0873a07f937e34c89de1e4a0c60e0a07687d805e10d8be9330dc128148afe1dd8c4e30d8c3e29f8a8e1d78d3a28a870e0138b8a2eb8a0e538937e1e4838281d819270ca3921628cc170cd7fa4e3859e9495c131c3804e2e28bae28394e2280843a1599c327048c728c696aa62ba5c7193897a6b65c332cf9d7609d9c327c084ee73d5c1315985ae5fe98264dbd5762c3a54d10ecd3a1c3804e2e28bae2809c124faa57e4d193ae25e8b0e2258f663daa31a3b58f224e3a2aa3088c2e1b393162ee844e116843a4db5c132e2859e330dc120689b42045811a1d19dfa7ad8d1a3039ec510ecc8a34c8cc20a8838210e62cb287a2c9970c96625e99a196fc9668df65bb204887e2f4890234048071e4880596cdb7e93a659b31c85768c4659321fa345963c69e15da37d960e52e327657b193a57a93a657f55da4ea4cb657b09b8f6638084fd942ca0253764eb2e6864e337637f31aa37d888c63a88864d7283a05296364bf2b18c49915cc527b4644776d9d860e89c6d8e4e31a4eb62cf28389e538bc1de5f6868a38b622319396a97d2c26e7355be37d282126f849c73db8912271618f2c689fa1dba19138bccb6280973638b97d985fc2aa00960bb2448c9d34ac6c234a5c2f6df8ce165cc97227c8b25537e5b255d547b13e8f7e8734e2f49f863e0d88e2d49fccb649f4e2f38b85fd49fc63e8cc523b2e694793d8c0be87d4cef2e69f25013c04e33b8f624819962482a28625c89f2856817649f8a363ba8ed648e981631ca51615da512537523b1b8923949fc89238e991d3d8c176841a496835997231c8f6204f815a49fa57e686527f056813e31ca15a19481767f689f225c9c2e85f887e82e80ea49fa28585fc97228d8f763b98cba2c8a57970bc5768e44f6365c8c7205da0d6925a15a1948f6263d9a3615d9542242a37d3d8c1768358d3a25c8e3a42f8c523d8597305da0d6925a106856865261c918646297fe62089f225c8c6a32e8f76224982a4ace28638e523b48e989933bc04e33b996225c89f24f4920a48192b26058c7216293b6194a3128df989a1bc99714acc04e33b996206389f24c19fb67f6989a03a923a21f994948ec97219486fe911997133be10633b923a50c987266c898216292b2841987231c8a023b39a1a8c2a31263d523b85fa18e8418c7225c81e2888a5623278f4a832a346224923a48f9c2d888c97227ca2cd85fe22225c89f2841982a2248a363b99b7e85f639b31a988185fe106462918655da17e5ff6223863a22225c89f26018a0e8b3d4266699fba224a369888e1069159865863c97227c8b26841a18e31ca2ce4fb618f235897227ca18d33bccee50ca39a686a4564ace10661c9fba3ce9b7e4ab92b2280a2221b68189915ca0e601639b841987231ca2cf162a4bd888da3632c8cda2e6972d85fc6be0625d1b801a185062c18a7ed4cef25ca10633b9d1a958980685f8c723278f4a832a34621da2218aec0ea7f66223841a56228ba46a8018bae88888c6055a456185802629a825a2a390ea3138b9a8e662232eba38a31497222e69ec985fe106461918a8589865746c9722728a0e50998667ee8f4a832a34621fa0ce6815ce71b680ea0894cef235a106) (ReplayFast.packedGroup 6 0x16b8359102cd361b0840a85148331a4869e5fd43472c495e9075c7561d186c234e41972988cd270d40971f69fbd022c08a0758b8a02581962398c520d18bae7e687421ce9e4a7cf82126f6a1f20418b3e7dc8c1e7e0434731488e60758b8a04f8a022eb9f9a7b28d360d188323ab865208487460409bd920cca0a07a813e20c8b5e1ada4f294a8cae04c86190d1cb8a2808a1e0d14b5f58b85aa50b43470d190623ab86924ea85aa57148e728281d62e2813e02e8c522eb9f9a7b28d362d788e520cca0220c4b5f07a9f1602e9eca94a81321329e85239c0ba2e28a020d18eae1a488e61948af312287450d1e1f23fb834520ccaf225988e293c8eb62c889be3a28f3a20c882e1db887688f8b5d2f6c9662384af350b858a61b43470d18b8a28089be32d98f262e889687a43472e28a0293c8cda66b942e3db8f6606a8e7a3b58345239ca1e4188eae1a89771065c09602281d62e2813e28081962398af23338cb62f681ea2eb9f9a34e873a8c0813207ea5292f6e3a263993ae57288e22f6a2d1333e4f233694225888f663b5a2d12bcc8e6065808a0758b8a2eba3927b24a9b07a8cc61874197025808a0758b8a04f80ba239944634e8bae7b28a9a1b386c20654a9b02e8af1239c09631441976e3819632da4f261841976e3858a32da4f2508409702281d62e280968d981961d088e62a68cce9199f16792827e74083a287c8b3e8079f81333cbb62318ab615988762e28a0270d8cae3368f6e3d98e8e3b5882e32688122c38b12332e1f222b95e52a6c1d606588e68d9873a2ed8b8a2a69f3e08481066f64a9b2a681952d7d8327ee93f52a6c15616b8a9a8d9873a1d0898634da44a2ed88c68199e5e07a8612186826204690ba4df8aba33248e72838a222318ade9198aca2398ba22d78c3b07d89e52d8deae0849bbd239caca2d88ba10daced632a41978d98d362ed81d62e2a1f222b8bae0da8b3e065811e1d1a10a1ae8bee4c2a1ad065c1d62e288c68d98d3687c8bb62eb9e5e065436b0758bae87c8bb62318b8a12581962ada0660469c360d68aba42e4197919a0628b54097025819602281d62e28a020da85ca23986521b386b61b18eae38b98fd239d4462b79f420849bde040874d0dac096065808a0758b8a16b94460558ade2a69f1a7a284d67044097025808a0758d3a28a81961ce85660558a0e231813e0da85ca322a5aa2394bf32799ff296b48e73228a2a2318b8a2eb9f3e33382122629bda912a0c64df93762a18c390dac08a34e8a2a065873a28388c616b836a07a93950dac19616b80961ce808a05581d62e2829e2eb9f3e7c59e8618e84d65fe9d02142831675b409702288e69128ab60758ade7fe8d3a28a81961ce85660558a0e2e28bf21728c8a3338efe07a8cc68ad836a81f80953bfc13e0fc8c3b30e8da7572a57a5aa4ccf28a8b8a2809d762cf8c9a7ca8f3a3d182126df8f226f48cda32b8cb634c8bba91e8c2207a889662b4bf30228ab60758ade065873a34e85660558b8a28085ae2a6a3022fc8c3b0e085dd2fcd7fa4eb96aa31c8982959419702281d62e28196511808a0758ade2e281962fca39250da55a81983f274184ce7a24bf37b38ade7b4436b0daa301065c1968e48d3a50d86ce2bcc4961d1434725e8b0e2259571065c08a0758b8a0d1898a0658cce34e8b8a7fe8ade2bc8d1a1cfa1ae2ae8bf12bcc7466ee81120428af1065cb8a33380aa1258d3a28a88c62e282022b79dfa1d18d1a34586ce7b1a1ae3039eb68e78196017a0660d243472e283461258c3a333cbae7b24c3b34e8b8a2b787463469fce86b434775d8b3e7af8ade7ae41d70758c3a8e2870e01383462828cce34d86ce3bf9be1333c70e013a1f20758c3a02e856604fa39a3338cb24e241d730e83461c3804e04f81d634d874a1b386c23698bae7b49f9a1628b9a4d241d730e81d60574ccf5108cb277c41d71c3804e04f8c3a282947a07a8a220078022234813285f8a5e29b8cce0758809335cb9a5c84c3b1c3804e2ed83469198c3a8d98d363359ff6231a1f21df8a5e29a8abe9749c35335c56687d4c3b1c3804e8d98d362ed8a02335a56230e859e70e4cd71c3804e8d98d360d1a1f61c3804e8d98bae34d8bb67b29e9e2e68cd64d2973e8808c3a5a361f72809c3a260a5c90d1c3463144da73698cb65ff617f1c3804e282947a07aa1f61d1a10a85f86ba0df862232b9df21628da587dc11e1248a3e0df873e184617f07a874684286ba7aa837e8ce86225099a2a6198cae880547b2808a1e87da17e2e6973e5ab81de51e617f87da4f268a98ea1a48ead369d866369968d77cd4264d28da72e6a4f1156c93624c855a77ca17d0d1c70e0138da60d18ab62ed88c68199c3642e8a6a2aea5d332b870e013898607aa3661ce87421598d369128bb604fa1f2046937e332938a4d2a57a4c6538b059a5d1332c5ae0d4938a0a98cc9974c982280a39a31a8c9e9608f4a2e68d8a5b984b2973c07606b639b5cfa57a5905e5f)) (q (ReplayFast.packedGroup 6 0x93a424708b82454ebcb0e955527f2808f5e657a0e6649508f624989a93f9889252cade25288ed3bcc1463ac44430e29cd9091c59e0018b9a19382461718bae7a6424709180062e68ef21be80061938b9a1108bae41ecc527c5444387c8a0a231a3662ed908e2788d0e382811e04184413bcd08641e8ef2051a4f1091c0062608a022e682462eb927e314864e7c5527f87c90bb2ed908f3a289862318a0a70d8a5e2ad877e23b508734fa36541eccb232d989d3bcd892942995d091e1f20018a0a32b89e207f813e93c83760918bae41ea3662ed95723bc8d12047821271f507b314989218e9f153bccbb655c81066ec424709195ca1dfa466624995e18e8f5d368cc7215f8c9d366ca0249f4d2319e866a61e4b672d9846211b96612d9d7d2115972d038c0e200949c70a98351156c55a271938e02293ce19a943619193462e6958211b94312cbca0e3144b2b2e6845656049c7156943608b89c52bfc67219a9759271c982022981231c8c9e3ce9b7e23ee4ea001455b065808a15693ce2808646934943a23ccd4a377455b08b808a1568982065804e3528a022e28dde70c996920dc64e001481f0a8848e10d47e322a87e1061c882031957d038c1860aa8092038879601947db22080c60858d9a55f45d3326a11a30841db2048e923b4890e3d4419702285d206581da32d94d6604822e4e3419702285d2280819607695763d68d4a2809aaa7c8a2ca7fe8ade7bb881e7c641970658c5202285d23529f21174c64618e989514dc26a867443b24da449076d89608b93ad065c08a35281961748a0e1f68c8a28a84ae07f843a278865214d853214886fa34881da935a30d076c9de2838ab61dd81da3178bea23c892e8f641db022855a0768a0e8cb8c5e23c892e20d8c4e0a18a8e7fb8092019835202f80e22c189c6326a41696c8f3920dca6a2b58aba20d47db1f686462ca443b28381fe10e8ef223e893224d875e1df8a6229aa0267fb82aa158443b28381fe8cb81e67f58a0e31788f224c893610e85620979fed271ca021568a1e4f398966518da232d957620489c510ec0120aa81927f58561065c08a156843a022855a2cb84ae0658a0e07f81e67f582820d647772968b6512bc98a2bfa0521dda44a2ad8c4e42e8a8e30d84ad2cbca2a3509a9912bc4ae7fb8793061879112bc98a28388c627984ae2054b2b1f68a02934822e50e47db625a50a65a41970228196156c59216793cd065ca0e07f81e6065843b93584037059e9e13b9cb9065e32e7f581950d6dbea72b9e561379c0d0d3e1be55d4197317855a23c408b02284025b38d3628289962899a2a065856616e873a1a5834e538813e8028a1e0d6843a2cf87d920ccb8a7e047db31481062d7435b7aaa4fa2cf8c526f287da66998662c6a43d0d3d6ce06586961ce85ba1599a2a2828d360d3813e8028c522cf835a287843a2ca88327cc4b2b287906252b435b7aaa4fa5fca4e257a434f5b381961a5874216e856668a8d362828996289a1f20468b3e09d81ca0678d560978772949907a9389085065ca0a2658a26047834e065869628783591f6d5b258985768ce435b28294e204f96ce34d8996289a1f2046835a2cf82760979d6e1dc843a423434f0659a2a12580a226581d205e86962828a261d186ba0d387da1ab8b2e2ca82c673ec2860d2434f0d383596f8cb020b045131449cfa0b49d6551edcf692f9eb9065d6ce34d81966f8815a04f8c522eb827651e8b8a8b55d6f09782621dc9d7e12c5be3265a4da071419702881956f5ca762a28c9294841978a28a0a802819563cc25e7644b332a28a821d9a129065c996065835a29a8a7a2cc586f2998a762cc435b074817a910a1b9065c99607489425b38d362828a26125835a0a19faa065483320c986e8c698f168ac5b205f899693681d157ada2a94298e9511c99693d4c4329d87622a087668f5443b2c38b1257a906257e434f29a8a7a097825a2cc834d100dbd6100870e013842b3149445100dbd6022870e080840216e85b21ce8c526f881ea0138d3a2e28a2a331a302187843a06f81ba7e98a6229c88ce10c8c422cd9f3e34c9f820849d766f6a1aa831842910ecc522eb843970ed62295e971d13eca1e0778cb613e44036f5870e314804e34e8b8a6f881ea07586c2331861e2eb9f3e0849bda2eba2d67ea84016f8c70e0138b8a6f59be1704d8e68c698616f8cc522eba2227c55bdf1db877a7d854472e294456f5c6960225bd3283a44e23d47df05685ba07180ae42f47db1f787da2b683596efc11e28f5bbb1a79c7d6e3c13e5385b7706981aa6dd58ff2978a6e2cd47ef1fb8b3d58bc8aa8eb55cb2978a6233455c704c84c155ce066818a46550bcc363138a5a32454230ad82ba0178b014e5c0967f3a4654e2c21221153777c59e4a0e89d014c2c7de1df4eff7b29dfe3059ebd3a2c98600c8c5e8524e7b1b081ea331861e2318a0e28a8d261854e2f260816606b47931e4a075333c3a27414b5f7cc82126f548e7) (ReplayFast.packedGroup 6 0x21d88b293d8b3e2ca85365758b1220ccbae20c4b2b647a18e57648c316488d60a2818631489962828a2621d8b622308f5622ba29e2598b8a2ca853628281ea9418bae59e95a2607846e1929e4a3be848e2f197492d8c28a06189962828a2623088b222ba50228281ea941982a5a3876e93aa16e31848c30a2818605f89662658a0a28988763aa8b8a2308566073813e93c89be87848c3061828a2658a0a28988763aa85362e289662ca8f562d8a4f6061828a2658a0a28995be2308cc92d8ceaa061828a28288d63148c8a2658a2628881ea33186e68ad8bba3ad85b66a5885e2d84eb721d8b8a2598b2a14d8a0a3ad8cc92cac4722c48b293adc6463be4eab1648f56061828a28289662658a263aa8eb6863a4ae93d95cd3adc8ae93b4eab322817e25989962828a2621d86e68ad8bba42ea18e1db8ece31889163aa8eb63a4a0123d487be01a81d216d88ae58550bb07a8876282864622b99965b98b9a3be4f5787c82893bee4c633789163d68e923d4453727e876e2c38535378c57660548fb073813e23e88e1369d5be2c498b1348c64694d4c6325989fa2364b2b84e8ca92bfcde227948ff32286e68ad46af28a84ad14dc97a3be442b3838f550a2c42a0a290b90e1cc726b6428b061808a16486ae04f815a0e1899a0298f6a23f828a25989fa2389bca3aa8c622478c7236485f623c98522bf975a1918eb203189c2085428b06186ae04f815a0e1859270e864606180a6164a3066188c7219a816e49f8cde5608f5a3d9844e3838e023b5851e13f8c9a0a2853523fc59223f896627e88e26f29b6a31c8f662caa30616489fa25988e26da8f663f68da52cacfda5fe48ff28798e66808a0232d81de3f688123d68f663b48ed623fa0b90e1c6ae04f859202283863489bca31885f623c8b29348c1861ab815a04f859270e81861ab815a1918a029708592348986231c9ada49fcb9a5c74d233de93610e1c1861ab815a1dea5c2314813e022838627e88e26da8f66760876e3529f610e1d9a2639838668646af16481860229e06348899a029a2a21a59f366b794fe3148d4a05c9c3e49f85f62bf8b664d8936a794896627e8c720d08c9e5b486ad49fc29e6879e8d348c08a0619e0616490be970927e17d93622ca8d224e9978e4c396e14e9c9fa1db88da8649b6a2c68f6693a84b12cac5922bf936a31ca4e25e38b2a5b8536b5a2975a2cac64a2ca53635f1971e4c3c64619c8b2949fe5c2164927e4c398ae93f98f54c3e31a4c38d2292b95ee13e8f3a8aa99b14c3e4ae609527f97085926689c126398d223f696223d98b1a0da50bb0228a0206190ba04f815a65488fa2f650bb48091fe9628a02646897a42f99521db88da23edb6a3d988f93dac78e22aa519348c5b68a2442b0618d2210a8f6a1a5859228086469349a366888b8a95589662c49ada58ea3068d8442b0228d42061804e1a584293f7ca02192a3313f6ca028304f6b66e867a6cf4d230228d42061879e25e8f6a1648fda348a36293890be7894fdb164897a1e790be3149ed216d8fde3f69a213f7c79e27e876e7808b1a8644fdb28086463d74f6b1e7808a350818642f99523149bdd3d5cf36944455b2038ec9061c08a06185593bec8da3ad8b228048f3a3d54e872c48c99378ccc62e0c61e2c2cb7a205418787c8185230c8822e28812280943a83041db3b5a211061d3c609181da2e281862308b0a4f888822eb933611ba54a3148592792a556123930d2c2cfee2e28a022c388962c2a4ce1db8e864cfa2a626f864a8704b0b2e28a02504934252b864a94d48c306181da4f1824628292fe22b8d3e92a88c22c2936219c933619285922ca4b0b2828a262498b8a2808a222c388962c2936a4ea846207a8cc630b89e63c6880e87b4b0b93f872692e48c33fb8b8a19786322309362118859256048c3280a46e3da8f222e28b0e225a4ae30b84624da418707693c6091908606188c233190b9230e25a2e28a024e793a652b864633741878968b8a2808a1e077865e32da46e3d68f6e3a483864f888120618ed24d888fe92d86fa96693810e1c63292e41db28093c609193ee25e927e50990862ed887622b94161e281da4ec934a1928b9a164a4ea6b68f5a3188c723a493923d486e62eea2b5076c81225e8fde3f693ca2e68b822e58cb618c865e077878a204897a2808a1e8308f5a3d98e1e3a4a2ca0768ed617f884624488c20e18c963788b0a3be53cb32d86322808ce63d6a2ca24485928c4527f25e8a021db88da6da8f6649f93494f1c2462808a0a87c93be4f48b8a2c393da4f2935e92a93c652b8006193a53552bc812225943b3db8e8e20b53cb091a1f24ef93d22258b0e2e28a02001845a30b8f163c68e9206193c622b8bb689393c94f6e1f24ef897a4f68c6a32ca53150dd23a001543307a8a0a42ea5294f3daa66a183aa6b443d71d883d5091c22e091527f192a59d091e1f2091927e33180062eb864e2e69f1642e8c5149fc0061939086167898249fa16e))) (q (q (ReplayFast.packedGroup 6 0x2e2889a7c944ff08c811227d897200193c24c2a4e912bc59a09b827672e419713f84ae065940112bd30e13f819612b47931938b8e3be468b832a37112bc9f625c93a255d94de34c8f6e3d9940e8328ed61b38a3623993de32784ae314933a5018bae8aa888e2e39f3e4c493fa1a280aa58b936512bcc8a28a8fca3f1879212b4c9f12594068aa9311239e10250144ff13f8232065898263194ba67744ff08c930e06584fd1abc68a2f18c7513fc59e26098c618ea31a60f86ae32799f21b399ee13f849212597a65be8bae58182761a28b8e09b9ce113fd9ee04f859e26096fa2e38cde3db8f663628e023b58e2e13f8c9a8aa806a09a8b062399605327c6928df46af631a31a60f863a5be99ee2e38cde3d98ed63268c9e2c38c6a65f86ae67c4b5f1938b5d4d8c63e339530f06581124c393c13bcc9fe3bc530f044819608c9931065c19625c8a02044804e2268a363b99b7e08ca57d4c2cf6e8328a3649fc89a0134f5731a8cb23d550bb0849bd9423cd3a1d24f7b60fa3c66774f5738a8de2208a5813d3d6fa2eb99ee2e3a4a53b3c97a5b24e532e68b8a5a34bdb04fa3392d7cb8e337467321ea29119ac13e84746432c68c99044cb5e19c864208d811219a89661a599dd044c236044867219099f12d7c6722d7466b164866919cc70e0448672252cd3e5b346731c381124218592190a1f23fb822e503866b19ea37d17dc9fe1e2897a17d8c9a15981ce074813e01a8bda6dc87c117dc9fe25e8f3a3d18b228048bda84f813e01a81c9044c672044823619085f660fa31a63145f725286720448646164822e08d86421c3983e50099de31c866a8cea51204f8f4e7818e5e17d96fa1cc84565e9494b19c822e08d86424979bd25004673044864225289963948f561648a0a2898a1e87c88ae3b3867231c816e8c698c26288f7a62f4673606983a19c97ed3dec97a2c3878a22e8ca13d5c9962828a2621d81ea2828646164a1f222b8ece3d58c7219a8f7a8448f363ce8f4e3a49b7e3978eaa33787322e38c0291f96f13dee50665e4f57606967e2c38b8e3268efb1548cdd3b3ca1e610998267499e231c816e25e878a22ea2c69444e5300c894b044864616486422528e5134ccd324e14e5308b8e513adce2a1e88ca1394d38650193fe31c896627f9ada2e39339252c70e171859208b86422524d338c693a1252ca062618bb6501a1f225293de4ce8b0e2e393967ae4c7f3578c992f5c0a61ff4b5f08b82361909401044c112190870e3528dde1c38d4a164822e08d925e631940267b9bd231499de7b489fe16d95765818f663b580891bec9fe830467327f936d105cb3e7af411319185921908eb6105811287c8646164822e19c89961be8efa3948ed6326a4f61c546fb63299e293d89fe1c5a54e55d467319185924ff93a250189fe5618ef9044c5921918eb61058c52190a1f208b859219c81125da97a25ea978232d89fe2c3a54e950411326586fa3de8b3e0449f321c5cf566608b1a5824113197872263298a22828b0e2898b5e0449e3d19cd3fe4f793a227f936e501441731486e610586727b64417314864287c822e3b386e61059eae6ae87164d9978216d8b0e2cf9f311c5c6e63228cc634c8a2a2f58bde07a8a0a31f441708b8ece1b98c8a3318d321c387221c58996105978293d8b0e2cf849a78f44173de8b3e1058f572c48b0e57844172d7841678f47172ee93664f78bde2c387164fe4ecf1b98c8a3318d3228a97aa5018f7a87c81ea282960a2cf99822c68b5e6b2885d3adc646164822e1908eb630a8ece3d98cde2e390be4ce4efb19c84621cc4ecf33290be4f74eb72818986501a00a9394c2b22c8bb51c5cc9a222878a3cd8f3a3d18e926df8f222108c2a26f89a61c58ce11e4c7928614eab26f89a69504ea327d8de325ca36d348cc2a3a8884d335c49e38084f5076c90a0764ccb2c38b6325e8369190c23619041872258535021c1860a2808600cc9960568a3a2828a2600c8ad24c2875e2658b62072408b1668e85021c08a1908086061828a2658a0a2898a0222c88ae645994265580062e294ae93a4b2b6af8ca1190c5920a281862658f569398f562ca80863328cd611b8b92190a5562c3958219a9821335d3ae5b74ccb3d58b2a02198666698a021918c7225e8cd66b64b633138a8e3554b2b164828a061899693d828a28281862658a2622b8f56061828a5b389962828a262cf808a34f90be02188762ca8b6295583472c383452d8cc5263a962668199a63f68b1a28088123d69ac68b24b2b32286e68ad8bba2caa53a2e28c263c69b7e3484b2b2eb8c5258999a63358b1a7e0408702181860a296ce0228d3d23ec76e31848c360285865754087230828a06189962828a2621d808a02188fa378853622c857660248fb15989fa259817e23e408702288d60a2818623089fa25989962828a2621d8b2a22c808614d980a9668c722d8908d021c0866054b6307aa4c52cac08a235828a06188c231489962828a26) (ReplayFast.packedGroup 5 0x6de967913ce55a335804e2cfa01e20c434706584ae1a58c9e1de8c5227d8972287834665e84f213f983a31c857605b9b7a3789a9234c9eb113fd97a27da55a842844e67887169218b8e5bd44f327d856616c983a31c8de222799e10d1c19612b86963148c9e27d8972044834649f8a363b98eea6df8ed693a9b7a5a14347956804e2cf8bae2e283467e044af327819604484ae26680a61a584f223984fe39ee2a222d813e253a58672644ff26689f625c856616c84fa31c97ee32d863a55d8eb23db8f6604f8eba3b5a32207244fb26689f625ca33a38a8de204f876a21d9fc913cc4fa16c84f24c244fb029899a27d897222d894e05fa51a21d8a363b98eea6df8ed655d9b7a5fd44f327d897216c85ba13ca31a55d95aa3d98ed68aa804d13cc5b215997f631c9af201344af32789f625c819641888d631484ae13f84fa13c4e0304fa289318c8ba27d89722878e7913ec9f625c84fa32d863a55d8eb23db8f6604fa0ca3b5a28a840864258244fb27d897213e8a367268eea04f8ed68a2864257044fb22798c913cd8a213e8cb618e95765378eb23d9998a04f8e021b3a28a69396d6578849e09b859a13c44ff27d856616c85ba13e8c625fb8eb613f4c638c6957631895a53adc8ba27d897228797ee5708c7205b8b1a3ad44fb628a31a60644af27d89722c984fa4c3969a93a8f6e3aea11e04fa28a12b95bd4c3c5b24c397e913ec8ba27d897213e530f8c69b7a3ce9b7e93a9699418c9f6065906242f997a63095763dba0ca84099e14c2d83a8c698c1418c9f625c819642f906228d8ee66df957693a96a5418c11249f4fc73e08f4f3b58c953bec88667246431668641327c19604480061a58c523278d4a64d8bae2e39f9939ecc7215d816e6de8de238a8d333cd87a23b04cd749f8ced318cb1a166a54d13ed57613e8f5a3db8ee68b28eba28d881a3184c9f0018d4a2eba5a113fcc72378419713f828a50084fe0a28196327859e33599de05182723de8b229568f3a581808a67b4cd713f828a0658c9e167a30a04f96fa19399ee3d38bae2e386527c68cde34e8f66335a301327c11213f828a64c44ff0658112287897208c84fe34c813e39e88e650193fe84790622c8940e3ce86c28aa8c9e1d180ba4c44e7b044819608c84fe34c813e07a8bae23994064ce864e2e39f1a3378d3a3d98cc61b08e7a380861a159849e13d4e2f873a0868474d33044819608ca30a3148bae23994064ce864e2e39f15239c04e)) (q (ReplayFast.packedGroup 4 0xa2d3c6623419732783460a2819649784166f484f28a888b604f817e3de857660f44f34979bd2498856616ca5963de441732783460a2819665f84f242f99de31499ee2c384fa6318cee075983e125857610544fb27f897a32d863a55d8eb23d9813e3b5a28a190960513cc97a32783460a28196287856616c85ba60f960631c816e3b38b1a3d18f221a599de22e89fe38a8ca267b87a25be8b8e11a8c2d12bcba671a4347327819604486960d1899a02984ae2398e7a029899a15985b216e84fa88d8c7245aa58a04f98427268f6a223983512bc1960d180a6266869632789f604484ae3da99ca13c88b6253817e946983a21d8c7215d8de113cc9f615985b260e8c72378888e67844af1a589f625c927e28d8ee63ba9b7e3b5a4ea12b9b7a22d817e5a144af25c8a363ba8ed615985b216e8de231c95aa022804d0d1c19612b86963148c9e27d8972044834613c883233b8c6260684fe28d9c9a3ba813e3b5a28a19095a5318c5763189e9e19396d533be55a2cf87167c29ebe193859a12c483327d897216c85ba20c981a56984fe335e36a190483316e8c6257896d6193826e09d9cd513fd81a227984113cc69631489f625c8b2613c927e28d8cee3ba8ed6) (ReplayFast.packedGroup 3 0x1e2992a22ba07913cd9362c3899605fa07a265887622b85f664a44ab065800e044834600c93c10d1c19628c80850a2caca2b188ed030c78a0318bc63484073222878a03186ad003c11208c84f2065a1f2021990e2c3800e0d1898201b8f3a1678ca901bcb2209c400f0658bb622b88b221d9086044823213c89820668086643992a2c3878a167a01600381560a28cc650c400f1e28b0e47891ea26081662878cca8058e9a3d9813e18e957632a8cde26889a63ce8d5a2e18b7e328884637f807201b8c6e31980c213d84aa00344f30219935105c9821628c723284347021992d))))) (q (ReplayFast.packedGroup 1 0x2c48c7d0d1c2aa94741970998262184400f0038112287819612a83464f0992e26588ba259a1f264399362c384f2603816e31c8c963cd8ec2) (ReplayFast.packedGroup 0 0x11cc472)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(1,50364460),(3,50393631),(12,59091609),(17,7929841245044377),(19,15409432533568),(27,109357593),(28,1043666750166766728214),(33,16265550367),(34,50497643049),(37,61186757),(46,28504847017),(48,1044117357797992062495),(56,7296521207104658),(60,6837815878689935),(68,31752735),(75,10946568595086),(78,12252776573075),(80,57747603),(82,64346836),(96,21381064334),(97,8330245610057),(98,13357122403989),(101,49903267),(103,30250205727),(113,24736245896),(117,15419115925680),(118,56537411607),(131,26267917514271),(133,10066995192540174),(135,21381065870),(136,25543128214),(137,25543128206),(138,25543126158),(145,4060005525695512089),(146,20075359784997),(147,20217631100425),(148,10492233332577802),(149,10915271776421398),(156,89172505),(157,86181),(158,59855013),(159,51728549),(160,64311461),(161,116901),(162,16317309628629),(164,10347922430381574),(165,64346803),(166,10351220965264902),(167,25012299410),(172,1144975072032787951076498),(173,12530342776454),(174,15829952975015),(175,15828877659782),(176,15829951401606),(177,15829952974470),(196,8178123507044393),(204,61170341),(209,3627344474259656839),(211,2200997849065088026),(214,12668317542456),(217,25012299413),(218,28947167359032),(219,33603536538),(220,10492234943714826),(221,48848043),(222,31455796395),(223,61430955),(224,61437099),(225,2183548465851691063),(241,13080365655087),(245,27030013074),(252,32932193941),(253,20218434833935),(256,16792291452984),(257,62743211),(258,17553723327163),(261,1117904826879797113366),(264,62740135),(266,21388028586552),(268,124653),(270,55936663),(272,9018477314857515),(284,2183722528796602409),(286,25684173479),(299,4403762071090055213),(300,44062760),(301,16998722261159),(302,32529542323),(303,32528492178),(304,32529540754),(305,16655125669522),(323,10911423485731878),(324,2254688603488180555817),(326,50497634871),(333,4265085753137737),(337,62217387),(338,17626477186711),(339,13081444705446),(340,195449),(342,7519155002404807706),(372,2183725627358617656),(375,8316592448919611),(380,11052161512006698),(385,2309849960702910756523),(388,25550480554),(389,15285306875051),(400,50497622569),(410,45673149013),(412,22967089928777),(418,29493698797129),(426,25012299435),(442,25144671894),(445,48062111),(446,51025052219),(453,13766475698764),(455,25549692993),(470,11406618723912196),(476,8174891275718697),(477,125671),(478,55677125),(479,59871429),(480,207685),(481,59877573),(484,98886189),(486,15833181032070),(489,25550470798),(497,1118157697169102237721),(498,1034821363151667218948),(499,25953923215),(502,1043666891110413513750),(503,28639056537),(504,31998186126),(505,61180553),(507,31327604873),(511,15970888681608),(513,8177645701632135),(514,2125489689979423114394),(517,61447371),(519,6697629893874318),(525,50364477),(528,11759150178276422),(529,11757088458443790),(530,11759150178276366),(531,11759150178274318),(535,4512023977606591631),(536,16383207118022),(537,14321487285390),(538,16383207117966),(539,16383207115918),(540,16383071587470),(553,30256766665),(557,27026076310),(560,1848139587001627213881),(566,23376993233476),(567,1173551972242431447611),(568,23376993233428),(569,15409428601408),(571,16797136956100),(572,17553581766327),(573,28639315097),(574,23380884757065),(575,34288006839),(576,6903391588219657802),(584,146304637960615586840257792022),(593,33202468511),(594,34150383769),(625,4185544952321740935),(649,30256771280),(653,24202299093072),(654,55937177),(655,34418833616),(656,26128587978811),(657,34291410578),(658,34418831568),(659,12674635349135400),(660,33736451730),(661,7281835314229838882),(677,4602202692570930850),(678,34275423914),(685,125675),(694,55675557),(695,125677),(698,10351839440555529),(700,13288408702633),(703,1206513303092462976857754),(704,8142874722520726),(706,54105771),(712,213845),(713,3419218117958217),(714,292715363348302481074373029910),(715,125661),(716,4583483298533962906),(719,61182120),(720,13766485398046),(722,6561189349643294764),(723,7444104398663094806),(724,10492439491008010),(727,99672621),(728,28947167351352),(729,15416541872689),(730,1173497366922792041531),(736,8810276530517658),(743,12530342776463),(746,121539),(747,237),(749,59091664),(757,15970888681625),(758,10255473355320),(763,34154060974),(764,2356471893375574433434),(778,59091657),(780,28397549446706),(782,8811378329097365),(784,17482581367950),(788,125652),(791,64327877),(797,520199608483262426000398),(800,34290362002),(801,17626477220583),(803,3947871807229455),(806,50497638456),(808,572496579138410235064342),(815,7332600410621087),(816,64317093),(818,28947169710648),(819,4620000814746067501),(821,2183161437763965481),(823,99670076),(826,34284602015),(829,26267917806702),(830,26267917806654),(831,26267917802558),(832,26267916753982),(833,13449173917031486),(834,1216004116748851499054230),(841,25953923247),(842,17626474054331),(843,17549555483807),(851,10527830424705064),(852,203559),(853,13353361944200),(855,13268983380734000),(856,17549418640020),(858,203529),(859,207625),(861,199439),(864,207631),(865,6147102886848636936),(866,219929),(867,10387094950403112),(868,211743),(869,5174290599591316502),(870,51022951981),(871,219935),(872,25854786699831),(873,3609435556244918330),(874,204577),(875,207649),(877,201509),(878,3429292128171019406),(880,10315903189158404),(881,151305),(883,32944540840),(886,26757124263),(887,34426681015),(888,4265430964281400),(896,24740442645),(897,850138489193081100820),(898,8987161402103450),(899,211767),(900,21319293627935),(901,213819),(902,196407),(903,211771),(904,196411),(906,2183900309579139128),(907,8743636204564),(908,199487),(909,10384342939601924),(910,27019522708),(911,204607),(913,208745),(916,24456239670),(917,534588087192023793954863),(919,222017),(920,62741675),(921,34274623129),(922,208709),(924,215881),(925,57750549),(928,213837),(929,25854793248809),(930,30254928020),(931,219981),(932,211791),(935,217935),(936,8330919845944),(937,208721),(938,99653185),(939,8743642249278),(940,4298827420170260),(942,219989),(943,4439050556547886754),(944,7444104811786046486),(945,7588219999861902358),(946,7516303143849202714),(947,25854782762537),(948,7444245549811274778),(949,215929),(950,21174338481684),(951,5588935808879710742),(956,8395609634841),(957,4300824314673208),(958,3826307141745285193),(959,4403832715787428408),(960,185137),(962,7507627572015766),(964,3983403811900484),(968,217969),(969,26267915410975),(970,4265089108318793),(971,11760322838567497),(972,6697699689193129),(975,26267915415087),(976,26127920830012),(979,28947171037272),(980,11759150178277958),(981,1173551410118321805880),(983,4476742683097144),(984,27836125711),(986,14871915500168),(989,1173570163732780195902),(1009,26335830921304),(1014,51022955067),(1015,26129795940909),(1017,25949978262),(1019,14595412521561),(1029,6414433028434974),(1047,14317319426183),(1054,31731013692),(1057,34150394560),(1059,17484862553272),(1070,8601223673445919),(1071,55939225),(1166,26130470967853),(1188,13354303825033),(1192,26080788114),(1196,13838695612057),(1204,64334019),(1208,13355109131407),(1209,67233851),(1213,49888915),(1215,67224271),(1216,13357122403982),(1217,49114783),(1228,11757088458445326),(1240,13378459689580077),(1245,8601228251551789),(1247,28639315078),(1250,6019629290723245599),(1261,26088129695),(1267,16799283109933),(1269,15418974089336),(1288,4006810749039628455),(1291,34156178102),(1293,13383272603097664),(1297,30247047833),(1298,29712021170),(1300,4150361199649049736),(1310,2180901627193059233833),(1325,4265430963222072),(1327,31602362568),(1336,57767572),(1360,8743629385238),(1365,4265430291345428),(1368,2183900653176516628),(1369,49897119),(1370,26080788119),(1371,28636704409),(1372,30254928037),(1373,99661883),(1374,31466037963),(1376,3804387288838192),(1378,4294124475286114958),(1379,25550470806),(1380,25550470809),(1393,32529540757),(1437,7614212822613657),(1454,55329740892),(1455,67224280),(1456,1163827537165161588665478),(1457,1021444628315177932855881),(1459,67224217),(1536,14538717854997006),(1537,57753236),(1555,185097),(1563,61182147),(1565,11565304672823),(1589,529875341137308364835844),(1596,8951010391049870),(1599,61723304),(1628,8328098126409),(1678,55636061),(1680,15829951401609),(1681,31320526473),(1682,51036076092),(1683,8985096327357593),(1684,61164169),(1686,16247773284397),(1687,16036111405223),(1689,6556817215477791),(1690,1958964517782580133918),(1692,4476744286105113),(1694,25009398918),(1696,62740111),(1699,8211108992733351),(1712,34276210354),(1718,2183901409628420152),(1720,2291987044771078206),(1722,13480089613266992),(1723,193377),(1724,4265433113074232),(1725,7044585113294917),(1727,14868151087764),(1730,99949),(1731,195425),(1732,8330248755767),(1735,66940575),(1738,51304494647),(1739,2273370874297187904661),(1742,196477),(1743,8743634108990),(1744,2180901626364667392041),(1750,62233803),(1752,196465),(1753,4619861871499967529),(1754,215893),(1755,261619953289292855430646852),(1757,2183723905202811417),(1758,50497630263),(1759,213885),(1763,57767445),(1772,4257390680574286350),(1774,2180144740151070579231),(1775,34418833585),(1780,55919769),(1781,8952115276639382),(1784,2051487103507484191878),(1791,11439874102266884),(1803,56000821308),(1818,8601228253153325),(1823,8316592178887725),(1824,4258306301824622637),(1830,8328098127892),(1849,17551300312730),(1854,8034704886680712),(1859,4476815300669496),(1862,14663329332885),(1891,2291809883942845495),(1898,2292128882443198026),(1907,4619860497102043693),(1912,7894105629704243),(1942,3429221881669775415),(1952,20430486040),(1962,17479206497904),(2002,16789579782697),(2004,34418833561),(2006,8395609634836),(2009,2199422119911302156368),(2010,8396817594388),(2020,34150391491),(2024,10280714513697289),(2025,32528492181),(2027,8177645703238280),(2028,8319469927309884),(2029,49888918),(2030,50497613337),(2031,61182149),(2032,23932512403),(2033,10915272985439766),(2035,64344776),(2036,196383),(2037,32932193938),(2038,41757838),(2039,13219013931671),(2040,11687544483519044),(2041,13353361943174),(2042,13837351070856),(2043,26080786054),(2044,8425243860378778),(2045,101029),(2047,17557080081079),(2048,16935246204054),(2049,81543),(2050,59095241),(2051,8739738646583),(2052,217929),(2054,9023998812868721),(2055,26887639596),(2056,26267917515835),(2057,63530651),(2058,26267917774367),(2059,32139233480),(2060,10351220562611727),(2061,25952075406),(2062,51304492575),(2063,8812748686050463),(2064,51304497719),(2065,53310635),(2066,15828877659791),(2067,196473),(2069,199467),(2070,61165733),(2071,211839),(2072,52529829),(2073,125605),(2074,33604335282),(2075,201515),(2076,26080785047),(2078,59093200),(2080,199463),(2082,51036076097),(2083,25543128217),(2084,4439367835572841607),(2085,31332585639),(2086,4241209726855632538),(2087,67217467),(2088,119461),(2089,121509),(2090,59061396),(2091,295535712162958065967576086),(2092,25952075418),(2093,5588619561848549910),(2095,6697271100995127),(2096,51026887227),(2098,220001),(2099,27836125855),(2100,17556546614943),(2101,34276195990),(2102,25953123987),(2103,215863),(2104,64345812),(2105,11969020535544393),(2106,7614211478072463),(2107,6977933679333511),(2108,25953123990),(2109,8743638039612),(2110,7613041099483272),(2111,4617465615406617124),(2112,24204447889481),(2113,50687647),(2114,13288006053552),(2115,6777679272678298168),(2116,13237654829437496),(2117,34274623126),(2119,45665790484),(2120,1173570164624520418374),(2121,55915673),(2123,13353361941641),(2124,3897878007022693512),(2125,25854794575937),(2127,5912387943879447048),(2128,26267915417135),(2131,13237652943826473),(2132,1173570270730616077368),(2133,7887907310047788),(2134,49888921),(2135,28603573653592),(2136,28639315103),(2137,50632112188),(2138,8177645701639816),(2139,195413),(2140,2273154701721233337481),(2141,960891118572424956996),(2142,15147331850388),(2144,33200091796),(2145,14663329327750),(2146,14663329330310),(2149,32676104360),(2150,8743642771512),(2152,49110687),(2153,59063956),(2154,15971963998856),(2155,2199422118262034716728),(2156,41757759),(2157,67224265),(2158,7613177733124230),(2161,56966798),(2162,51304524862),(2163,51304526398),(2164,13353363512454),(2165,28102444191),(2166,1173569881087822822414),(2167,14539469066366486),(2169,6146716136868451396),(2172,115401),(2174,2183407246257721926),(2175,32944531656),(2177,26267917808238),(2178,26267916753995),(2179,13449173917819471),(2181,51304524910),(2182,13449173915696175),(2183,13041442841),(2185,17626476148383),(2186,26267917541967),(2187,17557083483807),(2188,34273574554),(2189,27028967577),(2190,51437426780),(2192,13287999485070),(2193,15283955259029),(2194,1173569881637981285913),(2196,8398294788628),(2197,8743643553357),(2198,59091663),(2199,11760047558270534),(2200,23038101347390),(2201,25854794575897),(2202,47270111824),(2203,14868144796296),(2204,181071),(2205,17002750096008),(2206,41759374),(2207,51304496183),(2208,14868147417750),(2209,13353363518101),(2210,24740442772),(2211,14251012465807),(2213,33191962760),(2214,3811453721503374023194),(2219,14868151087752),(2220,267108216900325312369371933348422),(2221,17556546616507),(2222,54345366),(2223,47270113360),(2224,4403832707315193897),(2226,14537478889829919),(2227,8811377389573274),(2229,16799276025964),(2230,8176061791425160),(2231,4185826977996690084),(2232,4186143707004490404),(2233,25855600668728),(2234,47270109257),(2235,8811378329093786),(2236,2898338761752728318997),(2237,26267916727855),(2238,13357531612319),(2239,997784500822728020500),(2240,34275423922),(2241,27025822361),(2242,55932564),(2243,34423792804),(2244,4265430292133432),(2245,16241430648357),(2246,16255839775),(2247,32805857988),(2249,3212766662235806251),(2250,24204447887437),(2251,125635),(2253,4265429754474516),(2254,8330916687892),(2255,125603),(2256,27295046827),(2257,24202298040397),(2258,9019316715674149),(2259,10461492041759),(2260,13081846045850),(2261,32931145365),(2262,33199580821),(2263,10878109925932),(2265,67224277),(2268,24202299088457),(2269,8597655107217458),(2270,27701330513),(2271,8743636991032),(2272,1118157381336404369464),(2273,10873812861465),(2274,14594481679512),(2275,25919613872660),(2277,23377664322068),(2281,12806293055020),(2282,41775035959),(2283,14321480457864),(2284,15420035998287),(2285,16240626391589),(2286,17622434922126),(2287,1660426736839451668),(2288,922320886059646106759198),(2289,8326479900180),(2290,6867784797507851290),(2291,5921852618752552),(2292,15419375149087),(2294,27836124337),(2295,16655125669525),(2296,14183085425233),(2297,8951012270366371),(2298,15486618512532),(2299,11758256689549838),(2300,13449173906783279),(2301,25949978266),(2302,31451860623),(2303,32792146453),(2304,156425),(2305,9292596612697092),(2306,6489096157701104168),(2307,12530342776457),(2308,15828877659785),(2310,5569589186680862),(2311,60644523),(2312,7472512969771584),(2313,13420730565151),(2314,17552508808857),(2315,27970078361),(2316,14183106921041),(2317,15969947562632),(2318,8597655107217428),(2320,51212441),(2321,9019316742674986),(2322,56732355),(2323,29583836825),(2324,34410426537),(2325,34415407160),(2326,59085507),(2327,30254926019),(2328,59091651),(2329,32808217284),(2330,50683551),(2331,13377839062876731),(2332,3897948512402092690),(2333,25140472974),(2336,11759152459977801),(2338,26267917808190),(2339,3529349403372005657662),(2340,26267917517371),(2341,25953123993),(2342,8743643556372),(2343,8988741414250158),(2344,15491464511118),(2348,4295673070036803214),(2352,21235014174),(2353,7751160930282040),(2354,4476741740692027),(2357,32805046932),(2359,59060873),(2360,4265429349732920),(2361,29046968473),(2362,99654189),(2365,29039088281),(2371,7516303142908367898),(2372,25854794574392),(2373,7085277397200020),(2376,16934844335766),(2377,8949360035687976),(2378,15146779488402),(2379,50632120412),(2382,22578233905),(2383,1044189415392566861326),(2384,51034765377),(2385,6132541287588376),(2387,51168727096),(2388,4265088302479416),(2390,25953136297),(2391,1173497366922792039967),(2392,12527377637433),(2394,2898338761752725707290),(2395,7614420870303879),(2396,25952349871),(2397,64072345),(2402,13838695608980),(2403,8743636987423),(2404,24202298039885),(2405,13838695608853),(2409,8314796318415401),(2412,109353517),(2413,109361211),(2414,1173497366921583295535),(2415,8743636204600),(2416,7895894752280665),(2417,2183901409624485933),(2419,2584132009701134314516)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30086,get4 s30086 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30086 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe9ef5570defa7c18c127c455bf040821d04bc12e8eda31675e412f71e9cd20e49c59042c176074a472042812d56dcc6a3f1820d56cc6be1b284c5569c1327e986b6130559f05da475561ce928178f522458cf555fcb9a2e2972155bca0a06281fd34acbba34a54df16ca109388c68e5378e228bd556325b889236694ff6c3a345537ccb618fa56952eccb288649032f48812240a3f1519cc724da434f32d834d4c7ccb6128863a0d35097265a0791b8c6e28564ecb0639fb5026c17a0269fe9379df1a736839a76d4d036df8ce526ec87e8d189ba3b848a30df86ba0e0475b20887ae1d647f32ff883e22844ef24d853e01742c31fca171017cdda0b0805e25544db13684ee34084d670144db6fc9cd61369ca5340dc2613bc4ee1379e752d2cbfe2d249131509a451fac7ea2cf48270338d82379420752e931e08195de08b9466426909687594de58d94ba4c78206577a1f257d822e51988b2586960e21e88121e28a0a2ed8a2658a893627e9fda02f8eca21142075379636583820656d89122099465244d63e87c95f622c8cea91a961a591959e1a69d8d209d4de58d963e2e2820656da1f257d8896209962a8968cee5869646082c69e7634207537963687c95f658f889684194662e2882658aa25a33b961a5918cb22ef8f2e2448e9e081820a3e18d01209d4ba4c7897e5379636282814620989be89454df52e931e08e95de08c946684185ca56d9876801909a425937e3149e9e19384b152ed4de58d94ba58a895e27d909a425960e58f889a2c9a26a57d93ab3b9a58a2c8813e49f4e8796d8ee539fd3aa3db957526de05e3a48bbe26d82123a148271db89fe22ea2fe209813e39f94e28b295d1537ca0a2658a2621d9f5280288ae58395f6586963e280878a2048b8a52e962a1dba2fe3c4813e2efa4de59181ca0718d367f754d72e2846294f4ecb3a5882b3a0882907bc176074a47204381ee08749132ef878a28688123cba1223a589122808ec922cc8ae22c54bb426909623d54b705f815a26381e208780fe07254af056a30950ed43a13a84de799543b70684ce70254330b582f674b542750994326fd84da72a543313b84d670254277369c2a1379e79508db5e1ec9eed504ccc634e540378584da77a53db20488ba8f253cb18e9f69161cc7216193694f1d1be46092ba8c690414f0e40200053af25ca381036c0da508a0ed4eae0ca89a53a705da0d520ac76e20a53a305d821e04981ee84b539707c8cc68349a8218753872dd8381418d0627299e761389e61418d06273584ce7a7506313284d672e4d9f28b81e23484d970d886361289d8933ec636128826e72749b73a4a05e26d4cef34da365337c5b255b429b01083ca0a64c2f012831a02c4b7f71d9cb20b99c45165c596166934d089c1e20894b032c096c1270c6ba1b785c526eca1627ca29926dc84e212891688248b303aa4a227289d2219894e08746af16c88b51a5c69633e8f823e28ec636789ba085469727089b636582150daca0a599836a59b8c6a595a00a59488b24c9869659688ae2ed86ae597469725e889631a8a1a237878a1a5964e2df81620598652563946d22ce00a59489964188a2622b96590dad6665958b8a4e1965e2eda36621d88b234d96520018cee25e8b0e4c985a60da8f1e3d98c2e1ca8cdd4e1d656061a1f2594536f2de837d4dac97252d530f4c382324c9530f4da930e592936e8c6964d4dbd36a4c3964a31c81ea849965e4db813e417c576417536f07aa12659789f625c90a642896562c9a58a594536b08d80054c3c5b24c3817e22d530f16c956e597930e59889ee25996522c996551d2cd361d25363813a04133bc006044946e5958a022e28cee59793623ce9b7e8308cda5938cb2399966d33bd65633b964a31c800615f8b8a280811251b9af2598a3662818d3e399964e18c9ada25ea00a5944cef5958b8a2808bae001811251b9306593859219195767a68f6616d8ed633b84b14d8c966368818633b964a594a30612c530f4c39669478e12226c91e14c3ca3242990a25958086011946d4c2e38a171527f257a39531fc95e31f51eb25ca5c1060c1ee06051e325ea2b1418c8825b1505f2599561065c19680f4f7b280a46d3b7c6ee8ad4e131938e113adc0220574ce732c8ce5233c8d223384bd340ccfe34089c2247891631d4e8734089169234e7b1608edd384cb8e3394dff25ca39524fccc607a8a2a1878616398893e8ad4d5b1a8a1cd34cc9f655d4d23232a2ed33bc5a23a14cab2c38c21327df1676c83927854c7f27b88d931bccb62e393611fdc98a1fd464389a9aee1904c6789ca371030c88a0304c63123905d2e1cb1a1668ca52dfcbbe8988f512b2dfd20854ac727ca5b920cc97227ba38e02247c724ca2751abdb761f146972258f2e2ef88121e28e9a84889b63b145f702f9589030c45a030436f07a836d0aac2aa01944ff9519372115934913ec08658144f731aa15110acc7210a8e1113cc0864f744ab0b88ae9) (ReplayFast.packedGroup 6 0x4492dd53be1f253b555716ba10953bd33628c96ea53b94f351f80865b554ef5ba90c24318cea84188365bb967a5a6816a550454b8a0854a5144b038248b01530c9621db887a1e2a1751d4c6c61d454b73839fc552ac69a1a1964d500c2324d0417322d809a05c8025380ce0212c53cf08e934d4e4dd4a0be9d1d179c28e19f9d121799d5142fc28e42f531f3e68232400526f08e8005481c2324ca518b1b493b5461c2ba2e78a764c050bf19f9d35421d32a05b92dd3f6c14637f4f7308b80053c4c65682f4eab2828a3d39ace6a221a15539ad6e221f96d5389d35208c949930cc22e4d348278d980b90fbc22e52543e30f8804280c80ca3608dd50dcc0b60fb883e209837101fc03a00b8aaa1eb807e1d644a731c84a630c4e0b04495323828e2639a99f1389ce0a38999ea044953205d9fda02f89fe49c926e4ac80ea66299da8dc878a2218ee23b98e926df8eaa2114e6b49c926e394c99659d9095382c11254c870e50385a6394813e3824e5338999ea044953227f95568478c726da984a3d993061be98d1389c70e389908667c4e271c3811254c823a503815a05d90be52da515382c1e264f940e82a823a67c4d1718ba569343d0be1de49e388c89e288b455f16c8c8a1574d0b2f4a1d926fc97222189be8fb8e923a78ee23e18a3626aa48926fc97231a89be2698f75340ca0e311c15a6014b6f05da2b92b1e3722f48ee23a4a05e882a481240c6762b147d71f5981624093922db822e5304b6f61087d660589024e4918a4618c465ff858e5a3a1a25d784561928a0239493b619486f21cc98823408e4d205cb6e20549031f5893a2409871311c7d6605863232d9186462890261c8a0a61f811216494c224e9392260a00a22c982a615878a29198823bc98662ed88764ed98421c088123f6975e3d68f723a48e5e19c88460f686521cc4bf38d9a455291c592198a37d24ed6ce0048d3d240c7d6605918646289f608d823a53093924ac88f660a984261988cf25b8b251f5c7d64e4885253088ce08c9871233d87e28c885253080866104853214918646293b5214d186801918a21498721af86d21b6988261097fe32e975e194885a61580ea874485b27c887e240485346291861f5939261f898233a9882958a37e19493b520dc1e21af956d1f5d18646298421f594c292592b201197fe60a9872558968d1f5c7d6610482f35581d11f5c7d6021987d1f5d87e28c823601398411c7c85a2fb45fb25587d6074454f099825e153453707c8cc61bc861d12bc4ae225887a5ee44af5e488825e1443f27fa0f5079c8ce7e98c4627940af02b9fe9076c59e55541cb18c864a5ac41b3204882d018cc722f64013004811e42540331a0931d004c01201896ce34d8996282909628ca1f206c81e620da1f242588ae21d81ca64e99226538b8a28088121e2803265689621db9b6e3028f11072c00e53b94ea53988121e28b8a280818625e8b0e53c9b6e1da8a3906cd1da48391e648190be06191f5004d09621d81b20048a6a2a38c4e95da1f243c90c243690ca14d90e9037ccb619185921288c7203789ae950a3123d6890a87740df31c85fa82b81da389405b41281124b2401306c96ce2658a0a42581e60c98a322658a0a5b38d3601881b242581e610f885294ea4f6028a1ba004817a03795d2072806624e8d0e016844510fc36a11883275ce811252441e728a81e285696763448d2106cc0624258996115846e06ca15a1c0913a44f967506cc06211b84565b38d362658a0a4258a46342a1f222b8bae079a4e631481fe041811a4f38bf206c81d20c98e0a71a843e0c5827506cca2a06c871e39a41e707981ea12b81cb079802605ea12e07d81c9342d7de04494a9291d04600392c512bc01a2998a8291392d269e828612b485343d8112401483764d94fa021996d018c032018480b22b90951c7cd121c747071c0a159018c99631480621c181f66bf94011c1c99631480622829e1657a909628aa0aa053870655ea2811c1ddfe29195ed018c9965b38d3657a8c522828d0a16d94026a19096785a0aa05381b20169e221c68835016ca2a3468d16344895627988522058b0a2978a6e2a18a7e00984be018805a202843e1c1540307a81e607d829e5004d0b0088a8a90a84be5739dfe34281f6500d4026fe4d0b1d987626a18d0a06c81fd573d5ce1c99e15573d21215d915d343ca2a34395ce27955eb93796ce34d8996282909628aa0fa053815a31495ea17081d207d957a2919dfe78595ef1329de955ec942348a0722798a8655e4e6b2508d2281c89e62a1881501fce6a35c807d57ac2765b3a1f2265a4de34da0fa0568c522cf8a3207da23278f9c926cc8b420c195d608155df1c5820667d8b1666155d702187150c9ca2a1bb81ea33188fe1118d220c9825e7f995d30a9804a84c47075749fda1c155d305f81761c14bf328a8d0e2fc55cf7fc885620543271bb84468ada1828a5832617055cb31aa5110dad6620da9669570d5c27ec9ef2)) (q (ReplayFast.packedGroup 6 0x43549234a189660088a8a13091ae27f8cb618e8922251813e3ac494723592d22998286137e37690e84d21379cb9248d1ae18e8cb64a1896616c8ef23f347bf21da42e90c479b166859e4c845e77fa899a85a458306887bd0f5c9f639f41532588b0e32540db1b481520f597d61b686d205483d65f680da1b2975a194898212bc58a8df43d71b483d65f780da26083d61b286d21b686521f5858a8df97e10f5c8b21b286d21b683d65d997525d8a2565d343d722c80da1af86d21b6865287c83d65dd8e1a5f943d70368652260858a8df8c72036858a260816a1af86d21b6977a5f0979a285878a2c38416268a3110eecdae09042b721e878a22e89fa1db8921036c6da1b480da4de86be4d686ca4d586520ee415303686be1b486da19481520ad935a4de83bb0ee93250adc6da1b486be05482b65de85721e642b7054865289f8f8a8328c7a32c897627d8f7621d86d21af8e1a443910a0ad8cbe5daa5925db42b712582b5054c0da1b286d24d589761af97465d3964a0549b0e3664153441910296485825d440db1b486be03697761b6977a1b2974632c83d5036c15205d86ca1b486da19480da5d997624419fda8ae92b201180be5d4974a26f9759036c15203686d21b6865225197e631e8cba27589ee25785e612b8f75275c6d245180465f5494705486d21b68576251914e011879a5f6494732e83d70f585e716e82b50f5cc72036896619484ae17989ee3dd415303686be1b286d21b6914a440910a45089666caa04e6de40db1b486da19480da054856634083d51e6d4665f943d75f397ca25ca37d054c0da05d86be1b286d21b6865212b815225b8d025d597ce5dc8c7a32e89f63dd415322d911a4478f0a5e240db05d86d225180da054873a22d8799054e36686d9789036c94605d86ca1b48a2e44c91365e397c638e899a02988b6231815216e83d60368025251c6d22518d025f149471e7879a1ce96cd1e6ca2e1b686d21b281762659bd622c81d2023894629e8a8e44a879a324a001251c17626581d28fa80fe4e845e705d86d27f6a44216191328a1a28a0ad4587265a0ea42544af05d88b61b48b6e12b85865e397b621e97a5161cb6e05d88b61b485865e1888e5e4458722788865ee44af21d817622d86d21b68bb68fa813e12b97aa5ec97ae92697a112ed11e22191250adc6be1b4810a12e82b6099825a4198cfa44244bb1b4810a299906a09e86d21af910e0088a8a56c8cf90adc5021b4a00607886be04282b605da2860dd8276009813a12e8a6229f8bb256f812f193812d0ade00607886be1b486da194810a86285860ad9779161cc7a8728f7e2c883ba4d682725dc43bb31ea1ca3df9b7e3668e1a4d942b75f3937a27f896a0518572381410b04283ba0ad86521b686d21af966e4c98e1a593458355aa2b90adc3ba0ad850214490a64ed451f8d4837e29f84bd144ca2e039a1a28fd8fe612485122758936254805e29b8afa92c4513039a1a21248dba10d43bb0ad810a12c85020ec828e0ee918615b85121729d45144c4b20ee82b60ec856e19f869a14490fe4ed45134bd850233a822603a851207c89468348cc66a0862692784bd144d6aa5ab96b25a889f631c8b1216143bb12c810a19486da1af851215b83b9144d32e5ad816a39ea0de3e0a27d0eec6da19484b20a3810a0ee935205a95ea5d0851e2608e0e3cda2650eec65212c828e6ca8f8283784a214342b704284b23e6816a16090f231c82b6428828e0ee86521b686be14790fa8ea90b10eec2b642884b2098825e09981ce42c85e642f42b7098825e03986d21248435073c26686881f21afa351042c1763f9a49612c8502144828e042801a00890ee42da23661b90f60ad829e2c484a274e410b12ca49605d8fe6144828e0dd850204281ce0ee8e3a0d98b9e74fa3a64ac4b9f1cea159161c88e4eb43bb2cfa01e7459d6a1ce874275783ba74941cf05d8fe61408b9e89e410b12c856e92581763f985120a3850222d8b3e807810a265898e31481ce7b09d4a34e86da46145130da964e1619669073c25e07390a1042c17622da01e2cf8fe612c8502074a40e09d810a29a8a8e4288c4e073c28e15b9d4d042c1760738f0a0428c5214453a307b810a4e856370b1945158bcbbe56156071a18e1b31e8e1a6ca46733e18e9e19c55f72c384f557bc57a15f934d57acc7a31c9741395cb0e39555d31e2888a2efa25e88142d30b49df50dbc36e00955cf5ce80865bf4e1b386816a128a0b5417cc72417556f16ca2ad53ccc7a24054ef28284093dce1f23dc50c702194991c2c0e61c250c305d86e93dcd6ea43090c63dc8a3253b800601194f153bc70e24e8f7387c96e687c96d687c94ee0018a322e28f7251f88b25b68882573836a2f1846255b8c263c58f1a3a4a05e6df8f523de89165a6a2161e986f25bb55cf87c8f7251f94ee001a1a21bd969a59e8f7a3d6a05e81096ee55ec7025594f7387c933653b8f710e1c9660e1556f22080be039a53e0da5563) (ReplayFast.packedGroup 6 0x67875e28e805a91085ba88d85b215982b608085d602b93c610a946645e442b10a87d641b91662238641130ca8a00885b21b384c26934d9b21f92592ccc87e3a849d733a8b310adc05a17588ca0ad8a222828d9a33a89d5366c05a0ada46202b8a822a28a76299904a312a45a40b986e2c39f8e34d8be24168bbe7e242b702b82b6410904a2238e85267c97227da3c10adc1be0ad47f70a18eb613742b701682b62ea86da17580222a2a1061318a8291a837a6c285dd0adc05a29d899e29987f62a08be22a2a44a31282b5267c7f6912805a02e8d3a91447f7016a1061758a8229d8a6600689368359fb62f886d20b187f61258d9a26780ba02a9cf9366c93683581e228b88ca36647f70788a2e23287f6366ca0e2cc47f74b482b72998a762cda1062a08d3a2e89b0a4c29eca806a56106fc5d60088a8a016a1061318a2e1d78a6628ea15a05d86da9109bd602e81be09e8c56136405b1fd805a0ad8d9a39fa45a410926228b81e23819b1e037918139fc0869169261366c2b625c87f601680ae39e8d9a39fa592223926539fc9728d1823a3f24d9b39f8ef63664e7f3b99b7e27ba0c139ec9721d78a3a02987be90d8b061648e1a3ba8ed63264e1b8d1a26a4964e0738192c1344cd128304e0717588ca33ca4ca2cc8a0e4a548b705d88b5344c55294442b71fd82b602b805a3bd92a64b292ba223a26a3b99b7e3de92690ade1f2016c05a0ad441705a8415237c1766f5405b28885d62328a0a01688de275c1e22cc48df28c88de41292ca0219265237c05a1fd80ae23792464b689d63e18e9e3cb9269237c05a02b800e40b905a22288de40c405b1fd805a0048fc24918982918922e08b86fa40b8f666c78ed63689165016c7f602b878a344a462016888a381800e2c3903a87e9031381ca1641492a649a8cb62808f7a07793d9344ca0a3678e063868d120418a3d386dfb624d810681e4e077f6822624d8d125af42b71fd80ae0ad924648d8972003902e381924e9248f8a832a5924874e0749189f608e9b1e3f0916631c857e1ef8de1366c23a3f44beb08e8ff90adc0ae2fa82b5345ddb678683927c64cfb039a2792fac88627d8d990adc2b649849e31968d150adc0ae1fd887a20492ba25e878a00390420ad9fda02f88463a68e9e3b58f8692492c26c78da246042b74ae897a2858936058818e4608c720ada44a4a547f739e8bea4808cfa1fd902600392111fdd07648480ae482a45a2788b12477915e25e878a2228ece3d1a01284f87ba01d8fba1fda42133ed2122fa920233e8e052fad21202b8bea39f8e0627d8e1939fc87e47b4e1b484921a31a8cba25c8f761a1868e39f4beb39e8e1a02b49e32a08a761bd8bea2784e1b4848e063ac91de88d8fba477921238691fa3bdc98a9124e1b6c791ee457887e3864eb341d9212221a2ea3ba8ed63b39b1e4574e7f45786f64454e7b02b8e7a3ee8e7e480920a22392123a1c97227d8e8628d4e7f4848a222659446003902605d80126f54e7b482921239f915e162816a31c8e7a260819a02b8a163ac986e477878a32885c66a24eb348480ae916920222389f64eb4e7f39e921217580ae2a08a7639f879e61b8e061bd91160de8bea2f19dca0d8800501cc1de01c4e7f48489824778e7e6c78e0539fc0ae916920222392124868cba2efa2063e2a0ca8d191ed39ed21202b875e1d88b062c391de91680aa4808802223898a88791f9386e26a3ba8ed67ee4e07003902536ecce26dfa15d366ce868ba485384188511c2dfb61c29fd91d4c4921d44d23204916d33ec5d629fca822a28cd22828d9d275c662161ccba2ef8cfd02bd28629f928e02b91f2161903627591ae6c79176037c65603749d729f928e2758cc62e7ca2228281ea34845871618fce02b822e47c4a7f1618fce02b91f22e7927633e8f663b58a7e4a14cfb02b91f233e864a4354cfb2e7927627f9a492e7c75e91789d71618fce02b89d647c4a7f16995c9275c23a49e458702b858640d800e4a14587275927a2658a2205da52229f91763b29fda14e858529fc9d649e8a22265817629f85026f54a7f275801249e49d74a1875e28e927625780ae47c811240da15a19489d64a3a37e1c9843d275c0ae47c811240d86f26c791ae45d863232d8c7215f8ef5248ca2e07c8d2102bc92202b80ba42092862a28a663128a8229d92524a08ba22cd8b8a8b0494727d89723d5492325180af248927a02b875e28ea44a3f3893608ca0f240d494702b892249e92522a28a663128a824a081d62e8889a2e2811e7dc492302b92861d78a8a2998a0a10294e24a3813e313a46649da49a4a047f7281a44d02bd1ae24892762a28a66251917631392861d7a46649e897218e8d3227d8f6e3d9a0ca3b58a3621d87f67a7859e1668fce420817e02ba4311fdd2861d7876215985ae32690822c18b1a1fd9225251e32e4a1857631c875e919936a49e49230088a8a13091ae4a18a6623592d2248917615d84a279880ba420827a729826e))) (q (q (ReplayFast.packedGroup 6 0x31c858a8ce92aa895925912edeaa1f5929e3f884af162a33910ac01a845801a0888a2e03e9bd6256842a83c958e3ee915e486865212b442b03e801a28b9bd6261895a088958e194842a3ea9196169a37d10ac65207c8c7215f842a4aa8a0a931442b15fa37d088c01a28b8176088842a12e899625144bb10a801a088a49605d802228b80fa48092c24c195924609bd6194857e256a37d10ac01a3998223006802201691be0048a0a29d817628b89969488a8a3248a26078817628b89969488222087853a043a26d0b1ce9a3e095d1008c01a28b805a12e802292582c6469899a07884290b1c05a008a4961ba879e05d8a2e03e80ae1d781e28418a3a856a0d6910842a46d873627b82c51bac7da008c0fa01680ae1ba80223ec91a6841915631c858a22189f64eb8b0e47144bf31c816a3b040234c18a8a0088a661f392d212f930a1fd47cf10ea0f11bacef61ba86be03e80ae84187a61fe8faa27d8c723f2887e37885661f347fb84180fa02b87fa45e8c7216289f63668de11fec6ea1af9fb624d80fa1e9a10602b89ee25c87fa2388b223ce8ee67eea59245b47fb27b80be06987fa89a8de23b8891631c8e9234888451fec75e1d8887603f87f91bac0fa01680ae3ec89f6841915631c858a378887e46a44bb006805a12e919e20a805a00684ba46780fa25c80ae1d781760788a3a8569fda46d865202f89ee1ba91a68dc89be3ba91d63b5a23236891551bace7a03e44bb03e80ae2c988de12e921a31a89f6912893626291de2b186ea44549474c19bd512ee1a2237a44a26289362c98a0e1d78a3a2fa8d9e32b80fa25c80ae31a89f625184ba86c8f75251cac6240921d237cb2628c8d422518b3a2a28a6631289f62fd930686888de4414b3b2518a8a2998c4a28c8b263508bf68689115251c9462c9921a4aa80fa38289ee2488cae03e897202ba5923b99b7e95049472c98b3a02b80fa25c8e6e9648ee2817894624da1b28734e6f2a28a663128a322c98d422fda1a24484bf702b8a8229d83b22f48bf67e749472c989462ced21a49c80ae03e89729648eea3b58da24c19195251c9ea2c980fa25c80ae25191ee9648ee66df9435251c0fa25c80ae251925a32ca5923b99b7e3f790dd251c0fa4c18a2e6f5817608e8faa3f2857e2514b2728c899f8458952352a225131c4c6834458388984c7254a11506cc582409401b1318f9606c80ae2c99042412888e03e8972016901e008801a27d8a363b8a05e88a905a377899d131c1b2412875e2a08a8a2998a3a2e884c617acc4a7e641b302b8b26410904a223875e17a8a3a40e89ee89a8ee63a0903213181b117ac05a40780ae2c99042412888e03e8f9617a8d3a008801a23f899f4058c72162899d17ac0ae2c99042412888e03e8bba40c85ea167899d2c9e46203e8b26409805a407903a27f8b9e331905a31a85929448f3a6dfa0892c9c05a40780fa9188a0a40e94e2102813e416a49a41249bb08b8fb1243c9fe237c646803482b08e8fb117ac87e27c89062458a3689c8f51178c6ba349458308e8f95131cb8a40c42bf27c881232c9da90adcbbe31e8cf50a3cb1684f40fb01691ce0ad80fa0a392ba43090520af924688d823648485ba91042bf49a82b60a392ba25b89f21d78a3a2c992a50a3c0fa0ad926a01691ce02b8a76299a45a430924641480124b6828e46394461b7909a2ce92da02b8a8229d92ca2f88bbe2c59f2e067867a484428f91692461a79d8e4b240fb0ad805a47380fa4ae8a22265828e41481764c18e666f5428f067893903ec0ae01691ce0ad9146131926a006858241480fa1d78a3a4518a8a29d8a660068236484a44202e85b2312909a0af918e0a39ba9160e49639992124b6930653c918d131c0be031959e41442b702b82b64ae8ff201691ce08c823a41492121afa1067ed89369128a8a2998c4a4a9918e3fc930a3ad814615c9c150adcff249a881287ca46243d924668e92a62e6878a21e897e1db882a8bf8e6e16041bf07ca241016c2b623792ba32d80ae1d7926a01681de08c8ff228e92a622e895e26e405b0ad92ca32d88de4ae80ae27d926a2049daa4b68b8a2998a822e88a8a01685d62858022414a10606f86da83584c63fc893625da44a96492a63b99b7e9438a4217885ea79f48df01682b624382b60168a0a1758a822a28cd236788dd243ccea237c19e41447db05d8fe50b1c01a29d82c629985ba0708b3a09e877241f909e41aa5262b146833b9a59110ac42a1b6a08d10ae0b223742b710a82b639fa3d23a18e7e10a82b601680ae3b3890e25c8a822998d3a2e882320778fca3ea868205b8cb62e287da26e8fa21b59ab5243c0ae3b3888e25c8e8639f842a0ad81de0168baa08c8d3a3f286ce32d8b8a204a32a26e8ee22439ab63a493893b3ce7e3ac82b53a1ce7e0ad8e863acc0864984e8739f80ae0ad842a8f481de25c8baa08c8cb63f28b8a6b589b939fc2b60678059381ce062c38b1a4244e0748f8b1241f442b0ad805a) (ReplayFast.packedGroup 6 0x39c85fe0a3835e207960d0abc39230a8bb621d8d96661878a33d8cb22688cee1538ade4c1952e03197ae124a55a2cf960e4df811a0ab8771031c6a20318d090e4ccf632c8a0630a828a2ed88ae33b99d62e2839229098de1ad93063a0953e2fb97be1a89f39290ccb218e8a423d6a05e33fa1421a497be1bd953d0e4cbb622b99d62e28cf632c8a0630a828a2f097be12486f61b1953e3a098de18e86920778a427878f5a3028e1e7ca97167f383913a0cbb622b941a1bd953e05999d62808c2a666897e5c58e123a28f6e95685e204f8d8a58685669734cf72818c2a0a28bb622b88763a0941a61696066378ade33d8bc25ef849286886ba54f869e71f971533dcbb622b8c2a21d8e8261699d62808c7a32c8cf63df9b7e38497153a0ccb22ef8d9661199865028c7a1e2897e84889b28924d972ef8cb22808b8a56196b9161c692161428f25f80760a34adf30a9571268ca6a8cf8ba907bd3b61ce81ed0a2c9862b7828a2ea479332b85d622ca1f2282a46a80181e284181fe0dd8366268879262197e63659741268c8525f88d965cf47931678982006863a32d8ef21e4924a4df99ad1e4cb0e2688c9a1e49719268c78a2858b0e1678c9a3ce9b7e55d8b5e26884165a54caf22c8e820068cae073c1ce8be4caf91a98e263499066428cae2f18f293a0c8b2006a1f2492a2fa62e4e7f099825a1364e7b6d79cda0c19f0d324c98e06ea17930dcc363244bdb2f69e8d39bc5ba8a24e6b029899a86e9bd295b4bdb2f69ed10a6c3ca363829938ac03e2b998d5386cf0212044439118e1a1109e19386e34a0e39c95218c7621d98862006482b27e88292d5ce6a5c396f222496d90dccb560dc43930e485fd381d6a61a494890e4de220e49f3d2c9d43a2c99bf5371ca5e0e0442b2048429157c6ce1574a538d996ce057461f1848a521874dc35848b8a5904d9b15d9e59353de927308d4e13a9eda0fc9c1d353de9273084ce79a4d0734f8a3d2b2c8622198bba02f8aca3414d2318ea55132bc0da44287fa4ed4c632c88681310e2166d88c212fdccc6189446f11b84665664beb27f8cb21698c6a859a5112f6c4ce74249bb26e95ee5a44bab1dfa4652bac07a3718ae92e7c3920ef8d4e0884b874ca87da4d34b7f6a28ca12dbc40257190612d4ddb60f79d592cedede79e85ee76d4b2772f84d272a4ac722694fe29049bf2b79f2115cc57226f4abb16ba2e12acc59e0519c152aacd367d443c379c9dde0f08aa923bcabe2ae88ed1abc17e1ab4aab0de9d8929fe4c25204a776baa27d275c8ae8eb49bf1289e5511fc3da11f49bb16995ee4ca49470b98299248c31a90448e70c7a059238c33a816429b2b98299121c48608e800112ac3ce12a48df250892604581d1233c03a02048cb20f83f63758d820334283818828223b48a725aa251221c8c68b3482b258a0e5182ccb27d64403100860a8ff9c25182c4028ff84e26fc460718286051fed1221fe913e0069146282a462229912e061911d1fed1361fe9116006823a08d8fa22db900d1fed13600687fa403882a22aa42e08c8fa120ad11e1fe900e44d91221d782323e88a3a1f3912d1fec01a03a80da08944ef25484ed1fdc6f24e5453b4c38369092c9fe14e403700d8249157c17e157475b2aa87591f6c57651947cf27c88cd088c39208847bf0ca9a8d027c19202745a33108019153df92006441f107a04a29ba3f90acc54e0ac447316884711baca0248e453b2598e29130c97a2e144bb260a26510ac9fa8bf43472599b790bac9fe55d42df0248c61027c09e0d142d316c8745092cab23708249088c3be02d8b51067c19e0889c860b99ced088c2da0b39e29067dd6274882fa712419706781962df82de0ba9c89067c19e4e482f20c09d25067dc46710830a71341970b382da0b440fb2ab9fa102bca62865405b1af80ea1e9402319d94b9006c222016802200680fa02b870e08c88e63f240af008801a3ac80f9016c02201680fa02b94ae91080ba88d81964a5926242292362808b1a530419701694ae03e802291080ba88d91ea15987be3868eea3b58e06326405b0068196088805a0678d39016c222065801a03e805a02b8d3646f842a46f91c6223897227d8a363ba8ed61309b7a4554223006800e03e41970168196088801a46f919e5b389b9065c05a065442b08c8fb1088c05a00891be065c01a1d78a8a29982322ea8fb228e9b0a17a4023067801b03e822201681963ec898200891be00681e2282842a46785a612ea232918915646d8c7239da33512ec05a065801a0088a7e46f442b006805a008819646f8a0a0788a2e23289d5065c222008801a03e842a3f584ba841a0f2460893631c858a91292962f6801a12e86be2a294e2273819512ec42a008801a03e82223f5898248085a612e918231c853a4a581468cd453b28389223318da24d892c112ed306006442b006930608880fa02b842a24d8a0a2e7a44a33194e204f84ba1ba853a3fea49a3f446eb465a49a45e453b)) (q (ReplayFast.packedGroup 6 0x7b891e05a8f6e3d98d8a3a38b6206b87b27f8416b01c8cee043816a67e41ef01c8cee0439a3e51099fa12e8f3a6df816b93a973d043cc2a0438cee15389a223d410f281807204399f630a828a261816a0a0963e0e4973905acbb622b80720439a1230a99be1e28cb20a38876125816a31e87d621485ae55680c65f795728b7416b125807230a810e66f943e25f8bb622b9a121e299f62048cb228689a233b854e21da1222ee8bd25f7918a556816605a990258186921f586961b185f505ac072281810e30a89a233b854e462955a125828a2b7a55a1ae973a6ee87d5043c07230a89a233b854e2ed88ae2618a3231a81ee0d78a02043999625e87de505859e8c498da02181ce54e410f30a807207b810e25e89821f793ed043cc2a2618cee15389a201c81ee0d78a021258c6a043891a1e2816a1f5a4f616b93ee167a31284298b105ac576550a37e62c869e0739511043cc2a2618bb633b854e268807207b835e2048a021258c6a32c8a1a0a3887628c870e8488bba2f28bd22f3810e8dfa2e61948f363ce8e0e8179b7e3368b961d185ba16b87d680e84a613b816a12f825622f83ba29544ef4ed92f9043c49616785761f5a4f64dc86c68b6810e562435f660897a0d7859e15d940693d87d50d7c4968df86524ed952a1a786921f5955663241ef31a807230a8bb622b887607b960a66099d21c5897a1e284c23d1a01284f87ba01d876a28e940507bcc2a2ed88ae01c8c6a32c8a020d781ee665897a2c68dba193971107bc35e30a898628180720a0828a07b96e60e4c64e2e6a5a507bc35e2808c2a2618bb628188ae33b807207b828231a8cb20a388762318a2225e878a1308b1a8df9d0e3d18dba1948bd2804864e84f87ba01a876a91987760e4849259943931d1877213b8b021508c350d7cc2a33b854e268807207b8a3257c897a8df86524ed82b7021946107bc59e16685764c68cde1f540732ed88ae21d8c2a07b8cb201c8c6a0ad835e0e4859a1618a023658cda5798f6625e8b0e3d3458731a871657f8bbe310439330a8986281835e0a082b607b80720a3828a2ed88ae21da3660e487161749eba2ef874257f811a1fb439332c8a023658cda3d98ed6332808a579435f0ad81ee01c8c6a32c8c2a281828e0a28bb622b88768d98cee125835e16185ba1ce85ae0e48a023658cda3d98ed633284ba4f8439331a8cb217f898212e9d0e3cd8bc22efa05e5e79836559a03a547435f0ad81ee01c8bb622b88762618c2a16785760d78b0e0e4a25617fa4f6606435f31a8cb23108bbe0d78a023368f663b58c9625e8393607a4f64f8435f17fa4f660d42b707b807231a8cb230a828e2ed88ae2618b8a0e487920ad8576606835e60d42b72ed88ae07b80722e382b62c38f711e4c49693d85ae17f89821679d0e3008bfa77d45ff31a93fa4f7835f25e8b0e0d743932e28c6a1c582b616695fe578897a0d7cf4e0b142b72e28b8e32c8c9a3cda05e88396f107bccee0e481ee0ad8c2a281828e0a28bb622b8cee261811e0d7a4f616b8586167940e4fd941e2c38f2a7e08bc64de86c62ae8cc23cc435f2ed811a0d745873bfa1ae2ad87762f8435f30a898628182828d98bb633b828a0a382b607b811e22b887655b87ee1e6961257e961e2048b0e1e28cca7ae8d223a6873a32b88467ca821251a41ef0ad8c2a281828e0a28bb622b8cee26188c6288835e0a085fe07b858604883926d0879107bccee0ad835e17f8c2a2618a060a0828e268828a1538bb622ba3661d085ca07b8c920e487ee57e961e94995ba51a897a2c3878a285816e2ca47ef2c49e366e082f673d479317f961257ea52612c8a02971458717f85863bf45ff166857656e45872ad877650b8be2017819637095ba15da1ad0d7c2b630a8a060a389a20a28cee1538bb622b84960d7858623d940e4fd939a2e28b0e15d9eb9161c9821678efe2ad87762f8a1ae2e299da612998a2858c7205a8b0e1e28b7d0d7ccee0d783932e38b8a5c1435f8d9873a16e85660ad8c2a281828e0a28bb622b887633b835e61298324e6985e2048b0e1e28cca1e49f2a3a6938a532435f16e85660ad8c2a281828e0a28bb622b8cee31c835e50393f65078a0225e8b0e1e28f2a285a3126b69abe2f193ba1938ca24dea1a2421435f0ad8cee28c87927ee8f3a6df8b5e43197050adcade30a89862818cee0a2828e0ad849633b8c2a281828e268828a15388c6288937e5d0809204b83520a986150add9fe2e299c659182822c59cf609b97410a3ca062619fce23b8ba901ccc2a2688a060a28cee1538bb622ba366261807207b828e66699d654f8a022e282ae61685b255ba4f60a081221fb961a2c594790abccb288ea0290a3cbb630a8cb221d8bbe36599861e2828e6118c7a0ada1223df89a66df8e125c0428f337807332c8bb621d8c2a33d83923659986502878a0ab98ce18e807254b86f680d97ae02f868e34240731e28bbe059869207780721618c765eb8f7e3e080be1b18e16) (ReplayFast.packedGroup 6 0x23e814a21289be7c6414b8d9a1b61de814a7bb92ee4bc876e4ba414b86da366242814a9309f19052e3660529f21242d52a53480da540952e1be8b0e169a54d23ec8ee003822e23e93d523bc90a23b94f5242c8ee64c80866594907003822e23ee1b68d9877a7bb93f2502876e50a48ef86d881f8d9877a23b9eee003881d23be1b68d9877a7bb992264e876e65648bf2808ce521cc84e219c866786875601c80ba86d8a0a5af8a3e1fa9f0e2d095de02182060c382fa0b99b5e7368c2e75648672829bbd213cbae213485f8d0a099213c7f67c6484b5548b8a54947f71fd972e2e296f9211cb8e2e699f9210cc6a32c8db9207da6a53a47f72e38b9a67b47ef0b89c511a6c69a89f47df2e38b9a50146eb1baa16e23e47bb73484ce79b479b2e38b9a64d4793647876e64d47772208d9517fc90617f8f591d6c73a1cf9ded168c01a03a85a108aca2e1d88766006a52203a887234782290edc3b63cd471f15f8d5e36846d331c857e1b4471722094d51b4c9fe34445131b485110eec6ce0ee41f333181f11b2c02e1d645fb26685f90e1c9fe0e142470668245144c6f614443e302d83e11aec96a3bc41db05181d91a5cc6619cc81219c468b8a387e119cc87a4cc46272f486728fc461b219801913bcb8a13b45ff817a1c917dc01a4b845f345287fa00945d3293984e000458703a959d160c17a02381d10edce0e38783b5152c7ce62d41f31bc81f2189450f2f7801a2a5450b7959d421429e910edc50e0ed85f113dc4a23b6a3be37e890a24194b513bc89a30944bf2f78edd093e08209344bb3098f163c68e926df8f4221244a726680a63da446f226889266943bb16c9a4d0e4c9da27786190d7c1de32e86922b242835c985765a14257115846d07bc4e68b9412321c8019043c0ba2bc40db048992e04399ea0a0812264b8256548810e67a80da677983a31e89f608e835e4ff412307b952204898c203699de841983a1f699e50d7e15a194817604399ea04898c232e80da677925a49583924aca2ba0d78f7507bc122630810e67a869203699de67981bf8089b3a34c412306f810e0368122548930692586be4c2908d048c122679810e67a81ee1ada55a16c86ae58085e22cf859a5e886a21c59ea507bc0da67799e625c810e67aa58e60e4123036812267741bf64b8256548810e67aa1a207b97a1048c2324ff410f06f810e548825664b812263099e61b08c5267883ba1d19e9e125859a58043bb0439522095992e7c880ba1d0960212f9e1506fc64e5bd412367980da67789f60439522095992e08c93fe678a31a55d983a3db86ae83281bd043c10e4ff99e604898c203699de85686fe0ee410f04380da67799e604898c284183bb1f6983906fe10265e41230488e664ff41231bc810e83589521fd87a5043c0da677823a64b40db04880da67999e234d992e043952200482c64ff98c2169863222ca1f255e99ca65e83ba5e841230439522496925667a812264b804684188364ff983a58198c1048c70e34f80db67896ce4ff80da64b99e626085a604899ea32c828260ea1b619b95f665e412367980da64b810e54885826309b1e0379839036d6ce4ff99e2043952233a99ea0368a4a28f99e624d8992274a0f265ea0b26308b0e69c9839036c10e54881225e880da039a3b9048c10e5488cea67a96ce4ff84a606fa3ba04898c1129d9e2043952233a99ea2f083b21c784a663093061af983a1a69f45129c10e54899e233a99ea2f083b21c796ce4ff868e7d181231b2960660e410f095992e04893fe2658a1e67899e604399ea2aa8d3627389ea292a1b67ff887622b997a60e99ca05b84a63c78f665bd8b8e31b8caa34a98c1129d97a1e299e631c99e22c3897a3b58e723b1a14e844a13e6b39602159806a3218496152410f67899e604893fe2658a1e32c8c6a87c909665e887622b8b0e04399c9048d9e6129960212ea1b665e80762c68a0a2cf84ee28f81226e144ef12ea1b665e84a65808b1a6788b3e79084bf11a96f512ec4a6580825664b8d3667a99e66788c6a26085aa2c48ca63ce9b7e2d796f5129c25664b80ba125a1f267899e665e8b0e26084a634d99ea32c8c6a1d1865213d858a60e86c61ad97a263081de38896f5129d9e6314859e7b443bb2228e550e4d25a495896e25d997a4ac93fd0d7cefa65e42c71bc8cc60788a2e2829fb61318226250885d0a0c2820b197a10a0c6f60a042c707b8283548825704499e507bc1ee2f099e107bc25607b99dd095d25a495825639493fd095c8b2672a1f265e878a0b18f863a78cb225f828221d82550b1ccb28108cfe60e86523b2425742582564ff85a667941ef32c925a49589f608e93fe05d81ee4aca2ba33f997a672868a3e24283210884e26c80be8929fda0639839095e19a67941ef194866256498c106bcb9a2e3871667d416b2c28605043c2c62ef878a478407333b854e30a89a223d807233b810e67e8a0268f8bb622b9a1630a99c225e8876510859e3a2813e)))) (q (q (q (ReplayFast.packedGroup 6 0x17e8b3d074c92e25381d12dfcc6a3f1a1cd2d8c9f23784b1327c89ee03646bb01395290d9d8fa5368086631429f32d86b9050c366050829d1aec63a1ae45178ea85152c0cb0216b85ba4e34b034c585b256b4ad30b28ad11fbcb122c094321fb4b4b259a1992cacc6a8ce4b132c09b060b39b152c0db3650c9c9513ec4fa5174aff01396092bcc04e5014adf31a8cb294ba51110ee0f210e81cd048c01a03b81212b4cb1a369412329981212b2c99a2cf475b1d69ea1281d8023b84a032f0a215187c8928ba451f2fe9e3113bc51e187445f3bb845e3c884ed244c6f214dc4c6280853523ec88258b42731678271207c5ba23e44e321c89110aac4e2207416b0c38169064c1920aa461b04680fe18686c913dc62a13d428b28182890f0c3b20f042ef0bb8e292afe42e39a40f718a8f1103cc0f600680f12aec49604249e308da41926bc0ee1f849ab26b89aa2784aaf116846a5654aab099826207c91992a7c6fe85644af31c84ad2a5e0ce4cf4a7f5af89363aa81067f6498727f898509cc98227f8271295c8ae7d34273051827236181d926fc9be50f4a4b2e38b9a54a4a4381084566ba4a3f02180d9288ca5e52f4a1b04798f125ac96a0418225285c4c61bc81f2280da821e949eb2e28b8e52081125c049df558934d269c9a650f49db5739491274d2fa273c11250f48bf2e288bd1bbc6ee2fd49bf08b955926cc0ee22b8951269d2fa0219405264cf5a692455332c8c6a154a135261ca02036460b259860925aca0a7ed89362894957282a1c6289495321b886a24b89ca28949437d59cea0e69dbd242cbb61de486727f89663d7484325988410dcc03a0dc453f2198909052c53e05249138de99b267b887a683413704d829d242def26d387b27b849078f3963121ce3e221c461b1d88766186415f007815d23ec04a06d85b20709be111fc47e71e9b260c19e0d143ca5e0df44ab0f38d8e12a413b04ea12d048ca8a1d9850e04848cf7659e9a0e69cad219c8667b987b66d248671ea87ae6d4484f6be9b560e69b19134c81e72784d26fb481f13384ea70047bf1ef9ef5201dda2730839a7b547f390782b91f2db9a0e69bad1efdda60e69cc91e0d57e03646cb55a9fd9150c7b223344870e99f0111fc47e6be830e733447f0be82f66d4433310687bd048c76204842f31e78c5e7c5416b1ec81690b0c79e1eb9fbe7ba429b1208df235aa40500dcbae00d4223307829905ac02e2a880b3233984e902403700d811602c414b150895502cc03602c83327869f1a0469efe3069a527c3814a02a827e2429609052e0627bb88226bd40b378680366ab9ab2736814a0b282f20be82ce7a89f0e756804a6918912149853e0b080b206e9425052df1a7869cda0e98036052811a12c9efe02a8c1a5b988925bf403700d822205a83330b2827505ac3320969b5e7c6816a04787fe1d78ada26288064df416b04781027bf9bce00e8169088c0366d7814a78682220b2830e8169f0d088de1a6d79f1a0888d168289f0e3058a9e11f879e1219ff61ff448778681066f384867c78e621099ede1d3872223e448790283da3c18e4635b8df6000823a120447f7c69f0e7868c1681894222e6998105ae06205a9eee00b9bfe1b242237869b5e7c6a0a27c38c1611f9efe08887fe2b6898a7eb96fe21f971111fdf1a7c38a9e7868c16121879e0419bce3238b9e7569db61089f1e9028f0211f44877869f1a7c38c1681894225b94223818816a7bb88225b540fb00f8e3612a40376d79f1a0529cda00d9e1a088802a0e982f603e8dbe35b879e2ab84867bf8c1a000823a1f2448700a83a60bd80fa36f8d6e1e78485088db5e00d8221121c8ce1e042df06a8001088c14a7369e1a0bd9f1a0e980fa36f8d6e36d8dee0b78db2815848676d82221e0c1066f3448778683a60bd80fa36d8dee36f8d6e2ab802a05281066f3803a01e823a1f2847630083b23989f1d0b7de1a7c69efe306816a12140377369b5e7c69aae6ac80360e69db60b782ca39e82d60bf9d5a7a88af60fe87be0dd86160ae852651242df7c69cda00d839a76d9b5e0b787821e7839a76d84067c7802a0409bce00e808235c8ea62e687f10b7c7821019f1e0989f1a21d8bfe05a88622079eee1df877a297837e57c82de4df481f05a9f1e7c68bfe208998100dc0361e0c11e7bf40377369b5e00d9eee1e082ca39e82d62afa09675647836d7802a03e8dbe35b87822b49f211e0db5e1df879e020803a0409bcd00ddcda2ab9b5e1eb88221b280361e082ca39e82d60bf8f0e7569ea22d28af67c7840e6978526373a30d05ac7b61eb9f0e7ef9eed052c14a6ab9ab22138a0a5b3a1f25af92fe28f893604781067f68bae78688662079f1a1c889067b7816a3458a7d246cb8a520490b2089eed23ec0062eb879a7c648ef3318afd13cc4f24ba4553154a541052c14a078884e5af8eaa24d810608748738ec999222599cd212c04e68c44f313c93f113ec4fa081414b05296ce213414b21c88ee) (ReplayFast.packedGroup 6 0x96497110afc06289a933a22693490a0c7d60a0967e01d967a018895e8ca8ee281780620afa21628096822ee89ae5924217085834e59c835e0a083250d7c6921a3947291a96490c9c2160d396720c9a1c90d3c35e0d38cb231e806225789ee0da8f7621f969d0dac69e52aa46a51d435f018895e27b835e28d8ee28179b2a5ab435f01d806227b88ba284887643a90ee5b996ae5c49b2a1e38f7e0d794922ae8cbd0d7ccba31e816e077855a0d7428331a9691085c36a59c90ae42a807659e821651c92b20a79329085d67232e806225789ee22e8a120a09a6607783ee28da55e3b8891e3648ed226d82162038f625a043ef42a83ed0dac076018895e27b8c7a0d390b25a68cb20da94761a782323dd932e0fbc8762af436b0d38c7a018895e27ba46a52a8f76226969d0d3db2a0c9cf7e6df82e901dc32601889ee01da1023b8a05e0d396923cfa03a59aa46a525434f0188a3233c807634e832627ba1023b8a05e84194960a38f2616c875259a432701889ee01da1023ba8ed631a81510a3e34e01842834818061080c53a59a407701d9739072c23201840770188a321c3804e5bf4063018834e3dc896225e897e04282824d340630d380620018f7201d8a0a080865201c810a25a81ca0a389da0218b0e5c195b69269b8e5a74203080828e0d380620018a0a07881fe04f807601c88b204283265d097025ce87765c543270d38f7201d8e2e5c181865cf428f0d38f7252594820a38186524420308081ca021834e3dc80765c189da2c38b7d072c34e01880063dc879e01d974201c89da5c08bae1de810a2258b8a1dd876e2959715018c1ca018870e0d3893a30c41cb191834e0188a0a07281fe0789495072c062525813e0d38f720728cb201d83260da867616888b20fba1d6858a07a042895a7d643ef432862643443270d380760c940f34bd80f2089432722c80e6006895628686c9072c06201d9741018c07607285a60c983ee5ad822e07a834e0a38076282949a4c181fe01896950fbc326072834e0a38076282822e1be949a3db81e23ae866a07f432707285a60d3828e2fa871a96f41cb0d3828e27f8966154870e01d834e24e935101dc34e01d8006072801227783260fb8f720a381120619481072c01228282c60789b1e07f89ba04f84c2072973a43c8f7222c8bae00697025c5a1d62228b8a7bd44c30a3a11e8f19b6a59c840b3d986f909cc29e51d40770d380122828cee34d840a0428f7231492e64cb96b209c859e01d8bf220984b10d3d73213090e2439956a7ed86520d3934622f97366c7a0d6845968a00180de5aa434f43890e60d392b289e88f65be96e202f80ea042970e19c8e962c88829130c4c2523434f0d3948d130c0865be403307780310eeca9a34e434f5be80865cc428f042828e22c801a3dc879e268a1610a3c10a3dc879e28c80722eb89da0a380062c389ea1919f010a0c15a3dc879e3a2410b0ee834e5c983ba042971e28281e207f90de436818a1948f720a0972a32c8c6a25ea48a3e08ed684d43bb042971e0a0972a32c90de43680063dc972625e83ba5228836011a1065a993425a1868616295f65c843bb04289150a0c10a5c782820018cea24594890a0c3ba5a982825229b1e5c980de5a143bb042971e0b1834f52282830449725042c10a0d38005042c10a0a0948a04dc6be836a106078a1a213b410b0a0948a5a983ba6c7957a5a1965e19f834e001a0d61b6810a04d80ba36697250d3c34e08e93410eec34e4d0926e5ca834e4d08282522a10658196850d3c282522a27a02f90de43692b203a96de0368b121a597090a0d726036834e5a1828231c9af25c8434f31480da0d384c225c83ba5a9863a2b197210eec0da1948a9a23f8bae55f9a8242e434f00389f61308c5208c93421a896a6077863a1f6834e5a1849e0ee46a303686c255f8bae7cf44c35ca820200384c21a78e061a8968659784925379401130c00e5ca8972130a58e5a144c35ca82324d08c6a25c8a321ab84c22c48b561f0491728f9725130c5b213047c36b89729130d72643790da05c80da5b784c212c896e39b44c32e790da43781725b78b1a25e80da071806a937971e224a3463ba8ed639c87c224584c12e7d0da43781725b780da25be2865228086224896e43790da2e784b239b814e2c48a363ba8ed603897225a1828231ca10d2e7c96e2c48cd5113c44e2e78bc92fecd160e383aa7754bd304b80052f3cde62f39d060e79c6d2f3c3960eb9dd5147c51e78a9e362ff9e39147c51e3048c06791451f1479e2d2f2df663038c1a7df4b9f3028c1e7db4b970e79b912bcc37604b48fb2b0a02d218c6ae528468b2bc943d137c25a8cf84dd17dc88223e8bbe3c58c21139c0ee17d43c377897d663e863a0f044cb1a2801a22a88610aac35a0aa84e61329be5260c9ee07648bf26088bd1d2c6ce1d248bf167a37d229c14622945ff22f85fe2b1454b63b854a633485f166856e531437b2178379253dcfe7b082fe6e145fb)) (q (ReplayFast.packedGroup 6 0x4cb806225c8d323dba0ca964933905bc08a01b805a04d810a0da934e022806e0168136042932e3e7835e01887da34c932a3db8ebe832861e4cd413728a8a0e23181ea8c29ac21b0815623b8c82073410b01b806208c900625d805a0d7808a27d947655d8f6e832a2be0428c8a04d94823afa5925214137018947e2249481042c06208c947651c87da0fb405b0168e26018406f016806201b8006841813604296965ad87da5d0410b042a106078a3f61b68d2e42aa3a64288aba0f1410b078805a0069ce643f406f022806208e806d022c06227d810a257808a001823a08d864605b81de08092de6c7932a083813e4ce822a4cb98060f589ca21f8a9508ac0621bc84c61e98bba02f80ea4cf8a06964420f15a806208d823a4b7895e13da3be4cb849e2854203077808a001806227d810a08082362579482083813e49f84a62c88682521420f018823627d820240090069624203266806208e823605b81763999b1e08a8e3a22d92b204f856642c84f642a41df0428062022800608e823605b8a32077947e4cda27a39980ea0a39699077c10a018808a001823a1f3933a04280621f3808a001823a08d816e0188a32520a27a39980ea0a3969d05bc05a01890fe43e935252692b25c187ce5bb408b022816e01690fa43f8062042895e5c187ce5bba58a129813e5c68c6249f416f022810a05b855e1b381de2a6842223f41df1ab85b201881de32d93ca04f8d61077c0625ac96ae5a6889e1908e02726416f022810a018895e27d820205b81de00c969e083a32a5ab420f3ba8ed60d196b1077c8ba01889f628496720ba83d632d81de3d68f6e3b48eba31f881a59f416f080806217581ea083827205b90ae59f87d665c889a12f967905bc16e0924273018895e43d97025ce87ce8ca93aa5ba424b018895e22e8a1215d851a31c8f363d28ea20928ec283287a20d342034e9806251c827251d82025209b1252442734e9947201887da525408b042805a018808a4d4974208c8146526905e0ab408b314810a022930a09c845e099815e13742730428f9e3ad8ab243d408b018895e22e89f6284a1060fb82724b7808a4cb8d320f58cb60778f5a3db8ed23ae8c7e2069339022e106018a55a0da934a12c808a6bba32909ce106018895e08c8fda09c8b229568f3a3b9832602284b1117c10a018845e4ca82320a794722449671117c06227d8d2e0fb857631c81da4d29af211744bf9659c99117d0ce34b83690fbe35e018436b018933a08c94810d7d31e01842af84196950a0c06e0a0420f099826242c8cc618842031b0853652541cf12f893d072e066935406f0788a0e31181fe3e78f9a746405b072806201b8232525805a04281ce16794828c2815631a900225d8ea2866887e2248bba52184ca51f41cf018806e08c949631a94761679369072c05a042820e001806e2838cf2078a0b2801a46a07f85a286181ce42c960642a406f01b933a080806e0ab932e1a481ca01842af01b82ae4ca820e001805a042a30a956815612c8f9a01885964d3897231a8ea2866887e2248bba4cf84ca4cd42af01889f201b82020ab8b8a4d241cb06f934d01bc05a042820e0018cde01b820e001805a04294ae33781ca699816e31e820e001805a04294ae337815a39b84b26f4a3a642c856e14542bf34082834009bd1083c06208e8236080c05a04281ca3e78f9a85892dd072c05a0428a3a1d781ca40088f5072c05a340810901bd0aa42b88f5016c062016800608081ca01b930608e890e4ca41cb083806f01b81ca525421710f872696f420f08081ea82386524309306016800632c890e89e80ea018964a5a0885a59f42030188a32080820e085a27a0a090f243d92b203a828f2d583d50a0c20201680069248f7e6df86f9085c05a001820201b80622578a46525420f01680060808662018863210f93cd080d6b2072c05a001806201dc95e27b855101bc05a0018236018405b080807601681ca4cd405b01d820201889ee016813e39b84b25ba859a31a8de25b5889a5b9405b08080765b996ea080806e0168076018883208384b29569699080c05a1ab806e01882320858c6a01b805a01889ee235820e4cb86b607b8d5a080810e12c85962b7824a3a888224ce41ef32c895e27b8f7e3e08b226df8ed637f81ee338420f31a895e32e81de1a4820e3df8f823858b223b58dfe94481ee8bc41cb072806d085c28e01bc076016a10651f86ae4b7806e016a106018895e085949284180622f0a14251da55a52084b2117a329085ccb2016a10601d947e1ab92de0fb891a229405b085828231e82be3b8a05e0d7a03a1a6a2162ee805a0da8bbe0fbd49291a96650dad48691a9659016c05a1f880ee51b435f0af8ee2817828201d835e80e947d0d7e46a1a696510afc0620af823289a821625783268ca888e520805a5bc432701894925bf805a0c9406f01b8f7d0afc0760af834f0d3806289a895e8ca888e5b588d612996f10d3c06225788d65b984a65bf8327) (ReplayFast.packedGroup 6 0x96288022c281fa07d87860798dc66b08d3906fc2ca09d81b32eb8171065c2ca09d87460b28bae05c88a22978a6e2cd819610682ba1ad816d05fdcd674083aa724413b00681ba04e416f2bc800504dc17204d8005014c01a0148025057c01a4ed40f703d8d3a1b384960b440f702ea45103bcbde34e40bf1ae9559007c63e07a9901005c16e005920e05b801602f8fb603d8a3209682668cf8232408815e00740bf05b801603d8a8e29a80be313a15a194a57647d80ee485815f6c78aaa1f6915903bc1ee87340bf05b80160039021008c9f625c8551007cd428c3401703d89f605f864603b8016470822a4428022118823640681b219987323938e5a2c8a0ca84091a208e8fae38e813e056927e46c401703d823605b80f605f80ee1918a320988266005904644e81f20578d4607386764c1800629087d5005c0ee07a8646098801e099801602f81f22fd900a19486e611880064058b8e15a958102fc0f608e816e03b864627d8a32007801635181be4158ff617ca27a161846202f928a2238bc60018b8e12e41bf03d80ee19189f6073802240293068039101008c46219d9aea00840ef03d817e03b823a3eb8cfa07740ef03d80ee07a81be08da1a241540ef05b80f628c81ea06f8d4608da1a219189f6007801603b86de803901503bd04607a81be2a1825a29a80ee0018ba61238b8e3ff826e74141cf2a3825a29a8266159858e1648bda2c98c5a23a8a3a3fa41bf09882661bb417f05f80f608e81be073957a09280de083424b44087d63e9817689ea2ba02f91721c59169083c20e55e91424b1856a32d863227d84621cc9c2e39341bf03d863227d81be037a00e4b541bf05f80f608e820e0928ff606f8fe9092c17e05d816e03d8a32351823a08385d62a18a7a1c286f68cf8be609282620979dda75c83e67e7424b09281be1bd9141092c01e00591921bd85f1083c652195865a198820e8568ff5083c1ce3e98706440417f09c80f6083824a09782660a086521959012322817e158428303d904628c816e352864603d825a099a33e4138bda1f6847240485b63ff424b03d824a09c905606f904d09cc23603d424b1978662415422b16491c9083c23a3e441df08d901906cd1d20739151057c26209992ce07c91c103dc26209980f606c815e077903e07c81ce46e917e03792b5077c1124ad41cf322825e09986fe0638561057c0f6004a33e0578a6a30a8ba906cc16e47f826209681ce408820206c8bd1073c16e07391e503dc16e03d81220778202083415f2a38a6a057420f408800e48340f707780f6083822a05b824a09c894a3e4427322f904d092c22e077824a42581123fa424b047812108ac01e8698a5205b8d3d083c1de048820e080c1e256f8936080420f415816e48581124b54203047a07903dc16e09882661948612080921647480f619791923b29055080c2620998652184816e080919a1a1868e1a4915a44486f640842030988266194861219d867a19b8662442901a1bd9151077c16e47f92be080816e07791fd080c67a19b866240f917e4c191b9077d25e6cf92b5057cc5a0578e7d073c08648341b32a18a6a2e841870aa84d105cc12e00140ef098825e03b416f001826209981b21938a860968a6a048816e05c8186727839a2e985dd05bc01a09882661848a8e2a1825a007825e29a816e124910a073874235382b2454850614241cf098825e2d49edd06cc122001873e19381b1048c0062a182620968a6a04841b3001826209682667369e7a76d8442133838a1cd875905bc2620998612001825a0979e6a7629d3272783de05b826e442848a41c418705c800618d8262099861209685ee35387427b741730018636098825a0999d8a71684ce76587422ce416f09682668c940ef8f980ee10d41371cf8bcd048cbb204b410b05c801b0428122006875e28ea44a91889368ae8135042c186048a46205b8109061c006048875e28ea44a26281863f08fca187a5b23b94187048a44a24d80060618ee66df8232006a2ba93a9031061c122912898a24d801a08c81868ae902d061c1229128936006861e8ae903105bc12291289362838a822a2843a8358cd23674123006816e4bf8a662a08bb200181861c3801a1d98a921d89b0a34f81221fe84568f6864a784418706181b247b418705b81b2916818506cca662a08ba205b8a8a3129b0a7e68d36153418748491fa4778186482416f6c28a822a48a662e9816e34e81220df80062a28c4a00687661d8a3da0a19c6905bca8a29985e904dc10a04d800e06c41379099051042d2ba3ac9041022c08a1ca872e7a6408b784872677e406f0eb9c95018cbfa3459d860e79e4d016c2120f8403315a84a218a83460ed871d001c08a016800633794ae01b9bd201889f642c803242a406f01682be0224007022805a066806200182360a0405b018806e01689e2001405b01b805a022806204d810a4cb816e3228b8505bc06e022805a04d810a05b933e4d3808a01b805a04d810a))) (q (q (ReplayFast.packedGroup 6 0x11c01a0114027006802501cc056001807287c877a007807e02680a650399fe2c38bae2e3808e67688ae4bf80ae12580c287f9f727c59f5e79287ae0e89b8a6949d01030c0067e0a06607740af67f80062cf961216a846a7ae874278d408f02680a667f8072036801e0018b8e2eb808e54c8a1e01f8b0e015940e22ea1f21e280c210597b261286c60438b3e3149f81029c07e01c809a00780da01580062e3898632c80a62299409029ccb231aa52e054409b007807e026876e0018b9201ca1f21de80062eb864e7ba409b007807e22580062e4808e01c809a68b954a2eb8cb20299a0a22b864e7bd40a722580062e485f61e2820a0318b1661a97ca58a85ae95c409b007807e023807228c809a021954d026cb0e22580062e4808e01c8a3231a808632c8c4217d8bba2f0953626c94a501fc08e87c807228c807e66a80da021950901fc01e87c8056001809a4f7998a2e3807d026c01e023a1f201580062e4809a4ba807e546409b28c8086001801e2e4a1f201593f2671807f32c88a5007c08e87c8a32007951266f8086660401f01f807287c877a28280a667d887a68980062eb809a2e6801e39d8429029c07e023a1f201c8a3201580063fb80a622e898603d887a67e940654a8c6a05980ae2d3899103dc00628c807202380a601f805626180f667e940631a81d903dc81220a876e2e6a1e5029c0a6036408f25a86be080a00691aa10687c80720158bae048816e18682760a1930a296963501fc08e01f80af1938005029c08655186ea557408f87c8a3266599be66088b2021951101fc07287c877a015808e01f88ae6819a1658594166749a121db80ba02b9e9501fc08e01ca1f21de8056001a07a24d8bae026807e8aea1a62149a06505813e12b407f001807287c877a2eb809a28c805626980a612580ba1d1865201f80da67e886602bc1a6182407f0218b9a551807e55740a70ad9609023e1f20b28b3e01c877a0018bae0268b1a02388467c0409b67d9a261db8b9a7ba408f2eb8b1a7c08986210878101fc9fe3ab405701f85ba015407f01f80a6081407f029819a00180166f4807e015856616c95aa1f589661938b5e27f88663db8f6656ea0ca3ae8ed600488da3268b021da8b062c3a26a56888762f5407f0068016001809a01f899687c96be01180562cf8b422eb874209d81dd01fc0a60059bd201f808e02b8005026c0a60059bd201f808e001809a02bd62215d864e2e38385026c006265a1f25af80562cf8bae1d0827657581dd023c01a005963258980120118966590a58e518407f0298a3201f870e2bf407f001897215d8c721938b8e27d9ad9015c01a04d814e005802601f87461d5858226580f60018d3a1b583762eb805604b407f04d815a160893224a8926023809a05e80f6066800612484960dd827617e8bae3148102047877a04280ae2509f026f09ef201f9b5104dc0166f4813503dd4ae03d813739b82763148401042c1ae8b540f7006801606781d62eb849609d814e178800607e8026237858224a86162f381360ee40ef1938c9d015c01a0a18ad62b08ace2988a5e096810a6f4819e00180ee06581ba071813e7f9827612580f60d582a6075a3de015812621d8c9e075800606f83c218f854906fc00606f9e4a0e39dd106fc78272687f506ec0a209d419f006899681e8582046a1b9065c28629788a2349837d03bc0ee04ec49609d40ef1d187563468d3a87c88fa03b8bee10b813a296827a028835504ecbe2297827a028945103bc7562028d3902bc0ae73d839677140af0eb839e71940a7006813a00580ae02984920b2819a0018102047827600d87421cf87c60719bd22af814e3438d567f9882e2cf892e03b806606585565719fd610c826e8b59afa7329b9a01f9cc5065c2ba2968a723158b6d04ec2ca09d80a604780162af801a0298102065813a00580ae0b2800609b86361b2819e2d080ee1cd87426d982126e940ef029811e42580ae12481c603b81fa1cf893e34e419f2b498b62c59901065c2ca2cf80a6005811e2af413b02984920b2800604e819609d9cfd065c26a0eb9dce1519f8504ec0ae02984920b280061d0827604e83960eb81960bf9b421519d99065db821519b2104ec01a00580a61cf80ae1d081c64ed82ca09d831204785e623781021249b0272c9cde6e79cee084885e8ab898e1de81fa1859cea71987ae0fa886103bc94e03b83020c19b4503be0fe72f40af04580a700682ca06580ee63f8b3e029a1f202ba05a06f801616c83829629fa66b08d3a1d383321fb40ef0b2827600681be065801616c80062eb9a5a073808e02981ba04680fe84b88d2207819e4259fee138813a07f86aa272860221a874e03b8e61077c1de733848678341cf2eb800611f81ce077c1de0e883ae78d41df73d83aa72241cf0018bae06f877206585b20b287f21069c7e144841e0738b4209b82126e5830e6b941cf00681960059bd206f877216c82ca1fc841a1d38dda0018bae696899a87ca1aa) (ReplayFast.packedGroup 6 0x1e787b21df9ee903bc0561d540d308b9539031c2562ab977e11495d9029c72e0a64093024874d021da5204581f6186811a029808502ec0563524087001810a05c81f63aa815a1fd9f1a02e8e62109874e71f871a64c94f606280862af93d502ec19608340a70458006694817e0158d4a87c9fcd01cc3d20848722527406708494f9015c09203b80be2eb8006015873a2288a5e2dd8b7a09e80a5015c0be2eb80ee01981f605780921d1827600180be71f80c6087811a04280fe01585ca14080ba1f9812e01c9c8e78484d677940730158072001870e03483a26f182120f48162061800a2208135061cd7e35d8daa37a8242226826e12040d3031870e7349ba272882120f485da1a98e423608dae090816221f800b034800a03541630158072001870e515846a04d412f01580721c3812e306813504bc00602f9c7e06e9a5a0318072720882204b9c7a71c9b961768212534944a082412f0eb9bb6084826e51540bb00180be042805601c870e077812e04d846a304816272384220b69d29024c06602f8bae07d818602e8092026418703b81d603b80be1d18bae2288b7a2dd80a6001406703b806603181861ce821e072822201c8d39087c39281141cb0728bae01980be00181ba69680c60438ab613641cb03b8066061873a031a06a0e0418702f8bae01980ee1d188a22dd8b7a00180be029c1ba69680c60438185019c27608780ee02f8bae07d80ba0c59ff60a1a066297837e072a31e02981561398065087c0ee075c0be048874503bc00602f8bae05ca06603b41af7849f023029f1104ecc123079e11031c13a0878c3e02f80060a59a5a06ea02608a81320fca35607e95a618394de842852a03181ae08981d61e59b2d08ac21e30fa0262cb81fd087cbae087422780981fe04ca529088ccc64e1421f02f800605fc21e05f83ae0e99e15087d376001418b2268189020c03e1ec802e00d8082116824e359420f7939e1a72583ae00142071098e6105ec01e056817a08e94f907dc25a098817106bcb82279412b0c69a41042c10a06b83aa0e89cf1014c05204aa115014c6f2845805208941f314885261124187061835907bc64618e9889073cb722d6817106fc57e96f412f13e8906226812d04ecbae05c80bf02f873e1d081cd02fc13a124873e1d080be0dd8cc64db8a2a07a88860df893e83881fa10040bf047873e01c849604e8742045810201580061c38bae2a6822606f81ee08181f20848a4a02f820e226945e0d9863e07d420f51592ee16a952d019c92e24d8065082c1ea50489e507bc1ee20141f36ec87ca0eb81f1081c7be081839e0eb9c61081ddc20e59cf107dc84e0bf9cd107ccb966ec407334d807102bc0ae86941ef07b839e0e59ce107bdc5e0eb9db9079cb0a6d6817105bc45618b836205b41e30b9822100dc02e00d41d714ba359073c07242341c738b860a1c48b2906fc8ce06f9c560eb9d9d06fc3960e79cb506ec1ba6959a6e0ea9a6106ec1ba0e883ae69f41bb6a783a669d41af78b83ae721419f2158815065c1963038c1a7e541977dd8c027de418f224887e541418b2259919052c14a170417b05682320074163147844e3058bc900dcaa21ec82ed007c0067a081624be801e510817a4f4818a1c086f24dc84fe4ec836200d83760809d7900dc17a7a08d4a00d418b05e93d27a081624be801e5109b1e14d87d64ec8bae1f786567b5417b05892fa00794421c38cea1a2416305889ce4f4416305e81624ec417b1c3801e51094ee1a2416305887d68c6943d058c70e1a28006007944234d8dde4ec863e33b874a16b8c5209d9f4a4c6401f00793d227481624ec801e4f493061f5a1a219b93721a68f8e397856a19187321158005058c01e4f481e205e821e058818e1f58c7a6ca8f828379fc505ed40605e801e4f4866232e80ea505885a039937105eccf2059401f33c801e28c870e1a2404f64d804e65b4167007815a34f817a059800e29f955d05ed96e24e8a7e26f4167059800e24e8a7e4be416731aa1b6003816629f951253e952a169a4e1059e366551929a01f8ea9007c01e056c15a1c3884a67b415b001996206281661bd8159059c166554815a05ea1a263d417b05995521f5815a65892ae18b957a68d80f66ca99ee6868f7e27e9b7e1fd8ce5059c17a658415b65881660569306062415b658815a062d55205ec11268c415b658864a5f487d61998b6615a815a267816765898f618b97d21968b6605987321649a3105bc37675e416765898f65f48e4a3938e1e6df89aa55d415b68d8a766584047056804624e8d49011c17683580160118d39056c15a01594f9056c15a1c38012352415b1c3893a351415308b9511053c64e00d41371a28136013a38668c413754a823267b412f51582324c441230a18a5e228410f07e8c39042def673283a6782401b00692a103dc01a85840e300686c9036c01a4a440c7006836d030c01a03840af0068189029c01a861409b006937d023c01a4c0407f006a1d5)) (q (ReplayFast.packedGroup 6 0x169ed610488ca7c4405b02d802a00e82120328d7a3548d6a0a4807a140819a16f404b000804e6f181166d5811e7bd825e0fe847a1039dae7b59f12084883e0dc85de07c8dda21b80f25164047000802e00d811e7bd81166d5804e6f19a9e6a882d60c19d567c083fa11e840e2bd9dae7c4837217585de07c84b60178aca1734043734802e00fc036126800100dc00202f9f1900bc0020459b5600a804e6f1803a0479ef60b2848e0d0817e0c88e627c09d5676b8ae61ed8e3680c400378480027c4803600f82ca0129d5600b9cd205c80426d5835200a80fa1e78a220df404300f80027c49e12010804500bc03e0b2804a00b9d55012c03e012831603b803e012831601980360139bc678480027c483da022977d012c04a6d5803e0b280360139bc678480027c49cd205c802a0169f0205a8aa67ba80b21e7850e1df405b019804a00f804e01640670139bc60129b5600f803678480027c483da6a79aa206b9f1a0c7832a05c9e9a015808a06a935e891a289012c03e000832e06b8045010cc0e04d403f00d9e127c68056031800500dc0027c49e1207d804e6f1803673481720108c0e7bd9f1a04680566d582f600f804a755841a7b58722084808e513404b00f803673480027c49e120108c0e7bd811a6d5802a0bd81ae03e879e2cf403f00d9cd2000804206b9f127848c0e7bd811a6d5802a0bd804e05c804a75584460d280fa00f879e0668a222708381012dcd20a8832a7a6a2d61ee84ea8d59c21010c0360138042011804a016c12673480466d5802a0139bc600e82ca05c9e120009f120f69a9e6a880a67a6832a75584aa00f823a068815a0599c2222b81e6020404b00d8042011817278481f60139bc60d489c61069ed600981820248065011c0027c481f60139bc6028811a036801e7bd9f1a060883e015817a25480d2652404300d9cd20009f12784804e6f180427c082fa0119ef620f96161f8886e21a95f224b89ca58288922898159011dcd22a99e120be80027c4804e6f1811a6d5802a05a9eea0bc80b1010c036734804e6f19e120009f120f69a9e6a880420119b5600e802a01280a67a687ea2cf879e1f4813a7c69d560158149012df120139bc67bd883e58587e20b095f1011df1a01595da0658085010c03605c9cd2784804e6f182ce0bd9d566d5841a6919ed61bd9f1a015806500dde120119d5600b82e20b99b566949f0100bc04e6f1804278480027c483f63758d6e00d8c0e06ba05a7bd833a0cf9e9a6d580967ba802e90140370139bc60009f120fda08237a9e120f6848209d812e00d88e2022403700d9b55011c0027c49e120139bc62399f0206b805a0b2830e0c29b567a6811a7bd9f1a20f80560118c2e1f8994a1198005011c04a0139bc66a79aa201181c206d82126f885327b5405b00088e606b9f020139bc67849f12016806a6d5816a8189ee901ac11a0c69ef657c827e1ea9ee9016c00223981ae7c09f12784804e6f187e2016827e5859eea20f816a7bd811a6d5405b1e7800206b9f020139bc67849f120f680aa0c582a26d59e9a1f5805a15f858a4f08481016c5d2293857a38640030009d5601688e67c0805a0009d562be9e120139bc601a811a04a89227bd9f1a1bd842e30780567b580671c8806501ac05a0009d56108804e6f19dae02d9e120ef81f66d5803a0c3806a10b9ed6023872208480ca35f8daa7c6805651383167a681aa08f406b784805a0009d561089dae6d5804e049806a07d9bc62fb9f1a0158d1a7b5808e01c406b0c3804e6f1803a02d83be20e88aa033a06235e9eea35a802e150405b0009d561088171000c002784805a0b882ce6d59a52734405b0009e120139bc60169b5669481720738382398811a86884267bd9f1a7b580561c8821253e944e02a94e62278085016c0022bb804e6f180426a79aa201a81260259eea00b805a01e81aa0689e9a70888e205c81ce398819e0208be227580b9020c222043405b000804e2bb9bc678483ca0108d6635d8e328288172073838239885d61099ed61c882121ac80d633c883a2f840030139bc678483ca0109f022518dd6360810676b80b6033883a0b98ae60f881728208dea35b8dca81b805a7b581620469b567c68d1a0208476094822e2d180022f88a5a03f40830469b567849f020b980820424163784804e6f19ef67c681e230781963468165041df0278481061c88161041cb720139bc62518dd238f8daa0f28e620e09f1a10985d60159ed608486b233c824228c8d45013c106013403f0b8803e0f38ae904ec2e203e404f01380ba87c8909013c04e02ec0ba7c6404f7bd8102013813a7c09e123039f1287c88fa6a08171013df1a061a1f2015815a013819708d823a011801d061deea0409f1a0159ef607d818605684e203a817a011823664d87926f4846d061cbb641e417f7c482ca7bd9f0257087b62b88aa60bb8b1e7558f060c88d6e0b79e99058c2067b541370469ef504bc33602240377c08036042dff67ba40ff) (ReplayFast.packedGroup 5 0x5438046542805a53380560f5405b00a802200d950e01088f254640570639501011c02200d950e011823a4ba404740a9bd1010d02a01d950a08e9bd24ba402300d802e010804600899ba013865219b8eca609404f22f93e9008c04200b8036011802208e93f5011c02a3508d02856865201186e2015804e085a09e62e405766899ba62b863210f40478568652340804660999a2012c1be66e404785686523408046012804f00899ad012cc7215fa15a194a5be3a8887e382404760c8216608404300d802e0108d022a78e66011804a60897ea606887e0f5404b15f8c720378b32628404762b98261b499a1010c0360109b1e609823a4e0404300f80de62b823a4e7403f00a899d00dc02a00d803a00f802e169950a010951a24e8fee01294b201189fe1b9a3021918146127a3bd012c9fe31c81d9011c29e53340432d28bbe544403f00a803e34f8a7d00fe1a604f9b1e00f9822458a11e0149b6a10297e900fe1a604f85a68f1922a01480de62a403b00a893a3fb93e64baa1a604f81c684793f62c89b1e3ce8da24e0403700d8646540828a0018b9a00040378698156005801900bc02a644922200b9992666803a667803654180ae6c786f260780de629403b00a802e664893a4f8991200e822e541403b00a8cf2644802e6648d3e666a1a604fa366071998d00dc02a644802e664893a08b93e100bc02a00d98a6644802e541922266680f64c1998e868981e5e1857e199a5be244999d00dc02e541999a25c802a488991203d998e65d86fa9328f666678ed66c78da2607402f00a8236644402b00b8bae015800600a8036048806100dc0561d3402b00e802a00d9cd900ac02a333403b786802a79340370e9800100bc0be053800500ac3aa01b402707e9fc1002c21a1818379000c0028199f15000c04e0008116734800a7a69f1600a87ba13a801600b8c3e70881d27e98132064802500bc01600081166d5800a7a681aa007802a734811e7bd804e7c587ba13a8c3e7089fa607e8132009809e08980c22ed887100ac03e000800a7a681166d59cd200a811e7bd804e6f1803a0bfa4063598d760ec802e76b80b603380ca20f82127c484127b5402f000800a7a681166d59cd200a804e6f1803a0bfa406359a08210183fa7c483f6755400b0009cd20479ef60139bc600b80420ec80460129d5600d9dae10183fe7c49ed620f83f60848dd6360800900dc0020459b5600b80460129d560ec80360139bc600e811e7bd80b6))))) (q (q (ReplayFast.packedGroup 4 0x9329509012c00e008804a003863262d404b003802200d99be62d866217f9985010c22e003c02a648804200394e5010c02a476804203d9915010c02a648804a6498c6a0108036013805226093bd013c02a6438042013405300aa15a194804200d89ee31a89722da8a366228eea1b88ed60d19809012c02a010990e012804f062991d012db1e00a990e47680f664599226028c7201080367268b6204f856606988c28a293bd010c02a24e93be64380425398246648404300a9922010992600a893a4ef91da02b865222f404300a893a4efa1a628291da6c7805260285c6622814207b857100bc23600b9515008c03608d804a01081768ae8021012c03608d823a3ef92ea03d80764f9404708e803500fc23600d402f08e93064fc982e33e858631e99865e5890200b403700a991a00f8036543403f01198ae00f804662b804a4c19825012c02a66e991a19b99ba012804e66d404b00a99b601198ae646805654386e2340a15a6098e666688652012404700a805a011950d016c02a646805a60980de66d405b0169b1e66e405b66d802a48c991a015950e03d91ea291405700a8047646803704499b5008c036008950e27d804652c857e31c805637840470088036) (ReplayFast.packedGroup 3 0x47a80325e4403b003803600f98b200b9512008957a5e4803a0114043008802e00d9b1e544402f00a8036003802e24e822e00740230088036670403f00d8022670803e244951100fc00e00f800e00d8022670801200782c6054403b080816e0014037001800e1928b8e2eb800100bc03e003402300a802233c8d3e8d980362828d06003822e00b924201f951500bc0228d98a7e00b403700a893a00393f2044803900bc04207a802228281fe04f800e04481c65424023010800e00d802200b404300a8cf20128d3e29f802a0128a3224e84f233c8d3e8d9800e01095165339502)) (q (ReplayFast.packedGroup 2 0x3c01e1fd8a4a08d8011002e006005815e03880e6006810203a861a01f809a001800a829854606c400b0028ada82887fe003864e14f400b2348a2e079817200283761808025007c02a24e401300a8799003c02e008803e00d800e62c951266f80421f5865600e801e0048d021c199a6) (ReplayFast.packedGroup 0 0x61938bae0008006002800e1f78a4a08b8011))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3611:=zb 30 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3828:=zb 55 2 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  have Z3833:=zb 56 0 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3858:=zb 59 0 (by decide)
  have Z3859:=zb 59 1 (by decide)
  have Z3860:=zb 59 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3862:=zb 59 3 (by decide)
  have Z3863:=zb 59 4 (by decide)
  have Z3864:=zb 59 5 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3877:=zb 61 3 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z3886:=zb 62 5 (by decide)
  have Z4054:=zp true [11,14] [16] 1 0 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4062:=zp true [11,21] [16] 1 0 (by decide)
  have Z4064:=zp true [11,21] [32] 0 1 (by decide)
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30086 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1177,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1177,Z1177⟩,⟨Z1887,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨Z2844,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [22,26] [16] 1 0 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1360,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3236 u64 64),(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z724,(zp true [31,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1503,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp true [38,41,47] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3566,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3566,Z3566⟩⟩,⟨⟨Z1004,(zp true [11,14,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1618,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102) u124 124),Z1618,Z1618⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3795,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3795,Z3795⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1198,(R (zp true [11,55,62] [] 0 0 (by decide)) u120 120),Z1198,Z1198⟩,⟨Z2017,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z2017,Z2017⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1395,(zp true [14,41,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.1.1,(zp true [31,38,41] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u26 Z1530 26),(R (zp true [19,55,62] [] 0 0 (by decide)) u120 120),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2484 u80 80),(zp false [3,17] [46] 0 1 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3611,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3611,Z3611⟩⟩,⟨⟨Z1033,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1033,Z1033⟩,⟨Z1669,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),Z1669,Z1669⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [3,27,53] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3861,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [19,38] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1226 u8 8),(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2052,(R (zp true [26,55,62] [] 0 0 (by decide)) u120 120),Z2052,Z2052⟩,⟨bk107.2.2.2.1.1,(zp false [17,23,33] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1421,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1421,Z1421⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u102 102) u120 120),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3388,(R (zp false [20,23,57] [] 0 0 (by decide)) u58 58),Z3388,Z3388⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1584,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3672,(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(zp true [11,26,35] [] 0 0 (by decide)),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z1781 u66 66),(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u62 Z2742 62),(zp false [3,51,53] [] 0 0 (by decide)),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3883,(R (zp false [51,53,57] [] 0 0 (by decide)) u58 58),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z315,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),Z315,Z315⟩,⟨(R Z1305 u90 90),(R (zp true [14,26,55] [] 0 0 (by decide)) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z611,(R (zp true [28,55] [16] 1 0 (by decide)) u120 120),Z611,Z611⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [35,55,62] [] 0 0 (by decide)) u120 120),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3496,(zp false [20,39,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z986,(zp true [47,62] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1602,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1602,Z1602⟩,⟨bk113.1.2.1.2.2.1,(zp false [51,54] [40] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3716,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3716,Z3716⟩⟩,⟨⟨Z1152,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1152,Z1152⟩,⟨Z1862,(zp true [22,38,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2796,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1183,(zp true [11,38,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨bk45.1.1.2.2.1,(zp true [26,31,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2852,(zp false [9,27,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z389 72),(zp true [22,31] [16] 1 0 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1382,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1382,Z1382⟩,⟨bk43.1.2.2.1.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3241,(zp false [18,20,30] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1513 u94 94),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp true [38,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3574,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩,⟨⟨Z1009,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1009,Z1009⟩,⟨Z1626,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u86 86) u120 120),Z1626,Z1626⟩,⟨Z2646,(zp false [3,18,51] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3823,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1202,(zp true [14,19,35] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2023,(zp true [26,38,47] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z489,(zp true [26,28] [16] 1 0 (by decide)),Z489,Z489⟩,⟨Z1408,(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),Z1408,Z1408⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,41,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3322,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1572,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3616,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1038,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z1038,Z1038⟩,⟨(R Z1676 u80 80),(zp true [22,26,38] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3866,(R (zp false [33,39,57] [] 0 0 (by decide)) u58 58),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (zp true [19,55] [32] 0 1 (by decide)) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1235 72),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u86 86) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2060,(zp true [28,31,41] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R Z3047 u124 124),(R (zp false [17,23,57] [] 0 0 (by decide)) u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,62] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1426 26),(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.2.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3460,(zp false [20,24,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z957,(zp true [41,47] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1588,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),Z1588,Z1588⟩,⟨bk113.1.1.1.1.1,(R (zp false [27,57] [40] 0 0 (by decide)) u58 58),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3680,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1099,(R (zp true [11,26,55] [] 0 0 (by decide)) u120 120),Z1099,Z1099⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,35,55] [] 0 0 (by decide)) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2750,(zp false [6,17,20] [] 0 0 (by decide)),Z2750,Z2750⟩,⟨Z4054,(R (zp false [53,54,57] [] 0 0 (by decide)) u58 58),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1310 26),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3153 u126 126),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [28,62] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.1.2.2.1.2,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u102 102) u120 120),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3503,(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),Z3503,Z3503⟩⟩,⟨⟨Z991,(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),Z991,Z991⟩,⟨Z1606,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1606,Z1606⟩,⟨bk113.2.1.1.1.1,(R (zp false [53,57] [40] 1 0 (by decide)) u58 58),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3733,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1156,(R (zp true [11,31,55] [] 0 0 (by decide)) u120 120),Z1156,Z1156⟩,⟨Z1869,(R (zp true [22,47,55] [] 0 0 (by decide)) u120 120),Z1869,Z1869⟩,⟨Z2807,(zp false [6,51,53] [] 0 0 (by decide)),Z2807,Z2807⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1187,(zp true [11,41,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1955,(zp true [26,35,41] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2861 u64 64),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z398 72),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1387,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1387,Z1387⟩,⟨(R u43 Z2225 43),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3258,(zp false [18,23,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),(zp true [35,38] [16] 1 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1517 u94 94),(zp true [19,41,47] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [41,47,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3591,(R (zp false [23,30,57] [] 0 0 (by decide)) u58 58),Z3591,Z3591⟩⟩,⟨⟨Z1020,(zp true [11,19,62] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨(R u16 Z1633 16),(R (R (zp true [21,41,55] [] 0 0 (by decide)) u86 86) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2653,(zp false [3,20,51] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3829,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u58 58) u64 64) u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1210,(R (zp true [14,19,55] [] 0 0 (by decide)) u120 120),Z1210,Z1210⟩,⟨Z2043,(zp true [26,41,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2999,(zp false [17,20,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z512,(zp true [26,35] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1412,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u120 120),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3339,(zp false [18,39,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1576,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1576,Z1576⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3620,(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),Z3620,Z3620⟩⟩,⟨⟨Z1044,(zp true [11,22,35] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3875,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1255 26),(zp true [14,22,35] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2072 u8 8),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z3076 u58 58),(zp false [17,24,53] [] 0 0 (by decide)),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [28,35] [16] 1 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1431,(zp true [19,26,35] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.2.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3467,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3467,Z3467⟩⟩,⟨⟨Z967,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z967,Z967⟩,⟨Z1592,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1592,Z1592⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3686,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3686,Z3686⟩⟩,⟨⟨Z1106,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1106,Z1106⟩,⟨Z1838,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z1838,Z1838⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(zp false [6,17,53] [] 0 0 (by decide)),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u26 Z1318 26),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2178 u58 58),(zp true [28,38,62] [] 0 0 (by decide)),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(zp false [17,30,53] [] 0 0 (by decide)),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [31,37] [16] 0 0 (by decide)) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1469,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1469,Z1469⟩,⟨bk109.2.1.2.1.1,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u102 102) u120 120),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3521,(zp false [23,24,30] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z995,(zp true [11,14,26] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1610,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1610,Z1610⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3758,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3758,Z3758⟩⟩,⟨⟨Z1160,(zp true [11,35,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1877,(R (zp true [22,55,62] [] 0 0 (by decide)) u120 120),Z1877,Z1877⟩,⟨(R Z2834 u120 120),(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1193,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z1193,Z1193⟩,⟨(R Z1968 u6 6),(zp true [26,35,62] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R Z2916 u58 58),(zp false [9,51,53] [] 0 0 (by decide)),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [22,47] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1391,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1391,Z1391⟩,⟨bk107.2.1.1.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3263,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z784 16),(zp true [35,47] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u62 Z1523 62),(R (zp true [19,47,55] [] 0 0 (by decide)) u120 120),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2435,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2435,Z2435⟩,⟨Z3606,(zp false [23,39,54] [] 0 0 (by decide)),Z3606,Z3606⟩⟩,⟨⟨Z1028,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z1028,Z1028⟩,⟨(R Z1647 u64 64),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [3,23,57] [] 0 0 (by decide)) u58 58),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3854,(R (zp false [30,51,57] [] 0 0 (by decide)) u58 58),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z156,(zp true [19,28] [16] 1 0 (by decide)),Z156,Z156⟩,⟨Z1219,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1219,Z1219⟩,⟨Z2048,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z2048,Z2048⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,38] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1416 26),(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [31,55,62] [] 0 0 (by decide)) u120 120),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3359,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z906,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z906,Z906⟩,⟨Z1580,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1580,Z1580⟩,⟨bk113.1.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3654,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩,⟨⟨Z1068,(R (zp true [11,22,55] [] 0 0 (by decide)) u120 120),Z1068,Z1068⟩,⟨Z1754,(zp true [22,28,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3879,(R (zp false [39,53,57] [] 0 0 (by decide)) u58 58),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1296,(zp true [14,26,35] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R u72 Z2093 72),(R (zp true [28,35,55] [] 0 0 (by decide)) u120 120),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(zp false [17,27,51] [] 0 0 (by decide)),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z594,(zp true [28,41] [16] 1 0 (by decide)),Z594,Z594⟩,⟨Z1445,(R (zp true [19,26,55] [] 0 0 (by decide)) u120 120),Z1445,Z1445⟩,⟨bk45.1.2.2.1.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3488,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z982,(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),Z982,Z982⟩,⟨Z1596,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),Z1596,Z1596⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3710,(R (zp false [27,33,57] [] 0 0 (by decide)) u58 58),Z3710,Z3710⟩⟩,⟨⟨Z1148,(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),Z1148,Z1148⟩,⟨Z1853,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [6,20,53] [] 0 0 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z343,(R (R (zp true [21,59] [16] 1 0 (by decide)) u86 86) u124 124),Z343,Z343⟩,⟨(R (R u26 Z1329 26) u58 58),(zp true [14,31,41] [] 0 0 (by decide)),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨Z2203,(zp true [28,41,62] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3211,(zp false [17,39,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,38] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1487,(R (zp true [19,35,55] [] 0 0 (by decide)) u120 120),Z1487,Z1487⟩,⟨bk45.2.2.1.1.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3547,(zp false [23,27,30] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨Z1000,(zp true [11,14,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1614,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1614,Z1614⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3762,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3762,Z3762⟩⟩,⟨⟨Z1166,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1883,(zp true [26,28,38] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2838 u120 120),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),(R Z2838 u120 120),(R Z2838 u120 120)⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1178,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1178,Z1178⟩,⟨Z1888,(zp true [26,28,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2846,(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),Z2846,Z2846⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(zp true [22,26] [32] 0 1 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1361,(zp true [14,35,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.1.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3237,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z726 16),(R (zp true [31,55] [16] 1 0 (by decide)) u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1506,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1506,Z1506⟩,⟨bk109.2.2.1.1.1,(R (zp true [38,41,55] [] 0 0 (by decide)) u120 120),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3569,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3569,Z3569⟩⟩,⟨⟨Z1005,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨Z1619,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),Z1619,Z1619⟩,⟨Z2628,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩,⟨Z3799,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [14,55] [16] 1 0 (by decide)) u120 120),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1199,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1199,Z1199⟩,⟨Z2018,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z2018,Z2018⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1401,(R (zp true [14,41,55] [] 0 0 (by decide)) u120 120),Z1401,Z1401⟩,⟨bk107.2.1.1.2.1.1,(zp true [31,38,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [18,27,30] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R Z2485 u80 80),(zp false [3,27] [46] 0 1 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,(zp false [23,53,54] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨Z1035,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1035,Z1035⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [22,26,28] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2681,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,⟨Z3862,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [19,41] [16] 1 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1227 u8 8),(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2054,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z2054,Z2054⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [26,55] [16] 1 0 (by decide)) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1422,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3433,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1585,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u58 58),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3674,(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),Z3674,Z3674⟩⟩,⟨⟨(R Z1094 u69 69),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R (R Z1782 u66 66) u102 102),(zp true [22,35,38] [] 0 0 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u62 Z2745 62),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3884,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z320,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),Z320,Z320⟩,⟨Z1306,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [19,28,41] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3498,(zp false [20,51,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z988,(R (R (zp true [55,59] [16] 1 0 (by decide)) u120 120) u124 124),Z988,Z988⟩,⟨Z1603,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1603,Z1603⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [51,57] [40] 0 0 (by decide)) u58 58),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3719,(zp false [27,53,54] [] 0 0 (by decide)),Z3719,Z3719⟩⟩,⟨⟨Z1153,(zp true [11,31,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1863,(zp true [22,41,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2797,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2797,Z2797⟩,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1184,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Z1184,Z1184⟩,⟨(R (R Z1939 u69 69) u102 102),(R (zp true [26,31,55] [] 0 0 (by decide)) u120 120),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2853,(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),Z2853,Z2853⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zp true [22,31] [32] 0 1 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1383,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1383,Z1383⟩,⟨bk43.1.2.1.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3244,(zp false [18,20,51] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z750,(zp true [31,62] [16] 1 0 (by decide)),Z750,Z750⟩,⟨(R Z1514 u94 94),(R (zp true [19,38,55] [] 0 0 (by decide)) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [38,55,62] [] 0 0 (by decide)) u120 120),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3575,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z1017,(zp true [11,19,47] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1627,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z1627,Z1627⟩,⟨Z2647,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2647,Z2647⟩,⟨Z3826,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u58 58) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,62] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1203,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1203,Z1203⟩,⟨Z2025,(R (zp true [26,38,55] [] 0 0 (by decide)) u120 120),Z2025,Z2025⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [26,28] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1409,Z1409⟩,⟨(R u107 Z2241 107),(R (zp true [31,41,55] [] 0 0 (by decide)) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1573,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),Z1573,Z1573⟩,⟨(R u49 Z2505 49),(zp false [17,23] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3617,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3617,Z3617⟩⟩,⟨⟨Z1040,(zp true [11,22,26] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [22,26,41] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3868,(zp false [33,51,53] [] 0 0 (by decide)),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1244 72),(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2061,(zp true [28,31,47] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z559,(zp true [26,62] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u26 Z1427 26),(zp true [19,22,31] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3463,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z958,(zp true [41,47] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1589,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩,⟨⟨Z1100,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1100,Z1100⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u62 Z2751 62),(zp false [6,17,23] [] 0 0 (by decide)),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z4056,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1312 26),(zp true [14,28,41] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2155,(zp true [28,38,41] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u62 Z3167 62),(R (R (zp false [17,29,57] [] 0 0 (by decide)) u58 58) u94 94),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [28,62] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1466,(zp true [19,31,35] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u102 102) u124 124),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3505,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z992,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z992,Z992⟩,⟨Z1607,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1607,Z1607⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3735,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩,⟨⟨Z1157,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1157,Z1157⟩,⟨Z1873,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1873,Z1873⟩,⟨Z2828,(R (zp false [6,51,57] [] 0 0 (by decide)) u58 58),Z2828,Z2828⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zp true [14,31] [32] 0 1 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1189,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z1189,Z1189⟩,⟨Z1964,(zp true [26,35,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2864 u64 64),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u58 58) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zp true [22,38] [32] 0 1 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1388,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1388,Z1388⟩,⟨bk107.1.2.2.2.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3260,(zp false [18,23,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R Z774 u80 80),(zp true [35,38] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1518,(R (zp true [19,41,55] [] 0 0 (by decide)) u120 120),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3593,(zp false [23,33,53] [] 0 0 (by decide)),Z3593,Z3593⟩⟩,⟨⟨Z1023,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z1023,Z1023⟩,⟨(R u16 Z1637 16),(R (R (zp true [21,41,59] [] 0 0 (by decide)) u86 86) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2654,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2654,Z2654⟩,⟨Z3830,(R (zp false [30,33,57] [] 0 0 (by decide)) u58 58),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,(zp true [19,22] [16] 1 0 (by decide)),Z139,Z139⟩,⟨Z1212,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨Z2044,(R (zp true [26,41,55] [] 0 0 (by decide)) u120 120),Z2044,Z2044⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,35] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1413,(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),Z1413,Z1413⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3351,(R (zp false [18,51,57] [] 0 0 (by decide)) u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [37,55] [32] 0 1 (by decide)) u102 102) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1577,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u86 86) u120 120),Z1577,Z1577⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3639,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1063,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3876,(zp false [39,51,53] [] 0 0 (by decide)),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1258 26),(zp true [14,22,41] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2080,(zp true [28,35,38] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R Z3077 u64 64),(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [28,35] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1432,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1432,Z1432⟩,⟨bk45.1.2.2.2.1,(R (zp true [35,41,55] [] 0 0 (by decide)) u120 120),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3471,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3471,Z3471⟩⟩,⟨⟨Z968,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z968,Z968⟩,⟨Z1593,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1593,Z1593⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [29,57] [40] 1 0 (by decide)) u58 58) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3696,(zp false [27,30,51] [] 0 0 (by decide)),Z3696,Z3696⟩⟩,⟨⟨Z1108,(zp true [11,28,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1840,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1840,Z1840⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u26 Z1319 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2197,(zp true [28,41,47] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R (R u62 Z3182 62) u64 64),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,(zp true [19,35,38] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u102 102) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3524,(zp false [23,24,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z996,(zp true [11,14,28] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1611,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u86 86) u120 120),Z1611,Z1611⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3759,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3759,Z3759⟩⟩,⟨⟨Z1161,(zp true [11,35,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1879,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨(R Z2835 u120 120),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1195,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1195,Z1195⟩,⟨(R Z1969 u6 6),(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1392,(zp true [14,38,41] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u102 102) u120 120),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3300,(zp false [18,24,30] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z787 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u26 Z1524 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2456 u64 64),(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3608,(zp false [23,51,53] [] 0 0 (by decide)),Z3608,Z3608⟩⟩,⟨⟨Z1029,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1029,Z1029⟩,⟨Z1656,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1656,Z1656⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3858,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z161,(zp true [19,31] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1222 u8 8),(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2049,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2049,Z2049⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1417 26),(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3382,(zp false [20,23,24] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(zp true [38,41] [32] 0 1 (by decide)),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1581,(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),Z1581,Z1581⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3656,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1771,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3880,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1301 u90 90),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2102,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z2102,Z2102⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [17,27,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z599,(zp true [28,41] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1447,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3489,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z983,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z983,Z983⟩,⟨Z1599,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1599,Z1599⟩,⟨bk113.1.2.2.1.1,(zp false [30,53] [40] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3712,(zp false [27,39,53] [] 0 0 (by decide)),Z3712,Z3712⟩⟩,⟨⟨Z1149,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z1856,(zp true [22,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126)⟩,(zp true [11,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z346,(R (R (zp true [21,59] [32] 0 1 (by decide)) u86 86) u124 124),Z346,Z346⟩,⟨(R (R u26 Z1330 26) u58 58),(zp true [14,31,47] [] 0 0 (by decide)),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2204,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),Z2204,Z2204⟩,⟨(R Z3232 u64 64),(zp false [17,51,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [31,41] [16] 1 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1488,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1488,Z1488⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u120 120) u124 124),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3551,(zp false [23,27,51] [] 0 0 (by decide)),Z3551,Z3551⟩⟩,⟨⟨Z1001,(zp true [11,14,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1615,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1615,Z1615⟩,⟨bk113.2.1.2.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3763,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3763,Z3763⟩⟩,⟨⟨Z1167,(zp true [11,35,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1884,(zp true [26,28,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2839,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2839,Z2839⟩,(zp true [11,62] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [14,22] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1179,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1179,Z1179⟩,⟨Z1889,(zp true [26,31,35] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2847,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z385 72),(zp true [22,28] [16] 1 0 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1371,(zp true [14,35,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3238,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u16 Z727 16),(R (zp true [31,55] [32] 0 1 (by decide)) u120 120),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1507,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3570,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3570,Z3570⟩⟩,⟨⟨Z1007,(zp true [11,19,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1620,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1620,Z1620⟩,⟨Z2636,(zp false [3,18,23] [] 0 0 (by decide)),Z2636,Z2636⟩,⟨Z3800,(R (R (zp false [29,51,57] [] 0 0 (by decide)) u58 58) u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [14,55] [32] 0 1 (by decide)) u120 120),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1200,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1200,Z1200⟩,⟨Z2020,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z2020,Z2020⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [17,18,39] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z479 26),(zp true [22,62] [16] 1 0 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1403,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [18,27,51] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u62 Z1534 62),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R Z2486 u80 80),(zp false [3,39] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3614,(R (zp false [23,53,57] [] 0 0 (by decide)) u58 58),Z3614,Z3614⟩⟩,⟨⟨Z1036,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u86 86) u120 120),Z1036,Z1036⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [22,26,35] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3863,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [19,47] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1232,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1232,Z1232⟩,⟨Z2055,(zp true [28,31,35] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [26,55] [32] 0 1 (by decide)) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1423,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u86 86) u120 120),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3437,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z936,(zp true [38,62] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1586,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1586,Z1586⟩,⟨bk113.1.2.1.1.2.2,(zp false [27,51] [40] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3675,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1096,(zp true [11,26,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,35,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u62 Z2748 62),(R (zp false [3,53,57] [] 0 0 (by decide)) u58 58),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3885,(R (zp false [51,54,57] [] 0 0 (by decide)) u58 58),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1308 26),(zp true [14,26,62] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u102 102) u120 120),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [19,28,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3500,(zp false [20,51,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z989,(R (R (zp true [55,59] [32] 0 1 (by decide)) u120 120) u124 124),Z989,Z989⟩,⟨Z1604,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1604,Z1604⟩,⟨bk113.1.2.2.2.1,(R (zp false [51,57] [40] 1 0 (by decide)) u58 58),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3721,(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),Z3721,Z3721⟩⟩,⟨⟨Z1154,(zp true [11,31,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1866,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨Z2801,(R (R (zp false [6,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z2801,Z2801⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,28] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1185,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1185,Z1185⟩,⟨Z1944,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1944,Z1944⟩,⟨Z2856,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [22,35] [16] 1 0 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1384,(zp true [14,35,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk43.1.2.1.2.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3246,(zp false [18,23,24] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z764,(zp true [31,62] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R Z1515 u94 94),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [41,47,55] [] 0 0 (by decide)) u120 120),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3579,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z1018,(R (zp true [11,19,55] [] 0 0 (by decide)) u120 120),Z1018,Z1018⟩,⟨(R u16 Z1628 16),(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2648,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,⟨Z3827,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1205,(zp true [14,19,38] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2032,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z2032,Z2032⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [26,31] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1410,Z1410⟩,⟨Z2242,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z2242,Z2242⟩,⟨Z3335,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1574,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1574,Z1574⟩,⟨bk113.1.1.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3618,(zp false [24,27,30] [] 0 0 (by decide)),Z3618,Z3618⟩⟩,⟨⟨Z1041,(zp true [11,22,28] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,26,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u58 58) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3873,(zp false [33,53,54] [] 0 0 (by decide)),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z176,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z176,Z176⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2063,(R (zp true [28,31,55] [] 0 0 (by decide)) u120 120),Z2063,Z2063⟩,⟨(R (R Z3074 u58 58) u64 64),(zp false [17,24,27] [] 0 0 (by decide)),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z565,(zp true [28,31] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R u26 Z1428 26),(R (zp true [19,22,55] [] 0 0 (by decide)) u120 120),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3464,(zp false [20,27,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z959,(R (zp true [41,55] [16] 1 0 (by decide)) u120 120),Z959,Z959⟩,⟨Z1590,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1590,Z1590⟩,⟨Z2522,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z2522,Z2522⟩,⟨Z3683,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩,⟨⟨Z1102,(zp true [11,26,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1833,(zp true [22,35,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u62 Z2754 62),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨(R Z4062 u86 86),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z4062 u86 86),(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u26 Z1313 26),(zp true [14,28,47] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2176 u58 58),(R (zp true [28,38,55] [] 0 0 (by decide)) u120 120),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨Z618,(zp true [31,35] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1467,(R (zp true [19,31,55] [] 0 0 (by decide)) u120 120),Z1467,Z1467⟩,⟨bk109.1.2.1.2.1,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3517,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3517,Z3517⟩⟩,⟨⟨Z993,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z993,Z993⟩,⟨Z1608,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1608,Z1608⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [57,63] [40] 0 0 (by decide)) u58 58) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3739,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u58 58) u94 94),Z3739,Z3739⟩⟩,⟨⟨Z1158,(zp true [11,31,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1875,(zp true [22,47,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2831,(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),Z2831,Z2831⟩,(R (zp true [11,55] [16] 0 0 (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,35] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1190,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1190,Z1190⟩,⟨(R Z1965 u6 6),(R (zp true [26,35,55] [] 0 0 (by decide)) u120 120),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2865 u64 64),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [22,41] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1389,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1389,Z1389⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3261,(zp false [18,23,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R Z775 u80 80),(zp true [35,41] [16] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1520 26),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3595,(zp false [23,39,51] [] 0 0 (by decide)),Z3595,Z3595⟩⟩,⟨⟨Z1024,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1024,Z1024⟩,⟨(R u16 Z1639 16),(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2664,(zp false [3,23,39] [] 0 0 (by decide)),Z2664,Z2664⟩,⟨Z3831,(zp false [30,51,53] [] 0 0 (by decide)),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,(zp true [19,22] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1214,(zp true [14,19,62] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2046,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z2046,Z2046⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [26,37] [16] 1 0 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1414 26),(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3353,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z883,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),Z883,Z883⟩,⟨Z1578,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),Z1578,Z1578⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3641,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1064,(zp true [11,22,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1731,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1731,Z1731⟩,⟨bk113.2.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3877,(zp false [39,51,54] [] 0 0 (by decide)),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1260 26),(R (zp true [14,22,55] [] 0 0 (by decide)) u120 120),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u72 Z2082 72),(zp true [28,35,41] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,(zp true [19,26,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.1.1.1.1,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3472,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3472,Z3472⟩⟩,⟨⟨Z970,(zp true [41,62] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1594,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1594,Z1594⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3707,(zp false [27,30,53] [] 0 0 (by decide)),Z3707,Z3707⟩⟩,⟨⟨Z1110,(zp true [11,28,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1849,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u102 102) u120 120),Z1849,Z1849⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R (zp false [6,18,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R (zp true [21,55] [16] 1 0 (by decide)) u86 86) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u26 Z1321 26),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2201,(R (zp true [28,41,55] [] 0 0 (by decide)) u120 120),Z2201,Z2201⟩,⟨(R u62 (R Z3183 u58 58) 62),(zp false [17,33,51] [] 0 0 (by decide)),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [31,37] [32] 0 0 (by decide)) u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,(zp true [19,35,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨Z2329,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z2329,Z2329⟩,⟨Z3545,(R (zp false [23,24,57] [] 0 0 (by decide)) u58 58),Z3545,Z3545⟩⟩,⟨⟨Z998,(zp true [11,14,35] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1612,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),Z1612,Z1612⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3760,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3760,Z3760⟩⟩,⟨⟨Z1162,(zp true [11,35,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1880,(zp true [26,28,35] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2836 u120 120),(zp false [9,17,27] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1196,(zp true [11,47,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1996,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1996,Z1996⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (zp true [22,55] [16] 1 0 (by decide)) u120 120),Z455,Z455⟩,⟨Z1393,(R (zp true [14,38,55] [] 0 0 (by decide)) u120 120),Z1393,Z1393⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [18,24,51] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [35,55] [16] 1 0 (by decide)) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp true [19,47,62] [] 0 0 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2478,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z2478,Z2478⟩,⟨Z3609,(zp false [23,51,54] [] 0 0 (by decide)),Z3609,Z3609⟩⟩,⟨⟨Z1030,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1030,Z1030⟩,⟨Z1658,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u86 86) u120 120) u124 124),Z1658,Z1658⟩,⟨(R Z2678 u124 124),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3859,(zp false [30,53,54] [] 0 0 (by decide)),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [19,35] [16] 1 0 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1223,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1223,Z1223⟩,⟨Z2050,(zp true [26,47,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1419,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3385,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [38,47] [32] 0 1 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1582,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1582,Z1582⟩,⟨bk113.1.1.2.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3658,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3658,Z3658⟩⟩,⟨⟨(R Z1090 u86 86),(zp true [11,22,62] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R (R Z1779 u66 66) u102 102),(zp true [22,28,62] [] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3881,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(R (zp true [21,31] [16] 1 0 (by decide)) u86 86),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R Z1302 u90 90),(zp true [14,26,38] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,35,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(zp true [28,47] [16] 1 0 (by decide)),Z605,Z605⟩,⟨Z1456,(zp true [19,26,62] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk45.1.2.1.2.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3491,(zp false [20,30,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z984,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z984,Z984⟩,⟨Z1600,(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),Z1600,Z1600⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [30,57] [40] 1 0 (by decide)) u58 58),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3713,(zp false [27,51,53] [] 0 0 (by decide)),Z3713,Z3713⟩⟩,⟨⟨Z1150,(zp true [11,28,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1858,(R (zp true [22,38,55] [] 0 0 (by decide)) u120 120),Z1858,Z1858⟩,⟨Z2787,(zp false [6,27,53] [] 0 0 (by decide)),Z2787,Z2787⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R u26 Z1331 26) u58 58),(R (zp true [14,31,55] [] 0 0 (by decide)) u120 120),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2206,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2206,Z2206⟩,⟨(R Z3234 u64 64),(R (zp false [17,51,57] [] 0 0 (by decide)) u58 58),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [31,41] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1489,(zp true [19,35,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.2.1.2.2.1,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u120 120),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3563,(zp false [23,27,53] [] 0 0 (by decide)),Z3563,Z3563⟩⟩,⟨⟨Z1002,(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),Z1002,Z1002⟩,⟨Z1616,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1616,Z1616⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3769,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3769,Z3769⟩⟩,⟨⟨Z1175,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1175,Z1175⟩,⟨Z1885,(zp true [26,28,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2841,(R (zp false [9,23,57] [] 0 0 (by decide)) u58 58),Z2841,Z2841⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [14,22] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1181,Z1181⟩,⟨Z1890,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1890,Z1890⟩,⟨Z2850,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z386 72),(zp true [22,28] [32] 0 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1381,(zp true [14,35,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3239,(zp false [18,20,24] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1510,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3572,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1008,(zp true [11,19,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1625,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1625,Z1625⟩,⟨Z2645,(zp false [3,18,39] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3816,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3816,Z3816⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1201,(zp true [14,19,31] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2021,(zp true [26,38,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,18,51] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [22,62] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,(zp true [14,41,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3318,(R (zp false [18,27,57] [] 0 0 (by decide)) u58 58),Z3318,Z3318⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3615,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1037,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1037,Z1037⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.2.2.1.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3864,(zp false [33,39,53] [] 0 0 (by decide)),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [19,55] [16] 1 0 (by decide)) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u72 Z1233 72),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2057,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z2057,Z2057⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1425 26),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.2.1.1,(zp true [35,38,41] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3439,(zp false [20,24,30] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z941,(zp true [38,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1587,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u86 86) u120 120),Z1587,Z1587⟩,⟨bk113.1.2.1.1.2.1,(zp false [27,51] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3677,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1097,(zp true [11,26,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,35,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u62 Z2749 62),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3886,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1309 26),(zp true [14,28,35] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1464 u124 124),(R (zp true [19,28,55] [] 0 0 (by decide)) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.2.1.1.1.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3501,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z990,(R (zp true [55,62] [16] 1 0 (by decide)) u120 120),Z990,Z990⟩,⟨Z1605,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u86 86) u120 120),Z1605,Z1605⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [51,63] [40] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3722,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1155,(zp true [11,31,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1867,(zp true [22,41,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2804,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2804,Z2804⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1186,(zp true [11,38,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1949,(zp true [26,35,38] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2859,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [22,35] [32] 0 1 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1385,(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),Z1385,Z1385⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [31,35,55] [] 0 0 (by decide)) u120 120),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3255,(zp false [18,23,27] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1516 u94 94),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3589,(zp false [23,30,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z1019,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1019,Z1019⟩,⟨(R u16 Z1631 16),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2651,(zp false [3,20,39] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3828,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1208,(zp true [14,19,47] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2038,(zp true [26,38,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,20,30] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zp true [26,31] [32] 0 1 (by decide)),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1411,(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),Z1411,Z1411⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3337,(zp false [18,30,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1575,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1575,Z1575⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3619,(zp false [24,27,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z1042,(zp true [11,22,31] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,26,55] [] 0 0 (by decide)) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3874,(R (zp false [33,53,57] [] 0 0 (by decide)) u58 58),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z177,(zp true [19,62] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1254,(zp true [14,22,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2066,(zp true [28,31,62] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R (R Z3075 u58 58) u64 64),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(zp true [28,31] [32] 0 1 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u26 Z1429 26),(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R Z2294 u124 124),(zp true [35,38,62] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3465,(zp false [20,27,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z962,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),Z962,Z962⟩,⟨Z1591,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),Z1591,Z1591⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3684,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u58 58) u94 94),Z3684,Z3684⟩⟩,⟨⟨Z1104,(zp true [11,28,35] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1837,(R (zp true [22,37,38] [] 0 0 (by decide)) u102 102),Z1837,Z1837⟩,⟨Z2757,(zp false [6,17,51] [] 0 0 (by decide)),Z2757,Z2757⟩,⟨(R Z4064 u86 86),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z4064 u86 86),(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u26 Z1315 26),(R (zp true [14,28,55] [] 0 0 (by decide)) u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z2177,Z2177⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(zp false [17,30,51] [] 0 0 (by decide)),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1468,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨bk109.1.2.1.1.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3519,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z994,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z994,Z994⟩,⟨Z1609,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1609,Z1609⟩,⟨Z2575,(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),Z2575,Z2575⟩,⟨Z3756,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3756,Z3756⟩⟩,⟨⟨Z1159,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨Z1876,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1876,Z1876⟩,⟨Z2833,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩,(R (zp true [11,55] [32] 0 0 (by decide)) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1192,(zp true [11,41,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z1967 u6 6),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2866 u64 64),(R (zp false [9,30,57] [] 0 0 (by decide)) u58 58),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [22,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1390,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1390,Z1390⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3262,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z783 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1521,(zp true [19,41,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3596,(zp false [23,39,53] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨Z1025,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1025,Z1025⟩,⟨(R u16 Z1642 16),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u86 86) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2670,(zp false [3,23,51] [] 0 0 (by decide)),Z2670,Z2670⟩,⟨Z3833,(zp false [30,51,54] [] 0 0 (by decide)),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z150,(zp true [19,26] [32] 0 1 (by decide)),Z150,Z150⟩,⟨Z1216,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1216,Z1216⟩,⟨Z2047,(zp true [26,41,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk43.2.2.2.1.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1415 26),(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3357,(R (zp false [18,53,57] [] 0 0 (by decide)) u58 58),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1579,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1579,Z1579⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3653,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1065,(zp true [11,22,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1742,(zp true [22,28,38] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3878,(zp false [39,53,54] [] 0 0 (by decide)),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z187,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),Z187,Z187⟩,⟨Z1293,(zp true [14,26,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u72 Z2084 72),(zp true [28,35,47] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z3105,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z589,(zp true [28,38] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1444,(zp true [19,26,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk45.1.2.2.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3473,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3473,Z3473⟩⟩,⟨⟨Z979,(R (zp true [47,55] [16] 1 0 (by decide)) u120 120),Z979,Z979⟩,⟨Z1595,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u86 86) u120 120),Z1595,Z1595⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3708,(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),Z3708,Z3708⟩⟩,⟨⟨Z1113,(zp true [11,28,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1850,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1850,Z1850⟩,⟨(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126)⟩,(zp true [11,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(R (R (zp true [21,55] [32] 0 1 (by decide)) u86 86) u120 120),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u26 Z1324 26),(zp true [14,31,38] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2202,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z2202,Z2202⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1477,(zp true [19,35,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u102 102) u120 120),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3546,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z999,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z999,Z999⟩,⟨Z1613,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1613,Z1613⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3761,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3761,Z3761⟩⟩,⟨⟨Z1164,(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),Z1164,Z1164⟩,⟨Z1882,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1882,Z1882⟩,⟨(R Z2837 u120 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,47] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1197,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1197,Z1197⟩,⟨Z2006,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z2006,Z2006⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (zp true [22,55] [32] 0 1 (by decide)) u120 120),Z459,Z459⟩,⟨Z1394,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1394,Z1394⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u62 Z1528 62),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u120 120) u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2483 u80 80),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u120 120) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3610,(R (zp false [23,51,57] [] 0 0 (by decide)) u58 58),Z3610,Z3610⟩⟩,⟨⟨Z1031,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1031,Z1031⟩,⟨Z1660,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u86 86) u120 120),Z1660,Z1660⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [3,27,39] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3860,(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [19,35] [32] 0 1 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1224 u8 8),(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2051,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2051,Z2051⟩,⟨bk43.2.2.1.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1420,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1420,Z1420⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3386,(zp false [20,23,51] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (zp true [38,55] [16] 1 0 (by decide)) u120 120),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1583,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1583,Z1583⟩,⟨bk113.1.2.1.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3671,(zp false [24,30,53] [] 0 0 (by decide)),Z3671,Z3671⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(zp true [11,26,28] [] 0 0 (by decide)),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [22,31,55] [] 0 0 (by decide)) u120 120),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u62 Z2736 62),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3882,(zp false [51,53,54] [] 0 0 (by decide)),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z300,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),Z300,Z300⟩,⟨(R Z1304 u90 90),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z607,(zp true [28,47] [32] 0 1 (by decide)),Z607,Z607⟩,⟨(R Z1460 u90 90),(zp true [19,28,35] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3495,(zp false [20,33,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z985,(zp true [47,62] [16] 1 0 (by decide)),Z985,Z985⟩,⟨Z1601,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u102 102),Z1601,Z1601⟩,⟨bk113.1.2.1.2.2.2,(zp false [51,53] [40] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3715,(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),Z3715,Z3715⟩⟩,⟨⟨Z1151,(zp true [11,31,35] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1859,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨Z2795,(R (zp false [6,27,57] [] 0 0 (by decide)) u58 58),Z2795,Z2795⟩,(zp true [11,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R u26 Z1333 26) u58 58),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨bk43.1.2.2.2.2.1,(zp true [28,47,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z3235 u64 64),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [31,47] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1490,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u124 124),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3564,(R (zp false [23,27,57] [] 0 0 (by decide)) u58 58),Z3564,Z3564⟩⟩,⟨⟨Z1003,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1003,Z1003⟩,⟨Z1617,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102) u120 120),Z1617,Z1617⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3773,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z3773,Z3773⟩⟩,⟨⟨Z1176,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1176,Z1176⟩,⟨Z1886,(R (zp true [26,28,55] [] 0 0 (by decide)) u120 120),Z1886,Z1886⟩,⟨Z2843,(zp false [9,24,27] [] 0 0 (by decide)),Z2843,Z2843⟩,(zp true [14,19] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
