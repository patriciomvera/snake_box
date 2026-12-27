import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s31682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 1053944578930204834) (lf 109964048269376) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111478853765) (lf 1044938478381236284) (lf 117111478853765) (lf 117111478853765)) (lf 16712016103)) (node (node (lf 13490004103) (lf 3473751) (lf 13490004103) (lf 13490004103)) (node (lf 11289920815357025861650) (lf 950362886877184042) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912724082885) (lf 936846590839504944) (lf 114912724082885) (lf 114912724082885)) (lf 110620845065368920025317422)) (node (node (lf 10268876933) (lf 112161730093132) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 7010591485112017682440) (lf 66524816023607) (lf 66524816023607)) (node (lf 9002984002601856041108) (lf 1044949475510779966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576213)) (node (node (lf 417827) (lf 1409070) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 1153012773601722382) (lf 16980123837) (lf 16980123837)) (lf 1876131) (lf 141304224719085))) (node (node (node (lf 1597575) (lf 3227955) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 138552156323916) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503777927) (lf 1153012775078117412) (lf 15503777927) (lf 15503777927)) (lf 7315742763)) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 16443220147) (lf 140749837066296) (lf 16443220147) (lf 16443220147)) (node (lf 8707854109071898132676) (lf 936856486444302384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657386792527921200)) (node (node (lf 1237127) (lf 12482797626) (lf 1237127) (lf 1237127)) (node (lf 16711622809) (lf 1062963870396416008) (lf 16711622809) (lf 16711622809)) (node (lf 1630359) (lf 1062977069367787624) (lf 1630359) (lf 1630359)) (lf 7986896951)) (node (node (lf 15369347237) (lf 927853684967718988) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405495) (lf 936856484162600974) (lf 106115691405495) (lf 106115691405495)) (lf 7852630117) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994343) (lf 116012436488200) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614601) (lf 1153049058962374692) (lf 114912455614601) (lf 114912455614601)) (lf 68727060930637)) (node (node (lf 5301985295) (lf 3539313) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675118133396) (lf 140753461993582) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 131405666967695) (lf 1153051258925187122) (lf 131405666967695) (lf 131405666967695)) (lf 132507057660081)) (node (node (lf 119309428007049) (lf 16644333688) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916399648939) (lf 7231862344203410636812) (lf 103916399648939) (lf 103916399648939)) (lf 1117012018828214424) (lf 141303956299961)) (node (node (lf 12416589991) (lf 1135012667535654958) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744825) (lf 1071971070456479764) (lf 141300197744825) (lf 141300197744825)) (lf 1892455) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3408201) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 140751649488910) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 1153018273038991402) (lf 1663051) (lf 1663051)) (lf 139104127590573)) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 936838891573641224) (lf 105015777091735) (lf 105015777091735)) (node (lf 696403) (lf 936856487249608764) (lf 696403) (lf 696403)) (lf 16846348531)) (node (node (lf 120958896734348) (lf 7822284261949826400280) (lf 120958896734348) (lf 120958896734348)) (node (lf 173731159212093) (lf 1153025967607234572) (lf 173731159212093) (lf 173731159212093)) (lf 16980353237) (lf 1007675)) (node (node (lf 828759099600830600) (lf 112162400469046) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 565315) (lf 801737501433020464) (lf 565315) (lf 565315)) (lf 9076870068535266164902) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3162411) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 131954281152576) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 114362363936836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175145189)) (node (node (lf 900803497552822404) (lf 3473755) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550824083) (lf 1044951123436044330) (lf 12550824083) (lf 12550824083)) (node (lf 112713566560397) (lf 8781478938181588418608) (lf 112713566560397) (lf 112713566560397)) (lf 131957436268774)) (node (node (lf 117108257235077) (lf 1597612) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058732695606) (lf 8707691939896383438856) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 974919) (lf 8781695118660283990078) (lf 974919) (lf 974919)) (lf 139104933028053)) (node (node (lf 1466531) (lf 918834391085056054) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 8707655914397899292686) (lf 16980091053) (lf 16980091053)) (lf 1892515) (lf 9445872513900345131196))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 131955623329876) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 1153018272636338212) (lf 40136939708425) (lf 40136939708425)) (lf 15906726091)) (node (node (lf 5167489035) (lf 3195245) (lf 5167489035) (lf 5167489035)) (node (lf 12685090981) (lf 1062965523153518652) (lf 12685090981) (lf 12685090981)) (node (lf 8707854107422429315212) (lf 1071971072335527984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107185)) (node (node (lf 31337759301653) (lf 12886237248) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638710399027) (lf 1153049057083326472) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 140753327751276) (lf 5973385289) (lf 5973385289)) (lf 16712130791)) (node (node (lf 10847144912193109418018) (lf 14228488276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 105565935583414) (lf 1153049057485979662) (lf 105565935583414) (lf 105565935583414)) (lf 7852564517) (lf 141304157634752))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 61027123601455) (lf 140751649439752) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906181) (lf 1153018272770555942) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944845590604)) (node (node (lf 113259295359110) (lf 3277173) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772796967) (lf 1152998479547695112) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071971074416656526) (lf 1153024871048380472) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 141303419117745)) (node (node (lf 7969822190145161576584) (lf 16913031292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610987) (lf 936842190377009164) (lf 138001528610987) (lf 138001528610987)) (lf 1810643) (lf 141303956185273)) (node (node (lf 15637880999) (lf 1135020364117164078) (lf 15637880999) (lf 15637880999)) (node (lf 106115557171377) (lf 1153052356423565332) (lf 106115557171377) (lf 106115557171377)) (lf 7449927719) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 7583703087) (lf 14161674400) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 1153024870108856362) (lf 13758980235) (lf 13758980235)) (lf 9298240007368016167084)) (node (node (lf 945853788350218387) (lf 3359103) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505322675) (lf 6789167505832317108232) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 1062963873886076988) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 12819030159) (lf 112160387203096) (lf 12819030159) (lf 12819030159)) (node (lf 139101174472891) (lf 140751448145932) (lf 139101174472891) (lf 139101174472891)) (lf 2072797) (lf 16846315707)) (node (node (lf 1044936280432230536) (lf 9298113876334496874550) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663171) (lf 140749300826160) (lf 1663171) (lf 1663171)) (lf 66528037642341) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 103915460059301) (lf 113263120072776) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302198343) (lf 130855843659886) (lf 5302198343) (lf 5302198343)) (lf 16712081641)) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 140748897542186) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724033677) (lf 936852088397725744) (lf 114912724033677) (lf 114912724033677)) (lf 131407344877774)) (node (node (lf 14295408773) (lf 1597486) (lf 14295408773) (lf 14295408773)) (node (lf 12416639129) (lf 936852085713371144) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 1153055657777070142) (lf 1777875) (lf 1777875)) (lf 139104664461525)) (node (node (lf 1315106069256880132) (lf 954865387127341114) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592315) (lf 936849887092736014) (lf 4362592315) (lf 4362592315)) (lf 1990851) (lf 9445872510601273245884))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 136355548954736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532535098123534404) (lf 9002857874867945439268) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16040943787)) (node (node (lf 13758472331) (lf 3162479) (lf 13758472331) (lf 13758472331)) (node (lf 16443187365) (lf 116012436930622) (lf 16443187365) (lf 16443187365)) (node (lf 1504245711217672206) (lf 1153052358302613552) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 141303419363537)) (node (node (lf 10330428896601853558792) (lf 13423108168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 936826797213990924) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 1153052362060709992) (lf 5973286937) (lf 5973286937)) (lf 1117028513516142774)) (node (node (lf 12282290311) (lf 16644407416) (lf 12282290311) (lf 12282290311)) (node (lf 35738356228145) (lf 114359947919380) (lf 35738356228145) (lf 35738356228145)) (lf 15638241477) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 1071972719187050508) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 8781505954281794551846) (lf 119311039013001) (lf 119311039013001)) (lf 139104127639725)) (node (node (lf 3288440841) (lf 3375481) (lf 3288440841) (lf 3288440841)) (node (lf 34638307680295) (lf 936830095480487944) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 1071971072872398904) (lf 132505178595533) (lf 132505178595533)) (lf 9445818464106941382832)) (node (node (lf 14832378005) (lf 1116987275789402136) (lf 14832378005) (lf 14832378005)) (node (lf 1126004373065261226) (lf 1153019370537369612) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 2056403) (lf 9187586568371679461560)) (node (node (lf 15637815461) (lf 16643981358) (lf 15637815461) (lf 15637815461)) (node (lf 141300197695665) (lf 114360350670886) (lf 141300197695665) (lf 141300197695665)) (lf 16577798375) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (node (lf 16174686381) (lf 140751649669156) (lf 16174686381) (lf 16174686381)) (node (lf 1679437) (lf 1153029268155433002) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 1243006692703223812) (lf 3473791) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 7010591510958326464662) (lf 7010555456314998652936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 1153049060572987452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528306045013)) (node (node (lf 12751913102) (lf 131951596797976) (lf 12751913102) (lf 12751913102)) (node (lf 12685107373) (lf 1153055654421626892) (lf 12685107373) (lf 12685107373)) (lf 942183) (lf 68727329366077)) (node (node (lf 10994520702000933650442) (lf 105565599039546) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 55531042086981) (lf 140749435043890) (lf 55531042086981) (lf 55531042086981)) (lf 13282160193960349040712) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 138551887888456) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503794375) (lf 140753327358060) (lf 15503794375) (lf 15503794375)) (lf 1925227)) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 12416606357) (lf 140751649767472) (lf 12416606357) (lf 12416606357)) (node (lf 130306960629957) (lf 7231979457584931782704) (lf 130306960629957) (lf 130306960629957)) (lf 62129856913457)) (node (node (lf 10268893319) (lf 12215148598) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 1153025967338799112) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 1153049061109858372) (lf 1728711) (lf 1728711)) (lf 9298276040563618513108)) (node (node (lf 15369347237) (lf 954868685662224448) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148527) (lf 8707709957593427836942) (lf 34638576148527) (lf 34638576148527)) (lf 7315726437) (lf 210014640652350))) (node (node (node (lf 2483134469) (lf 3277117) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 828737103797354504) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614661) (lf 936856485638996004) (lf 114912455614661) (lf 114912455614661)) (lf 1941613)) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443023509) (lf 17181573203) (lf 16443023509) (lf 16443023509)) (node (lf 114912858300615) (lf 1153024870645727282) (lf 114912858300615) (lf 114912858300615)) (lf 132507057856721)) (node (node (lf 10330573028832560988168) (lf 13826023502) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576050203) (lf 792721504743063564) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 1153055660998295662) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466033208)) (node (node (lf 11879637157) (lf 12482723886) (lf 11879637157) (lf 11879637157)) (node (lf 1441187619047702576) (lf 7010555462912068419604) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906676901) (lf 3252619))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 61027123585063) (lf 950362884998135822) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 1153049059096592422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057823917)) (node (node (lf 149536802717704) (lf 3506553) (lf 149536802717704) (lf 149536802717704)) (node (lf 93696104730989123407757334) (lf 1062937482117349384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131955422773452) (lf 1153052358839484472) (lf 131955422773452) (lf 131955422773452)) (lf 111830139851395719213236274)) (node (node (lf 14832279693) (lf 7084369463003828371480) (lf 14832279693) (lf 14832279693)) (node (lf 173727132655674) (lf 8707709956493916209164) (lf 173727132655674) (lf 173727132655674)) (lf 6241820749) (lf 1024123)) (node (node (lf 12416589961) (lf 102266795671606) (lf 12416589961) (lf 12416589961)) (node (lf 9445602264933595545760) (lf 846770199171924010) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040911047) (lf 3408145))) (node (node (node (lf 1677795335) (lf 3473749) (lf 1677795335) (lf 1677795335)) (node (lf 1466419) (lf 140751649685542) (lf 1466419) (lf 1466419)) (node (lf 51132458639373) (lf 140751448391722) (lf 51132458639373) (lf 51132458639373)) (lf 7449960527)) (node (node (lf 10268876947) (lf 10939990040) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 6789203534629336137736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1153052359107919932) (lf 134704470204565) (lf 134704470204565)) (lf 13724936101522781798484)) (node (node (lf 12953329817) (lf 100067101294638) (lf 12953329817) (lf 12953329817)) (node (lf 1581245) (lf 6272631653468280750094) (lf 1581245) (lf 1581245)) (lf 1892581) (lf 14020088513050138345532)) (node (node (lf 102815948431499) (lf 116560715481146) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115943859833552900) (lf 1098979474886524984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136905372803303) (lf 3260709))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 112163071557696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125907571875973) (lf 1062952876890751036) (lf 125907571875973) (lf 125907571875973)) (lf 15638257865)) (node (node (lf 10268778629) (lf 3359067) (lf 10268778629) (lf 10268778629)) (node (lf 12550856883) (lf 950363986388828202) (lf 12550856883) (lf 12550856883)) (node (lf 130306155323595) (lf 1153019372953288752) (lf 130306155323595) (lf 130306155323595)) (lf 132507192090831)) (node (node (lf 1253525) (lf 1409059) (lf 1253525) (lf 1253525)) (node (lf 66524279136281) (lf 7231952413996934955016) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002017000365523092) (lf 1062963874020294718) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549875)) (node (node (lf 1351843) (lf 131952938975278) (lf 1351843) (lf 1351843)) (node (lf 1548461) (lf 936842190511226894) (lf 1548461) (lf 1548461)) (lf 1925351) (lf 141304224653533))) (node (node (node (lf 1204363) (lf 3277107) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 131955220676686) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486430125394151096454) (lf 1153014974101405732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449960491)) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 12013838485) (lf 140751649833016) (lf 12013838485) (lf 12013838485)) (node (lf 8117504253868195217548) (lf 1153029268558086192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192107241)) (node (node (lf 1499287) (lf 13087752250) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 1071971069651173384) (lf 16711688377) (lf 16711688377)) (node (lf 2023575) (lf 1071984268622545000) (lf 2023575) (lf 2023575)) (lf 974951)) (node (node (lf 1368103) (lf 13691617356) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 1153029266276384782) (lf 12953575611) (lf 12953575611)) (lf 7315693637) (lf 141303956250817))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 1044951121154342920) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013061) (lf 1153051257985663012) (lf 119311039013061) (lf 119311039013061)) (lf 110016824881924623630630988)) (node (node (lf 9961593105863866925062) (lf 3359091) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1098981675520786580) (lf 6789032397843495747592) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 131405532717199) (lf 1153052358436831282) (lf 131405532717199) (lf 131405532717199)) (lf 141303419314385)) (node (node (lf 6789122479188201341064) (lf 16644595832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 1153011673955860492) (lf 138001394393267) (lf 138001394393267)) (lf 1007699) (lf 141303956283625)) (node (node (lf 11879637129) (lf 13422362670) (lf 11879637129) (lf 11879637129)) (node (lf 106115691323553) (lf 140751448211476) (lf 106115691323553) (lf 106115691323553)) (lf 7449944167) (lf 3416479))) (node (node (node (lf 4765048839) (lf 3424585) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 950352989795991572) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 1153019372550635562) (lf 5302231115) (lf 5302231115)) (lf 130307497500845)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 1153011673687425032) (lf 135802505339063) (lf 135802505339063)) (node (lf 942163) (lf 8707746011679214305340) (lf 942163) (lf 942163)) (lf 16577880243)) (node (node (lf 10805764239) (lf 105563317338136) (lf 10805764239) (lf 10805764239)) (node (lf 12953559227) (lf 8781532961585907662860) (lf 12953559227) (lf 12953559227)) (lf 1810645) (lf 16980599027)) (node (node (lf 1044936280432230564) (lf 113261912113206) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 581699) (lf 828759099197292592) (lf 581699) (lf 581699)) (lf 1908841) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 136352327729216) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412670170696942895236) (lf 140750643003460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835899593)) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 16308986035) (lf 1062965521945559082) (lf 16308986035) (lf 16308986035)) (node (lf 130305886871693) (lf 1153022671488221232) (lf 130305886871693) (lf 130305886871693)) (lf 1080995317913796814)) (node (node (lf 14295441557) (lf 131952938975299) (lf 14295441557) (lf 14295441557)) (node (lf 1405189058262908952) (lf 8781478916191355863048) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 581655) (lf 1153049060707205182) (lf 581655) (lf 581655)) (lf 16980582645)) (node (node (lf 1351717) (lf 12215222326) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1153018271159943182) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 9445872513900345000124))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 136353669906516) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259986953) (lf 1153019372147982372) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059)) (node (node (lf 5167489029) (lf 3244397) (lf 5167489029) (lf 5167489029)) (node (lf 12685090965) (lf 1071972722408276028) (lf 12685090965) (lf 12685090965)) (node (lf 8707854109071898083468) (lf 140751448440880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419363561)) (node (node (lf 31337759301641) (lf 12885450816) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638710399019) (lf 1153051256106614792) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 140753461969006) (lf 8120901717) (lf 8120901717)) (lf 16712130743)) (node (node (lf 10847144907794593103878) (lf 1080980470345105492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 1153051256509267982) (lf 1581121) (lf 1581121)) (lf 6778560549) (lf 141304157569216))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 950352989259120652) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 1153019372282200102) (lf 119310502109321) (lf 119310502109321)) (lf 13429788193594314358860)) (node (node (lf 1006739465) (lf 3309941) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930791) (lf 6789041405042750504968) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071971074416623758) (lf 8560145035292481929272) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9445818464107210014896)) (node (node (lf 7969822190145161560200) (lf 819749700382408728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260109995) (lf 1153014972490792972) (lf 138001260109995) (lf 138001260109995)) (lf 1810635) (lf 141303956054201)) (node (node (lf 15637733513) (lf 14227767342) (lf 15637733513) (lf 15637733513)) (node (lf 106115557105825) (lf 114360216453156) (lf 106115557105825) (lf 106115557105825)) (lf 7986798631) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 17181597856) (lf 7583834161) (lf 7583834161)) (node (lf 15772278987) (lf 1153025969620500522) (lf 15772278987) (lf 15772278987)) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 936842190108573704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 1071971073140834364) (lf 1728659) (lf 1728659)) (lf 66528306159701)) (node (node (lf 10738647182) (lf 113259898847256) (lf 10738647182) (lf 10738647182)) (node (lf 12685107373) (lf 1153049057351761932) (lf 12685107373) (lf 12685107373)) (lf 843877) (lf 16846250171)) (node (node (lf 1044936280432214152) (lf 131953610063926) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613893) (lf 846774597218435122) (lf 1613893) (lf 1613893)) (lf 62129454227529) (lf 3408153)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 116561655005256) (lf 95119232770189) (lf 95119232770189)) (node (lf 6912860231) (lf 134154378543220) (lf 6912860231) (lf 6912860231)) (lf 16175145161)) (node (node (lf 2885804043) (lf 3195235) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 140751649718314) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306960662733) (lf 8707709976285125509168) (lf 130306960662733) (lf 130306960662733)) (lf 1974385)) (node (node (lf 3691192343) (lf 131954482479150) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 8707709954294892953608) (lf 16711622839) (lf 16711622839)) (node (lf 1777863) (lf 1071971073677705284) (lf 1777863) (lf 1777863)) (lf 16980549861)) (node (node (lf 1315106069256880132) (lf 12483657786) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356211759) (lf 8781478919489890746382) (lf 35738356211759) (lf 35738356211759)) (lf 1990819) (lf 210014909153390))) (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 138554572243056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101460469257547055112) (lf 1153024869706203172) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16846250155)) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 16443187349) (lf 140751649882174) (lf 16443187349) (lf 16443187349)) (node (lf 1504262753983479822) (lf 1153055656837546032) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 141303419363505)) (node (node (lf 10330573011789929414664) (lf 13423370312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064422427) (lf 1152999579327774732) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901657) (lf 1153055660595642472) (lf 8120901657) (lf 8120901657)) (lf 2039929)) (node (node (lf 15503646887) (lf 16912842876) (lf 15503646887) (lf 15503646887)) (node (lf 35738222010417) (lf 1062937482922655764) (lf 35738222010417) (lf 35738222010417)) (lf 15638241445) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585067) (lf 140751649472524) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035209) (lf 1153025969352065062) (lf 128107132035209) (lf 128107132035209)) (lf 130307900154029)) (node (node (lf 149534520999944) (lf 3408249) (lf 149534520999944) (lf 149534520999944)) (node (lf 30239992635415) (lf 792721504474628104) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178595529) (lf 140751448506424) (lf 132505178595529) (lf 132505178595529)) (lf 9445818463007429755056)) (node (node (lf 12684894349) (lf 819738698689396760) (lf 12684894349) (lf 12684894349)) (node (lf 1126003273486450858) (lf 936849886958518284) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 2056395) (lf 9445854497302006923448)) (node (node (lf 12416491657) (lf 16912449582) (lf 12416491657) (lf 12416491657)) (node (lf 141300197630113) (lf 140748629737510) (lf 141300197630113) (lf 141300197630113)) (lf 15638257863) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607917) (lf 950352991003951142) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551710789) (lf 1044949474168602666) (lf 59928551710789) (lf 59928551710789)) (lf 7584211023)) (node (node (lf 1243039678052057092) (lf 3539327) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 936845488643506184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 8781713131959281877052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329300565)) (node (node (lf 1319065) (lf 136349643374616) (lf 1319065) (lf 1319065)) (node (lf 139100906021037) (lf 114359947870222) (lf 139100906021037) (lf 139100906021037)) (lf 942187) (lf 68727329235005)) (node (node (lf 10994736881380318601250) (lf 109963645616186) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734412128261) (lf 846777895753318456) (lf 46734412128261) (lf 46734412128261)) (lf 13282196222757368004680) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 113263388508236) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 140753461575790) (lf 13490512007) (lf 13490512007)) (lf 7449976939)) (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 16443187379) (lf 116012436832306) (lf 16443187379) (lf 16443187379)) (node (lf 121509793800333) (lf 936853187909369904) (lf 121509793800333) (lf 121509793800333)) (lf 62129722695729)) (node (node (lf 12282175639) (lf 13087719478) (lf 12282175639) (lf 12282175639)) (node (lf 16711688377) (lf 936856483759947784) (lf 16711688377) (lf 16711688377)) (node (lf 2023635) (lf 1153051260133146692) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 1351813) (lf 12886310976) (lf 1351813) (lf 1351813)) (node (lf 4228341815) (lf 1153024868229808142) (lf 4228341815) (lf 4228341815)) (lf 7852597349) (lf 1720442135784570942))) (node (node (node (lf 4630618117) (lf 3309885) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994347) (lf 950360685572194312) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595147973) (lf 1153029267752779812) (lf 128106595147973) (lf 128106595147973)) (lf 62129722712141)) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 846777896962130068) (lf 17181597904) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 131405666967755) (lf 1153025970157371442) (lf 131405666967755) (lf 131405666967755)) (lf 132507057856689)) (node (node (lf 10330573028832560971784) (lf 14228676692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 67624193450027) (lf 828750301762093068) (lf 67624193450027) (lf 67624193450027)) (lf 16711885001) (lf 13872496543862660726840)) (node (node (lf 12416508069) (lf 1135009369000722478) (lf 12416508069) (lf 12416508069)) (node (lf 1441187619047669808) (lf 1153018271562596372) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547845) (lf 3285391))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 1044951121556996110) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 1153051258119880742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091597)) (node (node (lf 149536802701320) (lf 3539321) (lf 149536802701320) (lf 149536802701320)) (node (lf 105015777091763) (lf 140748226887688) (lf 105015777091763) (lf 105015777091763)) (node (lf 131955422773448) (lf 1153055657374416952) (lf 131955422773448) (lf 131955422773448)) (lf 16577896691)) (node (node (lf 103364831641740) (lf 7822239225953552613400) (lf 103364831641740) (lf 103364831641740)) (node (lf 1423205656265465914) (lf 1153024868095590412) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 8389369941) (lf 8389615675)) (node (node (lf 15637881009) (lf 105565330604086) (lf 15637881009) (lf 15637881009)) (node (lf 9445602264933595480224) (lf 855777398426681386) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040911015) (lf 3440913))) (node (node (node (lf 4899151881) (lf 3490133) (lf 4899151881) (lf 4899151881)) (node (lf 11289668611578869858322) (lf 950356289807319082) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 59928551661581) (lf 1153049059365027882) (lf 59928551661581) (lf 59928551661581)) (lf 7449960495)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 936846588155150344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1153055657642852412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936103172250566740)) (node (node (lf 303139) (lf 102266124582958) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 1153011674090078222) (lf 16980123837) (lf 16980123837)) (lf 1925349) (lf 141304224768245)) (node (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111747322053) (lf 140749837697080) (lf 117111747322053) (lf 117111747322053)) (lf 132506789404873) (lf 3309861))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 113262583201856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 140750106132540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905372803301)) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 950367284923760682) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 936849889374437424) (lf 114912724082829) (lf 114912724082829)) (lf 132507192058063)) (node (node (lf 14295441557) (lf 1409187) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 936849886690082824) (lf 66524816023577) (lf 66524816023577)) (node (lf 974937) (lf 1071971073275052094) (lf 974937) (lf 974937)) (lf 16443662549)) (node (node (lf 1368227) (lf 136350985551918) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 7231916388498450808846) (lf 16980091053) (lf 16980091053)) (lf 1990887) (lf 141304224653501))) (node (node (node (lf 1335435) (lf 3326259) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 136353267253326) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 7010555471708161441828) (lf 1646665) (lf 1646665)) (lf 16040960235)) (node (node (lf 909820592747806859) (lf 3342697) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16443138213) (lf 950367286131720252) (lf 16443138213) (lf 16443138213)) (node (lf 8707800064226900869260) (lf 1044949474571255856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419363565)) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 1098992667415445512) (lf 16711622809) (lf 16711622809)) (node (lf 1108004269683425430) (lf 140753059315816) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 974903)) (node (node (lf 56628540203047) (lf 1080976072298594380) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 1071971070053826574) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 141304157634800))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 1062965519663857672) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 1153052357497307172) (lf 128107132035269) (lf 128107132035269)) (lf 13429788193594314408036)) (node (node (lf 13892706443) (lf 3178869) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 7231754255613330292744) (lf 1499191) (lf 1499191)) (node (lf 1071971074416656582) (lf 8560136028093227171896) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141303419314353)) (node (node (lf 7969822190145161576596) (lf 16912449571) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276715) (lf 936839991353720844) (lf 105015911276715) (lf 105015911276715)) (lf 1007691) (lf 141303956283609)) (node (node (lf 15637815463) (lf 13690830894) (lf 15637815463) (lf 15637815463)) (node (lf 141300197744817) (lf 1153049057888632852) (lf 141300197744817) (lf 141300197744817)) (lf 7047274567) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 140751649538068) (lf 4362477615) (lf 4362477615)) (node (lf 13893214411) (lf 1153022671085568042) (lf 13893214411) (lf 13893214411)) (lf 139104127393965)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 6789149491433807593480) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 1153029269363392572) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 12819112087) (lf 9298023787849274884120) (lf 12819112087) (lf 12819112087)) (node (lf 106115557187757) (lf 1153029266142167052) (lf 106115557187757) (lf 106115557187757)) (lf 16980353229) (lf 16980599019)) (node (node (lf 1044931881714614408) (lf 116560447045686) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1614019) (lf 846773497706807344) (lf 1614019) (lf 1614019)) (lf 66528037642343) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 138551351017536) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 127557308776552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712016101)) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 1071972721200316458) (lf 16308920467) (lf 16308920467)) (node (lf 121510062301381) (lf 7010609521500759752752) (lf 121510062301381) (lf 121510062301381)) (lf 131957436268750)) (node (node (lf 1220741) (lf 107215269134382) (lf 1220741) (lf 1220741)) (node (lf 1405189058732695576) (lf 9002839845076273135624) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 974871) (lf 1153051259730493502) (lf 974871) (lf 974871)) (lf 16712114405)) (node (node (lf 160531180961796) (lf 1116992774689718326) (lf 160531180961796) (lf 160531180961796)) (node (lf 35738356244535) (lf 8781451897892126474254) (lf 35738356244535) (lf 35738356244535)) (lf 1925315) (lf 9445872513899808129212))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 138552693194836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 1153022670682914852) (lf 57730333745221) (lf 57730333745221)) (lf 16846282987)) (node (node (lf 1207006482449645572) (lf 3309933) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443220153) (lf 140750105501756) (lf 16443220153) (lf 16443220153)) (node (lf 1695823) (lf 1153049059767681072) (lf 1695823) (lf 1695823)) (lf 132507192074449)) (node (node (lf 31337759285257) (lf 13087801408) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399003) (lf 1153052355618258952) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385241) (lf 140753864622196) (lf 5973385241) (lf 5973385241)) (lf 16577880247)) (node (node (lf 10847144912192639614982) (lf 1117009267364134996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356260921) (lf 1153052356020912142) (lf 35738356260921) (lf 35738356260921)) (lf 15906709733) (lf 141303889133760))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 34637770743847) (lf 1044951121422778380) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595131529) (lf 8707709970787567370278) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091627)) (node (node (lf 3288457229) (lf 3342709) (lf 3288457229) (lf 3288457229)) (node (lf 31339772698647) (lf 936826796945555464) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071970524325265550) (lf 1153025970560024632) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8892402629997261095088)) (node (node (lf 10805747853) (lf 954857689203769368) (lf 10805747853) (lf 10805747853)) (node (lf 855787295844221098) (lf 936845488911941644) (lf 855787295844221098) (lf 855787295844221098)) (lf 2056413) (lf 9445854497302812360888)) (node (node (lf 12416589989) (lf 1135023662652096558) (lf 12416589989) (lf 12416589989)) (node (lf 141300197728433) (lf 140748495519780) (lf 141300197728433) (lf 141300197728433)) (lf 6912794663) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667154990) (lf 950352990869733412) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 13893197963) (lf 936856486041649194) (lf 13893197963) (lf 13893197963)) (lf 9298240007368015970476)) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968418983) (lf 1153014972222357512) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 140751448539196) (lf 1744981) (lf 1744981)) (lf 68727329415253)) (node (node (lf 12751995030) (lf 116558433779736) (lf 12751995030) (lf 12751995030)) (node (lf 1548475) (lf 1153051256375050252) (lf 1548475) (lf 1548475)) (lf 876645) (lf 1135045111048913082)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 855781796473192498) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642313) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 131954818023496) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 17181573280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016073)) (node (node (lf 2885902347) (lf 3228003) (lf 2885902347) (lf 2885902347)) (node (lf 12685090995) (lf 116012436815920) (lf 12685090995) (lf 12685090995)) (node (lf 121510062301325) (lf 8781496952580097933360) (lf 121510062301325) (lf 121510062301325)) (lf 62129856946281)) (node (node (lf 10268893331) (lf 136350381572142) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 1153024867827154952) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 140751448604740) (lf 2023641) (lf 2023641)) (lf 16980549845)) (node (node (lf 1315106069256880132) (lf 1080966176693944378) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592311) (lf 1153022669206519822) (lf 4362592311) (lf 4362592311)) (lf 8929278100447367282850) (lf 210014909153342))) (node (node (node (lf 4630585349) (lf 3195197) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 138555109113976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532535098123534344) (lf 8781505953182282924068) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 15772246187)) (node (node (lf 13758472325) (lf 3342703) (lf 13758472325) (lf 13758472325)) (node (lf 12684927125) (lf 140751649931332) (lf 12684927125) (lf 12684927125)) (node (lf 1504262753983447054) (lf 1153022671622438962) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 132507191877809)) (node (node (lf 10330573028832560988180) (lf 13691543628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 67624059232299) (lf 6051198665889813790732) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 1153052362329145452) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 15503515783) (lf 12214255662) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 7231862348601457147924) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443613413) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 950352989393338382) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769540) (lf 1071971071664439334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091621)) (node (node (lf 1225005487863463944) (lf 3424633) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 34638307581975) (lf 828750301493657608) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579145) (lf 1153049060304551992) (lf 132505178579145) (lf 132505178579145)) (lf 1990771)) (node (node (lf 14832377997) (lf 10200924184) (lf 14832377997) (lf 14832377997)) (node (lf 1548349) (lf 1153022669072302092) (lf 1548349) (lf 1548349)) (lf 137453719142602) (lf 9445854496202495295672)) (node (node (lf 15637880997) (lf 1135043453861691438) (lf 15637880997) (lf 15637880997)) (node (lf 7121298999747529801888) (lf 792727003643379754) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15638257831) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817457) (lf 950356289538883622) (lf 16174817457) (lf 16174817457)) (node (lf 42336231399437) (lf 1062963872678117418) (lf 42336231399437) (lf 42336231399437)) (lf 7584210991)) (node (node (lf 1243039678253408260) (lf 1597475) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076653869361651925142) (lf 8781442887394336833544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 9003074060844199149628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724936103172250681444)) (node (node (lf 1581217) (lf 138548666662936) (lf 1581217) (lf 1581217)) (node (lf 16980091067) (lf 140748226936846) (lf 16980091067) (lf 16980091067)) (lf 942147) (lf 14020088513050675347548)) (node (node (lf 10994736874783047434250) (lf 112162668904506) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 97926681079912863791333380) (lf 114361558630456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282196226605860044872) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 131955086458956) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503843527) (lf 140753864228980) (lf 15503843527) (lf 15503843527)) (lf 8255283307)) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 12685041829) (lf 140751649783858) (lf 12685041829) (lf 12685041829)) (node (lf 130305886822541) (lf 8560145030894435418160) (lf 130305886822541) (lf 130305886822541)) (lf 1657386792662171696)) (node (node (lf 1237139) (lf 12482723875) (lf 1237139) (lf 1237139)) (node (lf 1515673) (lf 1153029265873731592) (lf 1515673) (lf 1515673)) (node (lf 1728663) (lf 1153052359644790852) (lf 1728663) (lf 1728663)) (lf 991351)) (node (node (lf 1876133) (lf 1080969475228827712) (lf 1876133) (lf 1876133)) (node (lf 4228341807) (lf 936853185627668494) (lf 4228341807) (lf 4228341807)) (lf 7047258181) (lf 141304224751857))) (node (node (node (lf 2483200005) (lf 3326269) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 950363984107126792) (lf 26941189349391) (lf 26941189349391)) (node (lf 110514274869385) (lf 1071971071530221604) (lf 110514274869385) (lf 110514274869385)) (lf 68726792478797)) (node (node (lf 3154239499) (lf 3482023) (lf 3154239499) (lf 3154239499)) (node (lf 1098981675520901284) (lf 140753059340392) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 114912858300559) (lf 1153029268692303922) (lf 114912858300559) (lf 114912858300559)) (lf 141303419347153)) (node (node (lf 88520954912905) (lf 16107462768) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559987) (lf 114359947853836) (lf 105016045559987) (lf 105016045559987)) (lf 14564270233) (lf 141303956300021)) (node (node (lf 11208532105) (lf 927847081589604398) (lf 11208532105) (lf 11208532105)) (node (lf 106115691421873) (lf 8707709960891962720276) (lf 106115691421873) (lf 106115691421873)) (lf 16443547813) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 1062965520066510862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 1153052357631524902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091565)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 6789140484234552836104) (lf 101717107957927) (lf 101717107957927)) (node (lf 131955422757064) (lf 8707718990081450033212) (lf 131955422757064) (lf 131955422757064)) (lf 16846332147)) (node (node (lf 120958896832660) (lf 100065759117336) (lf 120958896832660) (lf 120958896832660)) (node (lf 1423205656265465914) (lf 936853185493450764) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 8389369933) (lf 1007731)) (node (node (lf 15637815433) (lf 9298023804341949300790) (lf 15637815433) (lf 15637815433)) (node (lf 9445602263833815416992) (lf 114360619106346) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16577781927) (lf 3457297))) (node (node (node (lf 9740205143286557491204) (lf 3359063) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920815357227327522) (lf 950357389318963242) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12249124504285601153092) (lf 1153052357899960362) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7449927727)) (node (node (lf 1220755) (lf 107215270019136) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 1153019370268934152) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 936856487383826494) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104933028083)) (node (node (lf 319523) (lf 105564659515438) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 936839991487938574) (lf 12953559213) (lf 12953559213)) (lf 1990885) (lf 141304224768237)) (node (node (lf 129204227498123) (lf 136351925076026) (lf 129204227498123) (lf 129204227498123)) (node (lf 125907840344261) (lf 855787294031331388) (lf 125907840344261) (lf 125907840344261)) (lf 16175145191) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 1053944578863022218) (lf 116561118134336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7822338331541218279556) (lf 114361961283646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132506789388489)) (node (node (lf 13490135177) (lf 3440987) (lf 13490135177) (lf 13490135177)) (node (lf 16308953267) (lf 116012436766762) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 8560118009296671146032) (lf 130305886871749) (lf 130305886871749)) (lf 1080995317913796814)) (node (node (lf 10268876933) (lf 1409091) (lf 10268876933) (lf 10268876933)) (node (lf 1405158271937331224) (lf 8560117987306438590472) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 729111) (lf 140751448555582) (lf 729111) (lf 729111)) (lf 139104933028069)) (node (node (lf 1400995) (lf 864791195556511798) (lf 1400995) (lf 1400995)) (node (lf 2072765) (lf 936845489046159374) (lf 2072765) (lf 2072765)) (lf 1892547) (lf 9445872513900345131228))) (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 138552290541646) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 8781442902787499622436) (lf 57729259987013) (lf 57729259987013)) (lf 16846266603)) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 16443138197) (lf 116012436914236) (lf 16443138197) (lf 16443138197)) (node (lf 8707854109071898132620) (lf 1062963873080770608) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107217)) (node (node (lf 1253401) (lf 12885426211) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 140751448113160) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1071986467645800556) (lf 1777753) (lf 1777753)) (lf 16712130803)) (node (node (lf 10846928735012479320070) (lf 13825835086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819325111) (lf 140751448162318) (lf 12819325111) (lf 12819325111)) (lf 7852564549) (lf 1157563659344281792))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994319) (lf 1071972718918615048) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 1153014974235623462) (lf 114912455598217) (lf 114912455598217)) (lf 13429734148749317144652)) (node (node (lf 13892706439) (lf 3195253) (lf 13892706439) (lf 13892706439)) (node (lf 34638441930803) (lf 936825697433911304) (lf 34638441930803) (lf 34638441930803)) (node (lf 936862535504150670) (lf 8707709980683172020280) (lf 936862535504150670) (lf 936862535504150670)) (lf 132506789224625)) (node (node (lf 7969822186296669536392) (lf 16912449603) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610995) (lf 1153012773467504652) (lf 138001528610995) (lf 138001528610995)) (lf 12765696388744587329562) (lf 141303956185305)) (node (node (lf 12416508041) (lf 13825065006) (lf 12416508041) (lf 12416508041)) (node (lf 141300197744801) (lf 1153051256911921172) (lf 141300197744801) (lf 141300197744801)) (lf 7047274535) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 116009886548010) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772262603) (lf 8707709972986590625834) (lf 15772262603) (lf 15772262603)) (lf 9298240007368016167116)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 936839991085285384) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 1044949475376562236) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 12819112079) (lf 109961363914776) (lf 12819112079) (lf 12819112079)) (node (lf 12953559227) (lf 1071971069919608844) (lf 12953559227) (lf 12953559227)) (lf 1810637) (lf 16980598971)) (node (node (lf 1044936279761125512) (lf 9150539923744552026166) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630403) (lf 114361021759536) (lf 1630403) (lf 1630403)) (lf 62129454243913) (lf 3293461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 112163608428616) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 129756332032108) (lf 1630279) (lf 1630279)) (lf 136905372803273)) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 1098994318964588586) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306155323589) (lf 7231970450385677025328) (lf 130306155323589) (lf 130306155323589)) (lf 131957436235982)) (node (node (lf 1745045) (lf 1335342) (lf 1745045) (lf 1745045)) (node (lf 1515703) (lf 1153022668803866632) (lf 1515703) (lf 1515703)) (node (lf 12618104419557378146326) (lf 1153052359242137662) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16712114389)) (node (node (lf 160535408844834) (lf 864793394579767354) (lf 160535408844834) (lf 160535408844834)) (node (lf 35738356244527) (lf 1153019370671587342) (lf 35738356244527) (lf 35738356244527)) (lf 1925283) (lf 9335178535360133824700))) (node (node (node (lf 872488965) (lf 3211577) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 9298276022413756923988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 8707709969688055742500) (lf 57729259970569) (lf 57729259970569)) (lf 16040943819)) (node (node (lf 11610988683) (lf 3342701) (lf 11610988683) (lf 11610988683)) (node (lf 12416491669) (lf 140751649865788) (lf 12416491669) (lf 12416491669)) (node (lf 1504262753983479878) (lf 1153051258790969392) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 132507192074417)) (node (node (lf 48932092846101) (lf 1080971125838446656) (lf 48932092846101) (lf 48932092846101)) (node (lf 67624193466427) (lf 1153055654153191432) (lf 67624193466427) (lf 67624193466427)) (node (lf 8120901705) (lf 1153051262549065832) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 88859811120685952352403462) (lf 16107536496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356260913) (lf 1153055654555844622) (lf 35738356260913) (lf 35738356260913)) (lf 16443580645) (lf 1157563659344281792))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 1062965519932293132) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 1153024869840420902) (lf 128107668971721) (lf 128107668971721)) (lf 132507057873069)) (node (node (lf 3288457225) (lf 3252619) (lf 3288457225) (lf 3288457225)) (node (lf 65424767508519) (lf 1152999579059339272) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858317001) (lf 1153029269094957112) (lf 114912858317001) (lf 114912858317001)) (lf 9445818464107209818288)) (node (node (lf 12684894357) (lf 11543969816) (lf 12684894357) (lf 12684894357)) (node (lf 1126004373065261234) (lf 1153018271025725452) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1728715) (lf 9445854497302812229816)) (node (node (lf 11879620745) (lf 16107044910) (lf 11879620745) (lf 11879620745)) (node (lf 106115288670369) (lf 792724804620124198) (lf 106115288670369) (lf 106115288670369)) (lf 16040927463) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3440975) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 950362886474530852) (lf 12953460909) (lf 12953460909)) (node (lf 8634004080183119200394) (lf 8781532978078582079530) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007367613317292)) (node (node (lf 46730922074117) (lf 3441023) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802505322663) (lf 6789194527430081380360) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 8707908141265799938108) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867093)) (node (node (lf 12751995022) (lf 9298113859841822457880) (lf 12751995022) (lf 12751995022)) (node (lf 16980091067) (lf 1153052355886694412) (lf 16980091067) (lf 16980091067)) (lf 876647) (lf 2072701)) (node (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336097181701) (lf 114361155977266) (lf 42336097181701) (lf 42336097181701)) (lf 13282196226605860044900) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 136352864600136) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893181639) (lf 140753058922600) (lf 13893181639) (lf 13893181639)) (lf 9150666052579048063176)) (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 12416606373) (lf 1071972721602969648) (lf 12416606373) (lf 12416606373)) (node (lf 130306155323533) (lf 1153024870511509552) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946225)) (node (node (lf 1253527) (lf 954863187500105782) (lf 1253527) (lf 1253527)) (node (lf 1581241) (lf 936853185225015304) (lf 1581241) (lf 1581241)) (node (lf 1777815) (lf 9003056050843736145988) (lf 1777815) (lf 1777815)) (lf 16443547861)) (node (node (lf 1417381) (lf 918839888643194944) (lf 1417381) (lf 1417381)) (node (lf 4362592303) (lf 936852086116024334) (lf 4362592303) (lf 4362592303)) (lf 1876069) (lf 210014909087806))) (node (node (node (lf 1409392645) (lf 3244349) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 950352988990685192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532535098123517960) (lf 1153025969217847332) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 9224444023324234301610)) (node (node (lf 13758734477) (lf 3375473) (lf 13758734477) (lf 13758734477)) (node (lf 16443220133) (lf 130856045379694) (lf 16443220133) (lf 16443220133)) (node (lf 12322920480632667160590) (lf 8707709977384637136946) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 141303419347177)) (node (node (lf 84628054252196339615170568) (lf 13691805772) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 7231790286609372577804) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1153055660864077932) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 1035927981061849222) (lf 864793387331960878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047702584) (lf 1153011674492731412) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 950356287928270862) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 140751448358950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057823949)) (node (node (lf 149536802717708) (lf 3449251) (lf 149536802717708) (lf 149536802717708)) (node (lf 93696104730989123407855638) (lf 114359947821064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912791199944) (lf 1153051259327840312) (lf 114912791199944) (lf 114912791199944)) (lf 7852679219)) (node (node (lf 12684796045) (lf 1116976278525034520) (lf 12684796045) (lf 12684796045)) (node (lf 68723839311931) (lf 936852085981806604) (lf 68723839311931) (lf 68723839311931)) (lf 1810525) (lf 2056315)) (node (node (lf 15637717129) (lf 7084387493895012302902) (lf 15637717129) (lf 15637717129)) (node (lf 9445602264933595545776) (lf 801734202898137130) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577847527) (lf 3375377))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 131954281685164) (lf 950362886608748582) (lf 131954281685164) (lf 131954281685164)) (node (lf 59929625468997) (lf 1071971071932874794) (lf 59929625468997) (lf 59929625468997)) (lf 62129856700463)) (node (node (lf 10268876947) (lf 878301993096364056) (lf 10268876947) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 1153018270757289992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 1153051259596275772) (lf 134704738771141) (lf 134704738771141)) (lf 13724918087124272316500)) (node (node (lf 12953329817) (lf 9298275989428408090648) (lf 12953329817) (lf 12953329817)) (node (lf 12953559213) (lf 6125057700878335901710) (lf 12953559213) (lf 12953559213)) (lf 106994141370981130044981282) (lf 14020088513050675216444)) (node (node (lf 10994736881380117200906) (lf 113262180548666) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681115941660810297348) (lf 1062950677867495480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282196226605860028488) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 136353133035596) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893165191) (lf 6272640672762163413028) (lf 13893165191) (lf 13893165191)) (lf 7315742795)) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 12685041813) (lf 116012436881464) (lf 12685041813) (lf 12685041813)) (node (lf 130306960629901) (lf 1153025970023153712) (lf 130306960629901) (lf 130306960629901)) (lf 1657386792662138928)) (node (node (lf 12282159251) (lf 12483584058) (lf 12282159251) (lf 12282159251)) (node (lf 2039993) (lf 1044949471886901256) (lf 2039993) (lf 2039993)) (node (lf 2023623) (lf 1153055658179723332) (lf 2023623) (lf 2023623)) (lf 8121147447)) (node (node (lf 11611185285) (lf 13423181896) (lf 11611185285) (lf 11611185285)) (node (lf 4228309039) (lf 1153025967741452302) (lf 4228309039) (lf 4228309039)) (lf 7047258149) (lf 141304224751809))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 114358336774152) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 140751448342564) (lf 128107132035271) (lf 128107132035271)) (lf 62129722662989)) (node (node (lf 3154239495) (lf 3506545) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675520901268) (lf 140753327775852) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 114912858267791) (lf 140751448457266) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347121)) (node (node (lf 101715631349897) (lf 16107724912) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559979) (lf 140748226920460) (lf 105016045559979) (lf 105016045559979)) (lf 16711884953) (lf 141303956300009)) (node (node (lf 15637733541) (lf 12885426222) (lf 15637733541) (lf 15637733541)) (node (lf 106115691389105) (lf 1153024868632461332) (lf 106115691389105) (lf 106115691389105)) (lf 15369543845) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1071972719321268238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443753096) (lf 936845490925207594) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057627309)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 7231862342004387381256) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 1153025970828460092) (lf 1728595) (lf 1728595)) (lf 16443662515)) (node (node (lf 120958896832652) (lf 102264782405656) (lf 120958896832652) (lf 120958896832652)) (node (lf 173731159187514) (lf 8781505939988143390732) (lf 173731159187514) (lf 173731159187514)) (lf 14832804045) (lf 1007723)) (node (node (lf 15637880969) (lf 109963377180726) (lf 15637880969) (lf 15637880969)) (node (lf 1597507) (lf 140748898172970) (lf 1597507) (lf 1597507)) (lf 15503777959) (lf 3522833))) (node (node (node (lf 10268778631) (lf 3424599) (lf 10268778631) (lf 10268778631)) (node (lf 11289920813158002606098) (lf 950360687853895722) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12249052438445024641036) (lf 1153055656434892842) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7449731119)) (node (node (lf 14295408787) (lf 112161729380387) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558553) (lf 6936804508817045258248) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406036) (lf 1153029269497610302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712114419)) (node (node (lf 352291) (lf 112161729380398) (lf 352291) (lf 352291)) (node (lf 139101174472877) (lf 8781397854696597929998) (lf 139101174472877) (lf 139101174472877)) (lf 1876163) (lf 139105067245805)) (node (node (lf 837764100167843978) (lf 138550948364346) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377215173) (lf 114361827065916) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915977) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p31682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43dc8801101a06a44bf81f68aeb1404592855f15ce05f46c88ad104320734582818311fe07441528b1f15f603841648da50116027c04d8acd158e017c01b845f10021ed43d9881f001e15d413f4da595a22bec07085c702fa290410181ff0b1a18c41938b2304f6207c3da88010352117c12d8059159a00ac0b480e891ff2c840c18013009a01541018ac716361294318847b11fe2c8a6cdc2b716211f9e35f8b268abf2c9c10c855e8c870a9457d450195ce190c28081d1163d1f8e6d187cc8a0308646cd8afb039a2c141658b17053a2c44280877116422c9c2afc3c50fc514060e68b050e6a166c6c88ad10b8e1f9c2f9842511421bec46487bb10aa17bc374855f118e140458d48c787ca01542df84088a0336445688425114208640e68b050e6a1ba452083eb1352140c28085610a6e28d22afcd9115a211c42af8b1b07c200fc1fc455f839a2c141658b171b2229041f280550b7e102c2af84ff0a6e1a4c59383c50f59228627684ef163620d61f280550b7e102a3f3c219039a2c1439a859b1b362bec6c88ad1113a1ed441a88a9118e1bec37a84ed09de15cc58d83e500aa16fc2068471053a1f9c3248b20909f0d1434747e796220d841d58b270fc71afc13b464395ce366c57d8d9115a208640e68b0503a22c7c2cd87350b8e1f8c27684ef16360f9402a85bf081a102c2388425053a17cc588889d11421ed43dd88a910622c9c6d286930d7e1acc5908b230ee2186c32147e395ce074458f85c7039a2c1439a859b0dd236445688a410fce2c6c1f280550b7e1f8c2f785f30d26109420584090abe13fc29b884f061220bc3da88c70df61dbc5938ad707a61eba427c69307561eb459347e382fa226c44e87b10f6a1ffc3f1845f0002213a3f3c1d1163e171c0e68b050e6a166c0be8d9115a200fc3f386930bde226c44e87b10f6a1ffc3f1845f109f001c07947e79b222b4401f81d1163e171c10c81cd160a1cd42cd817d0fce1ec43ff81a91b4a20bc3da88c7109e1bea6d2cb0506120eac13b484f8432366c57d876f109e2c843b88d6b853a2c42427c5b90cd218943158d6a8fcf0f842cd884f113623141fc85ef0df611c4320876f0cda2c823dfc7bf0fcd368e46e88089b3708640e68b05059205f436b8d9115a2038413f881d0f62226c41681d1163e166c39a85c7061217bc1d5869304ed364610c81cd160a366c59085b90372074415a82a305722b9c58f8b1115f62c940be85c70592166c36b8d910ede2c9c35f86690c4a18ac5918aeb04a20cc40d4827d1b43200446f881e9b231b5c0c081cd1b222c126cdc1cd160a0ad415182b916222bec592877103021b5c2d08d91837207445738b1f05921cd437a88c50f621ffc40e845f0fc3001c13f44ab8a2e0be2252c4ab0a96129210ccd91163616fc10e8b2104322c4410d8ac704122bac0cf808f0c42366c56887e115f60a9459285a1164a1dc45688037011e18845208da10c9202b445687d1911a1f426d0c3e508e210242068d9f8a6a36762b184fe8fc300dc1f2808f02fe0cc407081f710121ec43e687e1015a03cc23884ed0819366e310817f055e0a8c15c8b0515f62c9419885a10ee21b5c0fb8809101a1ec43dc8833118a20841ad86f5060209f26c8c21b158e0824575808f043a2c84310817f04322c442d1847b0076366c57d833103ee36444044d9b80760f8415182a515a22c9427780ad07f2364e3e78853919e214a6c8c7b11b25265e0b3815a9313023c056497f84a22c8c4bf86b3164d25fe1268b17011e2b1c10d890184ee0f0c56b48ff92fe2404128825b15d62b3447f809f03fd23fe3188b230c562c8430c897f132e2b9c6c8825915e62c5c1a28afb11fe0e9c4c448ff91fe0b2458281cd03b62b8458f85a50d2a191c0c789a59156268646787f6932f18c431a897f13422c8c3158b210b06240403681b7074e2c5c1248af3038a2c7c34a89a504ea0e5c4cb49a19646132433f89a09b3316946cbc03d0329365631a80a30409364e3e680ac912b1ee444a85769b232b9c480826312fe35b412182451b1f2b34591809f1b1b18c4101466f8b8617ba115c22b0cdb19b42bd866e9b1705fc02f824f035536266698ced075a341a6c0cd811a65361e698873519b1361602e85c70355360e1f0804107f22c942778ad09b0334dc34a8d389aff185c0e885ad046935f61c1819f021a0b0a6bdc5111af3028c2aa4d778dbe16bc38c4d758a2202842aa4d73813e18ac1034d718776235446b88449adf0cc44bd4865917a21926b6cae715e608e45754d6b95d60944591444982fa05ec0bf8c1e8877112421d85249ad318c43454d67868a0a4c2c582069acb162c1004d638c66080a6b0c62f0d0d357e1a98d5d8ed61da42ca445f8b8e06b222cc45f0a2611626adc3e509f216ec206462f8c5e18b42aa4d5988d6155431684cc9aaf14f40a445f791ca21da2fac5f70ad617d26aac9eb0c8227ba6a9c46d099935460c1818503cd353e1d389b49a9b105c23284cf098d352e3b3878e8d1f18c4103468d8d1e160c346414b840618cc31a85548287052c28b81429a9318843224d47823a05c26a2c6510cc216526a1c08708b5350629983030e7134fe18e81469a7b2c8c590869715e534ee04e855495bf05fc129832b03e52b160bd8190805f00bc01c8033158900be5a0802f15bd) (ReplayFast.packedGroup 6 0x14cc00280610a1e1f8443f8afb0f8a0a8c15288ef15a22c942ba8643066a1e5a146c183043207a42d98ae70b922c8c2e585c10ae215bc2b58b05001235b4575817f15e6290416482cb1b1e2bec568829d054a2c4459283b30aea0cd41998df100520a342ca86250c5e2c842ab87710f8607d44048df38f6220cc1b047c380122bac51f80970a8e22143e188ed0f3137c600482191ada2c140f485b30ad615bc2b88ae70b922c8c0c18d8f15a20b2457d829d16220a945928575064e0b14149858b1bc937ae2b2878a8aeb086457983b300122bac0bf857503e62b1c40487b11066226c462835b1ade18946ec866f0df11f8600482191ada2b9c575817f0ade15c42e381f5163e202c40681d50f6a1ee4582880110420b243f081a69bcf0024575817f1ac607d419886211622089c5904dcd901a200c6c5497b832e25ea4bfc58b0d1125ee0458027001208646b68ae715d605fc5798183033a25ec19381f1101220343d887b9106620844bf85710b8217242e38b23163e0754582890b15f60a74152828b16222c942ca83b30c4a0d6c6b7c771164125fe045800915d605fc10c8d6d12f60c9c0f8880b0f6a200457381a91b162b3404c897f16220aa414e8d6e9b1f0a8c1578d6f95f60b24582497f958e0024575817f04322bcc2ba83af06d125ee10c80091ada0cfc5828ae715d605fc4bf8acd00be25ec58882b5056e0a745688b2515f6038436b82c91acb09fc6d081a692f70cfc582800915d625ec3218b1704322bcc1d9897d133b379c56b497f80122bac4bd864306d31eec58b433f80122bac1548297162235bc57d400980122c1410c8af306d20ec458b83b316220cfc0cb81831be207fa1b4c21915e637c41b48b1712fe2b9c0df819704322bcc0c18deb03fe080c315863116461b344ce89830742092c6f08acc92ff0da458b819700122c140c1897f05922bec1a281ff06d22c5c0048b0512fe0b2457d8345058a065c0c180231aca0a4a4bfc21915e637c41b48b17032e0864579818303fe080c3188b23048a25f41d0897886d3065c0048b0504322bcc0c183690f621ffc4bf8ae702fa090416581a9034e172402f8d8e92ff37346f9819704322bcc0c18deb12fe260a6f5c1bf163e065c10c8af303061a6c2808b209bc301b41018583036d373610c8af31be20da43d887ff1bc20024582821915e618ac3188b230d9a09240df8ae702fa0b2c2e481a886d3065c10c8af3030620546f983690d2609b44bfc24912fd0da66f98833033a065c004821915e6060c1b4899d11fa37ac5908d3d0d3618c458f82050b9e165414581bf07162c1457382cb1b9a261a6f5c19d032e060c31582050cd20c9c3b7836f1bd537ce10c8af31be3026c04f8dee86d320cc40a821915e60da46f08631164634f4124826c9bc3065c6f04def959a37b60668ac686d306740cb81830c560814334876f064e0da46f5c35b162137a636983c715ad379e1e38b269bcb2c9c6e7c5cf0d561a226e6c72d05e5242e0be82c904f9002648586310011242e0dd8ae702fa075458f821915e62c8c34c819705520ac414b8b11164a2bec2cd86d7001218ac59086cd0ee2242c6e640098012065c1938183040100266e780090421208e46788368f77059c56b421183762b9c0be82b1055e2c9456886d701c20a02004c1bb15ce086457981830012090c1228acd1646027c31881970405002600482b1164900260dd8ae7103e1ed4400817d03aa2c7c2e381ab00be2b3404f800910461eec44b881d0f6220cc0c1859b0dae15dc30c8203042208545888b211bc71dc41af4de18306080a6efc5c30d3217ba337c76f0cd22c9c34986a50d6e2c8c58f87350cdd377631985549bb7054c56b4dd989da13bc58d8dd787ca375624e840c9ba70f842d384ef07f1126615b8b24890f126424385549ba31ec440e827e8fe3237440e47c78f8e1fc26e7c29715f50f061e083a89197154c25347bf8df203cc3df88ca9b8f11c46e34dcd8c36170c3228577114e2374448479187522c5a3c4c7890a9a1e426e5cac716220864579857506562c5c0668dc995ae059c5664dc789da13bc6e2c40d1635370e1f2840c9b8301cc292485590aa36fe45988c89b7b237c40b4dbb96462b3404f868e9b730ecc1ac48af8f8222ba6dbc8dd0ffd36d66d181f69b67229c3234db18d4a2c9a401c7b9100522662bb87c1113136be31081f29b5b1a4c3444dab8cce36a631386290aa9369e3d38b269b4b18943444d9b95d62bcc6b6823b05ca2c5a6c8c26d0ffe237440a4d639ac607cc563862104522c826b1c08f03e123fe3128b208f67200446f880a843306e410c464386560cdc6b58afa8abf20743d8883306b1140631582028433140459282191b35117e070827a84af093412b8aea8433157c58b8501164a08641948642843308642af88ff15d614045928d6315ce0734582855f162e0b2c2808b2502fa3644568809f159a0744152805f163e2bec22f80e10f65358e0c1835503fe358c152834e84af096412b8d8e92ff080c3188b2291ff0734582855f162e2b9c1658501164a05f46c88ad1049a0cac0e882a5163e2bec2e380e103521ece6d0827a8aeb023c1ac81f11b4620ca2afc501164a157c15b8b11164215d4575862115ce05f46c88ad1039a2c140e882a5163e2bec2e380e105920cc413d881f1042)) (q (ReplayFast.packedGroup 6 0x2baa427cb2316421dc43e1481587c213bc1fb47c5901a1bde46787f703290f0657983c10f8a0c9c16e818900122b8437b81b70392176c58f8b230b3e1a6440a8aeb06820d145888b170492228240ac00915c205ec11f86230f6307cc40688cf0fee063a37bc32700122b840368acd052a2c4440a87f30fee23744678809106e1ec4575823d01261bda3e2c3c105ba2bcc0c4800915c205ec40f884f11fa081c57588ff0b0a1b5436f81b7164a016403681c90b522b3458f8093031e1fcc46e88090fa622440fa87c50c422c8c5908db10d1612b406148ff83120b7440f8293052a007458881b703920c5c2ed8b1f16461a64450879091fb06242c1858b036e007414947c58c46170c3e248cd8c462b7a450c815075e227e3fa8dbd04d9213e16e88218312208240fc189103e208600d8023036e1614149481f8312207c0db801d00da0a4c566858b047a19ba40fc5830bb6081c591823f15d50f06579818915ce0f041218d6d048a09045668b23162e027c42743c1878223743f98814903b0a545884157807a00e45688157158d20560048ae10bea0a6c59247c18b6a0024570802d008200f401c8b1b15a22b1c1f284f91ba917d60bd85a9031d0f065738af303120024570817b0bea0a6414a829b15a22c4459287c1102a2bac3dc832b162e0f0459348199636013c6ec481580122b840bd8b11007a06343fb88cf115616a440c86310c5635bc40a481995e6206456380cd159a027c10348198136081a40acb21164634f43e1c61b0c891f060048ae102f62bcc568803d031a1fdc467883715ce0c9c3dc87b115d517d640487ff03120024570817b058a17d416d81a70b8215ac2b785c9162e0004002805f16462b340c881f50fea2bac46f8631013e205c103834116220ebc6d6826c8f7320243ff81f303e215bc00281aa8f630c9c1a28b17075e0d623aac7f7119e20dc1ac46f782f607c2337c20715d5190e34986668beb0024570817b058a0b740d48ae6893300241468ae087431fcc0048ae1067f00e4146c17b0319086601c81ef82f6167c0ca41d580a6356a004c197074215bc0ea81bb160a0024575821915e612640f7823b051a2c5c1628d9b15f61f0c58883b3067d15ce3e088cc893307540048aeb0742188c59185db0c422c8430c8dad1b62260a1d0c1d5037e2c7c0dd8b0504322bcc3dc85c316460e8458883b30ae6190c1528b170cde0b94193828d09310e863dc85710ad607540df8b1f03762c140048aeb02fe0a7415a82b715f62b4459280e10e6a260414682c5074209fc40e87b11136231437b85f48e9b1d3428a87548f731ee4588829d15f6205414682c50f870024575817f056a0adc5688b2501c21b5c6e887c2902b1ee4588829d15f607540df8b1f00122bac0bf82b5056e2b4459286d70b361f0c3d8880911221f160fa800d0aed1f0e0ea81bb160a06fc58f87350b36226c46285f30def1bdc21288a08f7307540df8b1f03762c1410c8af3076615cc1528b250b361cd43218b1705ca0a3424c83270cde2c8c34c826d0bde20643dac8cf113d19be0ea82e5051a06ec58281bf163e2c9439a81830bb625f44c281b7003a0a4c2c586e31b5a1d343d18982851b07540048aeb04322bcc0c1828c8c870024575821915e608ec32184988ae7086457981d503762c141d9835500122bac57d8331093208ec19f8b168933067410c8af303aa06ec58283b3037e2c7c0048aeb02fe07cc40487b1102a20cc136835b0d261a6434d876f16462c843128668867f06740ea81bf00122bac10c8af3030608fc11e8b23159a176c03681b7067e263c1d089951b6237a21d0c1d500122bac10c8af3047e2c8c2ed81bf163e1a6c47f8dac867f0e8447e8d5e851b08fc11e8b23044f2b342ed821180da06da0eac227052e2bec0cb81d5101a1ee44108227001208646b6833f064e08420eacae7044e075458f85c7001208646b68aeb0cde0a34193833e851b05fc0f981f10ae6001400581ab1b420a02113c009043235b45738aeb02fe2c14146822715f60b240d488010f6a202c40f849916220cc4485857303e512660048aeb02fe0ad456880e104fe1b5c24c466f80122bac0bf8d631bce0cc40478b11044a2b1a113c28d160a002410c8d6d15ce2bac0bf87c3162e0b2c0d488010f6a202c3378d6306562c441128227158e2c84047862103e919be0048aeb02fe2b9c10c8d6d051a2c143e18b17059606a440087b510161ffc3d8889b10662bcc1d881e90b660a74152864316222c940f98daf06b615b430c866f16411f0e10c8b0515e61f0c1468009043235b45738aeb053a2c441528b250f8a2c8431087711be61f823e2c21903d21f14416c5cf0c4a1a8c34447c5832e0a3410c81e90b662c144bd80091ada2b9c575817f15e6290459186230f8a0a743f087b1102a09b44ce8d3d03360a8c1528ad1164a372c6ec80b91332159c24e85028fc305fc3ff8809035600140fa47c584322bcc3e1c3b31ad515d61d9826c851b065c0cd8571043200246b68ae715d605fc146857516220a7415a8afb15a21f8407080051ac915d614682190ade2c140048d6d15d605fc57983b30aea07cc3218b1712fa0e944bc457584322bcc58283b3051a07a42d98ae70b922c8c2e585cd0ae215bc2b580091ada2bac0bf8a3f1012202c3d887b5105a20041848307034e) (ReplayFast.packedGroup 6 0x2c441028b0500122b840bd820f1642169401c81950fe623743ff87f511be20bc0c482070d1e15ec2c1858d0c322c8c40e876f164e228458b83ad040a2c14184873315ae0f4c13887a691430b140048ae102f60b9457385c90352096c6e4481d80122b840bd85a5007208145828b11032a1fe445988c90fee233c41b88ab14820d8432486450f860eb4593847108f61a4c58f8b1716360b9c174843b080a185c27687330e861bec592465580122b840bd820f164216941068ac70072082c58881950fe623743ff83c10ff222cc46487f7119e22ac0c480e5054e2c943b88655103a2c5c4c18ae7130a0b1414388a1040e1a3c2c68b230056172402c81ac91430024570817b041e2c842d2820d158e00e40ca87f7119e22ac3f988dd0ffe062401381fd114217042b785c70b2a192458f847b0b622c6a4c2c0e5031229041498d670daa1b9405186f50aaa1ccc5938569109e0f143d7498383120b941498d670b0a006c0db481d8ee20024570817b0b4a00e41028b05032a1fdc4678837075a0d8237bc17b04b206a232ac00915c216940098053163611ec3248619040d0f060048ae102f6169401c8205160a06543fb88cf106e0c9c1a28b17075a0d621dfc09f04050d0e3ff8809035d081640e800915c20efc563803906862c8414d8b250b520814193817b0ee226121dfc34316420024570829b164a16a41028327078205ec1df821f16221dc44c28009133a2b821dfc00915c226741a18b2100122b8414d8b250b520814193817b032a1fdc4678837077e2bac1a08de316210efe3fb88cf11561fcc46e880906862c840048ae105362c942d48205064e0f040bd8daf13062c5c1df833d162209dc3b886931a91121e6d187f28687121c1028327078206240048ae102f6189c1a1834b0ece0d1c5888aeb162e0a6414d8ad1164a00f42d481950fe61fec46e888d1012215c4668b230d5219541118ac70f06260c0f8465580122b8459285a90cd219b42db84711b062c6a243c3c1031200245708a410caa11c4243849f16362b1c2d580410f061bda3f3c88d10ad1bde0048ae102f602b437b87ce8f07022c0478aeb041e140232ac205064e0f040048ae102f61954110820f04462c445758ac70072023c3c187e703ee18643118b23132a2c7c4cc87f7119e20dc1af8adf8ede199c2bc8688932b076c1e047e780122b8401c817b101a233c3fb829b13291e0e1078aeb04462b1c047800915c200e40bd86bb0d522c7c59189990c4636d43f946558782062452086550c56080c05185550fce19b43c18b26903336dc3f946558caa00b45758205064e0f0414a8351077e206413b4995964a16a40ca481980122b840bd86bb0d522c7c59189990c461fcc46e880903e6094440c4655852a26540458aeb040a0c9c1e0800915c205ec32a866d0d761aa458f8b230c4607dc40688cf0fee26644cec03d05322b424ccc00903de2b8232ac3c1040a2bac4ca832713322b1c32a83c1040a0d441df8276933329042b48d3a932b2bac4ca80b9158d26560048ae1040a0c9c1e0817b0072023c4cc866d0d761aa458f8b230b3e26524ccc00915c200e414a8b11040a0c9c1e08a410ede19544cc866b0c5215a42aa4999840a0c9c0048ae102f6165c4c2c1950fee233c41b835e8cab023c0048ae1007205ec35486550c9a2c8c4c289958c461f140fb449f8916127c2aa498580122b8452085ab0b3e2c6c58f84870d7619aa4c1c24d10330704573466f8c42023c1d08da303e90b762448554840b0024570829b164a16a414c8ad1007a0a5458883c1031205ec0ca87f311ba1ffc40488190cde081414982c505b60b7458b8ae7035e2bac4bdc20d0f23026c0ff41af849a0cac0f981f10ade00140d7420580122b840bd85a9007a06543fc88b30fca062406e828501e600a400a8023148213b42778b1b040a1e445754205841a08146ca857b0c66103424d85548f2313bc58d800915c205ec2d4803d032a1fdc4678837115625ec2db8b210ee20d7c1b0832b07561e424bdc4ef163613b4014801500122b842d4840d1bb211c4590877112f31884324466f8cde2b1a450c18900122b840bd82070046027c1498acd058a017c0d6466f85322b4414a8b1110320024570817b05362c942d4803d032a1fe445987e50fee233c3e787f511be22743f988dd11220f040c481db03820c3c58f8ae70526171c00a802901ba03cc27684ef163619bc2bd8619081a102c2388425015a17cc00686eb0aed19be2778b1b09da171c0048ae102f616a401e81950fee233c3e787f511be227433780ad08e2103420385790b6e109459085f10ee21a4c4bc481980122b840bd829b164a16a414c8ad1007a06543fb88cf0f9e22ac14a8b11078215f42c2858b03b62c7c593884f12f62c8440c876f0cce19a4238820f0446228240cc18907820a64568829516220a6c592857d0b0a162c36a81db163e2c9c4bd8b2100122b840bd85a9007a06543fb88cf1156213c18b82870ff222cc46488370f9e1be440c8ac706be19bc05684710cd6083c575832b0f2119be045808f0cdd2066277881892f70024570817b0b5200f40ca87f7119e22ac427877112f10816106820492f30024570817b007a06543fb88cf11561f0c3448b228f871a543e1484f80122b842d486930d661afc42748ff883600aa450cac71312))) (q (q (ReplayFast.packedGroup 6 0x55c0ca818900122b840bd81ff0402008c04f858b0c620a4c4c18acd16460b14573825b00be069a1a1c15706862c4433787f7119e22ac3f988dd101201cc0048ae102f60f1442786b3164a2c8c15381af132e2b321e2c157078a0f3227bc5db0d110d0e14f8157077a0024570817b15a22c9c1a18b211b321fd446f889d079a1b1458f84f70fa50d0e0048ae100e62b1c01c819503121e0c35f87850f8219b43fb8471119e1f3c0564073831206541a1879115d601cc1b4cddb162101ce32a8b210cde1fcc46e8157031201cc3dd8b230c461f8457382e500da0da23ddc157032a1ec635489008933173c0f340738caa2c841a1866f0fe623744048157032a06240048ae102f62b34049880b15ce0b9424c81af1646176c35481b70d1600740398293098e15f4245866a8cab19bc3f988dd1012055c0c4800915c205ec31087b10036022c04c865503e91ec60ab8dc90f62188433787f311ba20240ab819503120024570817b0126202c0fa8ae704aa0b9459185db036e004405c47b18c42002457085a50cde1fdc46788ab02ae06543dd434382ae0024570817b064e0d14575866f0fe623744048343164218843d881f68f7711c4323869312010d0e0ab834515d6002457083270cde1fcc46e880902f60d0c0f887b1812637221a1c157068a0d0c5754655959a09541278b2315ce176c17281b686871eec566825506861894591434384aa093c5918ae70bb61aa4344425790461fda0abc65502ae0c9c58b819503120024570817b06862bac3d88ae704ae1ee446e87f30cdd1ec60e2800915c22c7c2cf834315d6055c1418327162e06240048ae102f61f140db85db1646188c12987b08f8b01b403881708687055c58b8195040a2c141a08b11075a0a0c4c3839f12f9055e58b8195040a2c140c480090686079c0ab8b11075a19544c7832b15d608040ff88fd013e0bac0b84157962e0d0c3e28205160a2c7c1508b250e6a0024570859f02ae1fd446f889d079a2c9c3e9c00915c2167c34986b30bde170c59143cd832a09da0c9c62b0401055e0048ae102f6055c0c94343838a2b9c1a18b11164e065436283cd04ed0d0e0c4819504ae081458282cb00122b840bd866f0fe623743ff834303522bac2e48b230c6208023e2c3cd164d1f060048ae102f60a8414f8b2515a216a46cb465595ae0f4c59344f7840a2c1439a82a116490e663128234835f188c12a809303e906560c4819515d61f0457381af00da0e64588826f09ee0da61b481b687330e640ca8aeb043e1f140478ac689ef0e643e08ae7032a2bac1028b0505ca2c5c32a8b11075a0cac14189b6873306243e08ae7035e01b40ca8aeb040a2c141cc8b110cde1fd43fb88df119e20bc41b826f04e20da427b81b686d319bc3f988dd1012176c59188cd06d10e660ca8aeb043e2b1c047800915c200e41108b210c4216943e08ae702f606443f987f511ba237c404882f03ee1f4c58b8399071e071458f8205160a0a84184873516491f4e0ca8aeb04422c84310800915c205ec10f8ac7011e20240fb83270f822b9c17283a1877a0ea20d7c7c115ce06bc0ca8aeb159a0e8412a8b230bb609c434443a1832a2bac04987c115ce06bc0c4800915c205ec3e28b1107420b9433787f311ba20243e981f50c42188c5908b230d52176c34581b7095a0164061466f80122b840bd866e87430024570817b162e0cac0f8880d1012233c46e87f70742063c56385a504462c823e2c19515d60024570817b0442087c5908ac70b4a188401c87c503e91f060ca8aeb040a2c140048ae10f821eec566880b80be093c0bd880b035615ac2b7818f090e2072405c17b0ffe200446e88df0fe6202c0c7856d10391f060048ae102f62c5c12682cb0caa2c441a188dd0fe619be0c785f5031a169459287c1164119560048ae102f6088410f8b210cde2b1a1e0c8b3107106be0ca8aeb040a2c140048ae102f618641e08ac70446087c5908b110b4a1954573818f0fe623743ff8809035e2c5c6e4881d8126093c0fa47e184a217243f041af859606ba32ac00915c20f045638223164216940ca8aeb02f6063c10f8b110c320024570817b0fe62374404865503ee0c9c24c46558fee233c41b87f511be20bc1028b05043e2c442c1818901262b3403681b704de09c427bc2c505ca2c5c1d6832b06b60c243b787331b4d126630c800915c205ec0fb832b09ee2c5a1e0c619032a2bac0048ae102f600e404783c1164208843128b11164612643f988dd101207dc0fa88cd064e094458b8ae709ef0b9447e440d8fca22cc3fc43c18012029c0ca8639070608d2105c72b03fb14ec30a8750832b08140c4800915c205ec105820f041a2c445908ac70b4a00e40ca87f70ff2233c45988ab0fca0f0432a8ad1081a07f41498023002a00a406e82c3040e1a3c079857b0c322c8c27684f70c92191c3b786950e322c9c3a18b1e89ef11c423d8dc4881b0024570817b0b4a00e40ca87f9116623243fb88cf0f9e06242be858b0b221b5436f8207164a004c04587710df2371c05641fd858a0834563820b00122b840bd820f1642169401c8205032a1fdc46787cf0fe623743ff8189148220740098027011607f405682c308e211ec58d85bb081a10242ca84f70b821cbc20c845d0a4a17542e782e715ce2c8c37b8b16903b0b141068ac70416) (ReplayFast.packedGroup 6 0x2bee0068afa852706241494df9874e36722b6c1750ad918162b4870b070e18143a644ff8a6e158c272810f09fd37de1f6843289ff1c3c27f4df588ca129a6f9cac70e7137c603b81369bdb044c16c4de9824614926b7c56309ca043c6b74de7882e14926f2c7590f561ddc30786e90ea1378e1d3812305e9376e42688e69bb30cec1dd4dd581d605126e8c7650ec61652431c8d710c51fb63f688d7108a0eda6b5c7611ad523a639d88d111d623a43ca4dcb8ec20e6c39287949b931c7c39d48098a722022279c4e109e5371e43687d68f7b003c44687bc90131c544044d8d830e363243dc4e101d613d2426c88f10f51f7e42687de9b8b04c443b87da90db23ac4364dbd8ece0dbc385878a9b77173c34347bb8ece0dbc3dd45018e3a36ea09dc1870a0104c609d8507026136ee33a869f0f3236d63c288b69b632b7c4204da790ee211245dc411086921ce45e88ba8e9f145c291874e904f209c475882b90820eea404c4e50ac22022414c82b1052223c46b887311de12cc2a2879a9b3f23c4409c8bd1025238e39c82f385e6238a69ec48b1085044669e873881ff044407f4d9d824605c26cdc4650aa9365e05d80a701a5265e2728563132d0bce47288d285e30bc429182f29b2b14e40a24d8f8a9a0d3a6c1c4e10dde13d26b7c71509fd35b61ab83b69ad71c741c885de9acb0cec1dc4d638716356e38e87610f29352638e87389a7b17dc4694b258e3a0f32590c4e51b3d2c7e27083ed09e12b9e02180b895bf23ac4134ad191a61ce2337c5630cdd2b1e3c288d090fb23ac43e850e947f09e416b49b786ea0d3a4cec4e51b3926662728997820a14e427f484b909a212a4cac103130d263e13283ba930f15a41c3815c930b23c4438c8bd10e1260e03d813892fb1c542b0878a92030c640a148d988ca1312326c4e90aa918162fc86050ec61e2a302c6050c9a1652464c50b02651e1e03d81328c9b19343b287869143148c44fc3a302d9221646b882890ef235c3f648618c8234da42bc7290e4e165207fc0ff0055213e2b4876706ea1e2a080c39502021d5219dc33b11d120e61328be8905f0db40b0482389ca13fa27dc4e509f5207e2b487f69013041427f47ff8a5a04d23fbc3870f151fbe17f83ba8fc322742f947d38dfe1c342ca47c184ce0eea3ddc283069d1ee629f81448f6319d43cb456d874a15b21b4c52d09c20da23c8c53b0c1e1d4a1e2c3c510ed1e1647588e88f071cac091828306260bd23aac725072a1e5237bc10302b919be082815c8cab0e9c2b645df8f2a040647488eb10820eda07bc10101ee00aa2b6c12302d9122e47288e2887721dc4728860879b1d6419c879511c60f1647288ec86d313d409a835b90ee23943f54343822e05121a0c6fd0e0e165219dc8eb10810ce63ac877685d7045c0b6419180820642115c3050a6604e2113c7590f2d084604d8d8c840b177c2ee852483e318c4344418d91b201ce44787ee801b00240398205001a07820abc04b005500360ab866f0fe623744048073040a06240048ae102f6003458b82e511fa20840f88207159a2bac0d78b231bca07aa006c205001201cc5798189001a0b140c68ac7019a2b340f8c19503d506361b4818d15d601cc5798157001a0b1440f866f0fe62374404820503120024570817b065607c40f58093032a2b32006c205160a01cc57983b100122b840bd818d15d608ec33787f30fea237446f8809105e205c184826d0e661a4c108800d164634f431188cd035e1a640fa8b11159a2c7c593808f00da03242ea85ad0f0a2b1c30b822b082e122c262400d840a2c140048ae100e62bcc0c68aeb04760ec433787f511be205c1368693105e0c2439987fb111a215c3f988dd101206240bd8a41147e19c42ed82271642169434d86211b5e2c7c0fa83390676000c006809701262b340ca82eb05da1c7434487930af623b430b88e5084a10ec4428b1b0a8e11dc1fa42278bb601cc579818d15d608ec1028b05076219bc3fa88df102e09b43498da4842301cc579818d15d608ec102800915c2055c33787f311ba20240c4817b004e022c41081f50c3218843118b211646176c0f585ad050e16520c6c205160a01cc57983b1031a089c5668211013637b2108c15700e62bcc0c4868f040e18ac108422782ae01cc5798189013e35cc34782119a7a227c337418d82ae01cc57981890492091c6dd4157840a2c140398af3064e055c58b83b1031a2bac1a08b110eaa19ba0f9c2cb0b921bda0cac5d5042106361028b0500e62bcc0ab8b1707620c9c0048ae102f608ec0c6866f0fe61fd446e88df10121ee440b81f315ce09b430c85db1b5906360ab8b1700e62bcc11d800915c20c9c0bd8b230c4607cc40688cf0fee19ba0abc32700122b840398af302f60d1419e834715d619bc3f988dd1012055c591823f0c4607ca0abc205160a0024588807315e62bac1d9866f0fee233c41b835b0ede1fd446f889d0fe623744048a41031a18643108b211b622b7c0ab849f04590636039800915c22bac0c4817b03ee07cc0498d6d1b36089a0abc205160a18642b6856f0c422c8433485790b6a16b45928b1f0e6a36b42f7407380122b840398ac70072055c0ca817b06860c9c1a28aeb031a023c3f988dd101207dc310862316421ec459143438cde1fcc46e87ff078a2bac1a18b26878b)) (q (ReplayFast.packedGroup 6 0x792791c57b0d153c862b184fa9e3f14cc09a418d8a660632257c545095d3c762a683509e371d643c9c739158e1e4a78cc205036d3c5e6a381711e2b148409084c71e2711b40154f118c5211ba787c53508b93c36074802a9c0319fc20884631c021e6a785c09901913c2665580d116d10f6e1b383da9e0f2b14782c5f117cb222c3fe4be197c22f941988bd49e07154c2504f018a2e148422d4eff8b3e2b1440c81aa9dfb1c9416b4efb82ea3be62b4838102b93bde2b286650f193bd63e588a29de7130426c44b388c612ca6f0c1211bc1044637781109de319043ad877882230444278466b8b1619aa777c36702b93bb64d087ce9dd7197411b4ee98cea343a773c65d045d3b960298dc29dc714ac299896c9dc3113c21f85248ba7174c2e885249dbf133c2514edd831e3b6e12b83609db3044c09a4ed787da13ca76ac7591be61e5210bc21702753b4e13782369da307ec2ca4ecf8a561bbc2ad8e5a9d9b3504765cac71b953b2638f8df31b953b1e45786469d8b368c0fa4ec38506363a760c6ef0e713afe009808888fb14a423e4ebd8cea1e6275dc2690cea1a7a75cc09f0055207604f881c8d43178c13186a09d6f09a406c4e31850638c275ac4c109b53ace3b0839d0f293ab675687889d6301dc0d181e88407026c1014eaf95be1fa2756c6bb0e9936f62b48dbc9d5701246e14ea987d215522dec5bd0e313a9e3d187909d4b18046e84ea38c1a1d32750c6ef1c45063603d85ed03193a7e1ce87b0912b22541ac4e9d8c6a028c1014e9b8b6a18942ca4e998ace02c40b04e978c2a1d4a713ce2702713a560ba899a9d272b1442cc8590ff93a46308874c9d1f16dc2044e8d818a05aa745c06501913a263928e8790b623ba44ac895106d3a162dd84049d0711a42544e81863a050a72cce5902c139fe20b84c49cfb013c2034e798a7e0c9473c8523028939ee2dd840a9cf314fc30883250ea539de20585b7094d39d603681b69ce7159c0ae4e719c9e1e3a701c7671c0536ce4438db29cdf0a443734e6d8e4a3662735c60d0b2939a623284cc9ccf0aec6bb82c29ccb045c0a44e63818a031c07b4e618e161d4272fc06903c5397605c809902d5396e08884f49cb3013c2044ddb9bb61dd272bc0c702d5395604c80b89c33134c70c48c9886e10d427788c89ca70acc156815c9ca3142c09c4e4f8aa612a2726c1b30e5e1782725c72b0ea5392602480889c8f185430684088f170dd43b3878a9c8b1c2c3a64e4380ca0222720cdd10aa91e2e3c6878b0aaa16d4314866a9c7f0c7c3a6487b8dd221ea71ec31f0ea138ee3ac87929c730c7c3a94e378e5a0a1c3734e3588d61a0c2624e33850637e4718c34f069a1dac1df4e2f8c3616642f886471123224444e4e2d8eb21c743c94e2b869615520c6ce0d031a3722714c0450111389e3e388f29c4b161438c443b886e10ec2784285823e0a12707c0b11c1d388e706818d1a81388628584329c3f010c05c801b0111387631c869c9c371c743ca44c38c5e130c2374dc98606372270cc417098d385e29a8d6e9c2b03045d24e13870e1e3a708c7590ee9383e23484a29c1b044c18181389c1719ec704c5ef1c0f220c44e4e058092101a452c1251149380e1ba878e9c032614257447d87da13cc23e886b10f137fe25a89850f2d379608787189bc304740154daf8e3a36663ac87949acf190434e48d58a76185446a845a850b0a140744ad18b7610221b4c52d0dde156c27a83690bee143456844298e3e14b427086ef0ab6350446888d310fa17dc21484f0936f047407448eb8bb606da472c503118e0b0a004c00d00120af246fc5b1081110c639b8509086123763b389b691af118c25748d58a3e1d42467c0530811230e33a839f0f3122f62418554833706740cd8dc2916b1cac3a848b3882e1152458c06b0a4922a637486390ee9229608f802a912f1dbc6f246058f3a18120a5c1870295224e0c48d66832316ac0c8481d830e37823e1c5990f85064e0c3819288bf05f440e41818302117a0bfc17f1b5d223e0bd8d98834f05f40d3427f830209fa13ec18104f90a060c0828084f7060413d41ab82fa06aa0d4c17d035107d60bf81f483ef05fc0fb43f587c20fd21fbc3e107ed0fe61f083f8831f05ec0c744f589c213d2278c4e109e121fe447887e90cf223c433400f919e003a441c8df1105214646f88508feb237c3fa489191be22a2435c8bd10d51f7645e87dc90b7235c42d486991ae235242ec8e510d11b6647586d8907f23ac42e481191d620423dbc83f0f6d223641f88b4911720fc4524859907e216220ac88d08291f5644687d48f9722343e54831916620c23f2c8b30fc9221e46e88869113237445846d991861b622bbc8970aed221e44885769107224c2bb45479112151a440c8870a8d21fe445854690bb220c2a3450f9102143a42dc87f0a1d105642d84148f6f217420a400f8f6e003a6fec5c7035b05f40d64dfb82e60baa6a0c71f1a81374e01f8dd2832b06140ca41af82fe06ba1dfc187077d082e18a820a8423061c1084d73830e35ca347c1870d1d10161f2840488170f9420546e789d21b9a074c4eb01d106de0c281b683ff061c0ff450389ca140a27ec4e509f911be1f4846e880f0f94203440987ca1022211c3e70845081e0c382068403061c1004203830e080a570c00915c1) (q (ReplayFast.packedGroup 6 0x56a82bc0a3040d19ae2be866aa0ab060c0c3822ca0a717b46925051814211ba46fc44511bd413e2d58f32a09b0d6412b81909b0714ac6c14ed3832e3b4a825c6930f49412602085ab1d260fda823c62b0ccd41162c18666a08718ac1034f2795b63c9c5f4504184e60f7281fc7711a5d407628b851505ee3ff480e4bf78dba1db256ccad917ed2ece2bd858b0e312b665d9812d15b140f60f1901903d540ee2dd9039809e370a81bd02d20510b9e17482e70a4940d613489b4a06709a44aa501ba03623847085031844619b2817c5b50b6e140a816c57d0b16199a05cc09b017140ae0fc8350a02f158c5909016a05316d438c5027883e1332812c5630aa940760d8802a9f57158c2814e5f9cbe07aa7c1c64f0b2912ae28a84aa9cbf397c0444ef98506363c7c1834c9daf0a0c6c7834d0576058404d804d017104de09b8a09020605cc23887331df21e940b9811702d60de418c89011ea20f74021809904de02e209bc137141123961c388e49d671c7475941378ada04dc4b889eb142a14cc1818fab01d615b44f5871f127a24fc0ba8379021e40740868a291466156476b856910ea3cac3c290230746372c4fd4fab8ada27ac38f81751df228cc7f58a291cbb158c471c37902b904de2b6897113d614cc18181371452043c2b181751df22c840ae8a330dd20d542ae88e2826f15b44f5871f02260c0c299893d127e05d4238855906f24094075901d021a28cc2b48f2b20460e8c4fd8dcb11da23bc2fb886910ee13cc39d813707d6178c03b8f011f563972812c56d13d605d477c8a330dde35044688785146636bc1cf89cea04705b40b780991fcd24060bc8103120140862db8ee4a03f1324266841709b94076075810f1d9e28a280dc7851b5d406603481b6a02f231c281501583060aea472c569021e1c544725013872e37646d7501184ce1c7433a83971f3134f669e83b89b630eec6d882d691071ba4160463b8c7e18ec441500f872237647f0500d8a660c1439d42f385e61dd2350c1e10d42079a805c0b3070604340ad5009815e057a803c30f032e0782802c3e709ce14927f8cf3f0a722b447f85003999e335c23d8b54a003144428e81449fff11b40524ffd8312061417b4ffb883601d27fcc5b11b853fde63c8cbf066233b27fac6731fe71e644c2c98509651bde1b686f69fe304144ce43cd87220d5c1e64157870e261c07e815702bd3fbe2b1836d1fdb043c0ae43cd8e3a156437783cc9fd715741f681108a871e1443e85431c353fa62ac8ed69fcf0484071802a9e371c7478d4ef18aba3bc2711c5331c45130e2a584c29f570c5c7d548c38e4a230a706c59f031d37267718a2a8f6f14cc6e446d98a663832271c4e30db10f8e1f187b69f9b0dec7e644f98b7613e27f2c7590ea93d2e2368f4a83ff027c0ff4e0f8ace383a7f1c3a70f7506460bd819092f7061c4bd4fdb822e3f6a7f0c7610722386a7efc76706de25f2257c673095e1e5a789c4cb0992107c7894fdd82e605727edc177113d3f662aa84c38142130a471c71d11c60ce21a1c17306853f5e16182bb0dbe1c627eac7670aca155275bc07b1d6d3f4e1f28fd18ac6043c27e4fcf86ae3bc27e6c79f1f971c2c3c44fc98a5a24ea7e3c7a307b93f162b4815e9f8702dc2544f3f8ac63cfa7e0c37707b93efe081815a9a43348465286971a453ef634484cc9e6b3cd449f4fbb84ea0f727a2cf45045d350e29e83e507ce184c6a14fb98ad20fa42738fb78ece155279fc5391e7d3ed632e83850f113ece2b184fc9f6314dc27e4faf8a7e139c1f3872b023614927d6c21706a53eae0cb826f03d53c7e1828f1e9f530dac7d3c1970579376e2ad8ddb09e922ce26988b289f313e42054e6b8c0239aa7d2c5cf0c5a1652765c5331d9637226ebc04f0b6e375a7d1c07701b53e86359868c9f3f0a8c1a74f9d8312061c1a942178136085a6c2c17d1b091efe36b87be9f372f942f74f9987760cec3cc440d881a03c27cbcf8f15893e5603a802a9f271b5c14045738ae61ff27c8c0f1081a0cfa7c7c7cb0ff53e362ae83cc9f1718840fa48bb90c622ea7c4c0dd0fe209ea7c3c7fd115e19124e4c67313913b1631182511d893e1630d86469f070aec10981609f0320647b94f7f80ba3dc27bec05d03593dee40c818e9ef3188c0fa4f058b3e1a642e18f05031d3dde34c85c30be13dd63d5870b0f593dce02f825b1ee317240d54f6f8d261c227b6c6530b293dae32e87ac9ed3362c3d981ae9ecf017c2e381aa9ec718c47b14f65813e1a3a7b1c5db0d213d8644588069ebf1a4c3464f5d80662b121dfc62b041e0efa7adc5a51eae26943234f598b86167c7828f5780722b127aac56b0ade191a7a9c08f047207d27a8c17902b53d3e33f87968e13189433344fb8a6e158438484fa9e9b1a1420e84c49e9703140524e418aca39027a4c44d0b6201242054e9f8ec23a7a7a3c567016e05827a2c201040e026c11b4f438c1a1d427a0c0490b62113420447938e3a1e4a79fc10509f93cf621286169e7716dc2dd87889e730b0c79bc0e505253cd64a185ed12652cde01e804100722cda799c83713422b12798c33118d53cbe0c18187184539d62ed8e748ba317443984f2d88aa077c22b4f2b82ea057a794c0c7018a00aa793c0cf16e910561f185c5082a228c2f84e079c0e17c2792c1850306) (ReplayFast.packedGroup 6 0x16b4333515f99f231a41288c4ea2bb159c866515b8ab62c963778b24a2b30c746abc0871aad03e608a80f90641455e08c8e56a2ab1c2c18f8e90a2a700940644e5b8ab2396a8a8c11702d5453e0818e809b27364c056514d8b523d728a5c52521af18bc86b446f8c5e12ec23751498d9209da3c1c3a70f05339e6758ce70d2a33a281fd03f1a65451e1378980a28b0104749ce9307e9450e815802a88770fb421d50bf8062166c21784ef07ee42fc2f9514180663df489fc819158944f62d28f56a04709143404fe782da05bc08690231fce057c04f8f1ca27704348115139832e3f5c733857920791ec63ac87b0a26f0c7c0cb8e6b03c544d611982b5046137c60758df0a267045c898c10306430c843dc512f86261812896c3a71bf544ae1d48dfaa253044c1818134a24f0bfc08051258e3a0c142ef5123860a35aa890c70d0b5a1d326e6cdcd08bd21562d38854a23f16c4205485589de205442a86fa97b32f6c5fe8329066e2f6281cc5b120712f6e194833117b5447631081f6934b26945624f819f022b1288dcbe916ea033459f51198b4a2b143f98da30c42117a88bc6971f09445636d86e3058144062d4803d1589203e1649100900f201c4079113835600140fa4ed985fe3b624c1c53113053cae1be80b71e55376e0758ddaa2230194785510f821a02cc0b0510d81c203c2885cb15085e3392884c53b09b9441e23584cc8047007401180c8a20b1a6434d8d34a20708bc3c78d4b0eca081a880cdb70fe23df42b8827ea1ff32ac34c8d24a12b159c23284d12129408e0a6902290a316746c283f510a220027cfc7f51589397604f82068a17004c06445078a0e142c21a4bb5856a3e7a471c17511c504ae298850b025610d2480c1171ea224041bc810302d6010c5a0ce731ca9238e2b1810f11c51ce629983050e712cde08281791cb92cd602f8243035500de59b8037166a00fc5a04037806e00ec5da50fd8e4a0b62100c633040143ee2b490f98ece0dd43c650f7a0ee1e3287ac3971d791f061c987c09f3319fc1cb82651f3143ce21783f4a1e30d143474fbb8b0a06da191c3231f7535b61c68d6ca1c3040c77d45bd8b7a0afa82bc281158f2b1c7f24e118916384216ec2dd21c139be3968e6e9fd314a47f446358c6a415a410c2e5068a208447e8206919314c4464478b8ad21e2a214c11308513c5608e8f149d4314ac750443b8a5210ea7e7c55d1f9d43be83b881ea1db119c31b4d039a0a340c34a8d00a1d7176c0f850e98cbe12a21b8c3711e8d439e18a8750a1cb1ca43a950e387d20f9425450278eb21de25c3cb3101a22e1a257c7990a1212ba69ec41d098d225e23290268f231e4429d889691b31dac341846509a234f446c50e1870e15a408787151cb2380a05cc04d0171437e0658b18a1bb065c15d50db88d2029286cc66504693aa62738ea88b7b16f415d50b3871242ca86bc5d90d15435625484a508ca136a80ac1892029434e23284c8a1a319943c750cf89d613a414950cd88ca432e69e84cc9df313bc4f44ed79df23b5a16ec7670e2a0b72864c51f00e942fe428889c85bb159c27290bf021e0b7428150c781fa0a12862c567016e198c11b85bf0951430e1958c5ea18311942678e7ea16711942b48665016e1e343c484a7099e42ca7a6cf4d0c9942ce2a990b302c119362ca8d5d0c9942fe087882ea17b0e1c38a810f1cb21e22147c28f01d1020e18e8082a177107429250b98b6e370a446c88d17f542de2d2818ea16b0c04182895ca16712a427cc05309f122365f483b31809208e446880689fb13f4568882291d31c744744df38e3a37cc7f04ffb83623fea858c189030e0d32857cf3b1b8542b61c49008a1571ea45fd4f5182060de47a850a99b5e0f146c150a78e0a38da852c6c50f5d2b663368ad89fd701940154ec18a563b02218c6ef086139de2978fea894739dc25141079c1a20646fe40838106041c0a14e7d892239f2851c57f005542862d58ac4a13f0db40ae509d9a7611ba84dc0eb1d9d360e2ad8d82a12f0dc484b4d3d8a3215523bbc3570eb634f43bb50998ace425e05b815ea12b197c05b84a6a1230fb484844318ab20fb42f68430a0bf0c7482f509384ca270a848c52b0ab213c2847c3ed13c9419e1c3905e90d721d443c878510d6419c3ca508d969e2bdc0658b8aa11709ac4e740b9842602e2844c5b70809421e2b49086886314bc218508786ea0582842c3550769367e38987030b2909766cf825ca1070e1c3c6443189e221e42fb886511a610c26b8cd710e7142061a8907f8c6a11ba83ec2831f51404e132901291ff0f9c47f43e383560f8c403507b832e266a827d04f06c141e61158f1f908a0eea3dbc65d1c050a0638f83010e7108ae182886910ee22143db8d411e3e08ac16b82d90dae03841404f6b9ed6380a6d0c9af04ce2602140c2811b42361238bc10f0e2d41de2a68160a0eb0b0c2da8fd6a0e71bbc3bb47178e2e2672838c7110cc21e3a25bc86d096d41be82b8554a0db153c26650458af24112835c57f0b0e185a0cac1e1032a07aa7dec58707ce16341f48fbc9cb714ac72d5069899a1ac426350678a8a11fa832c31720c709bc1ee506180f62b6a440c85b1101417e0cb82c29e733ce415e502f8af615f43b64e598ac6140c590902f1cb141762bc8730a0b71b8c3985059821e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c01080c91bf104ce377893a805304cc18b856d064e00a42c88293004e008406481750ada05bc5bf891a826723dc099886d125a24fc13587c702e62b368c088fa91ef04cc436892d159a27ac6f891b111ed2b36099893f125a21b418084af127121be18083ba826721b4496813311f60c1449c871d08233e6448841339a8604cc208906b1e6a16342c3893f12721a1c3d686731a6121b609989428947136c25144b185fe260a208c4111265118e0878faa8823104449b839b87362422208c133128624e423884d710da10442178bed07ca009c01080c91741104649c8133128611c426b886d07ca006401380210822022448880c901822b32208c41108c614bc1f2886f10c610cc1f68f3f1275118e2318411096121b6231852f08222f6c21a885f10da12c62588bed818224425edc07700f623ec0b9914e8737159c1f283e9016e43a2099c133125a0c6c1cd89491f9a1c2c3cf8bdb17da3a4449f4bed927216342c386930ce61a1c26c8d2a97b71994484439b8b220c9c2c6876f0eda04cc496831b127200a41bc8ea90ada05d42b38293123624dc392839b16fe05bc1ec80bb0f463fd449f4b9397fa2f6c5f64b7f92721634013858700420afc060867f0d2203240db8b7e971b03240b74b7f971a2e4c1648b7e9be3045c01380211be131be6cc891a826704cc47d83ab064e3ebc89547c7824645d2099c9390b220c9c2c681330ede1db475485630ace0d5c3ad893b126e449c48d8d990a7624cc20883ed12220e443ad832712720f942c680270b0e19fc6ff8691040e467c11e8c6e826725241c88761127204cc4798f4f122104ce7698939126601ec099850d122215a41c8876107ca0fa47008909126e19947e141338fbe1f1c1f284fb1f9215a409980eb070e058448880a7018245fa744c1131d12372a769c7c710960f9427d8fc907220c9c2c880290a763664149891b05fe3b641db80eb06aa1c2c160819712113b260658b1489430f941f48567094137c606491669b331cac09190049b2b15442924b378cb23e0a435c72b0f590e963108f52857f05d415f4319819a2e6a15fc2bf0632156c8dd431987160afc18c89cf074a26d43928d9911da122c1d189b90eb621ac4e8876f13020df43dc89c50c821dd4374831b166e40b40cb8f38966f0df48a381971da60b0c15e822f015e03f4449486b857e1ccc3b7886b1da90afe47182bf228e274c4e888e98f3e0dec8db42bf87460e941c5871d13a6365459b89b51372451c6e5811306061d844778ec911d221dc44286e90bc60dec87e82d7034609e418b81e91be20afa6cac52b13952cde8708954920300ec056450b8db6417438c43dd8022142a18cc175237a0e941ee8b3706f2040c4808319132a09cc89c486b874a26d43928b3713960e2c1bc81031ea20c644ca815d068639cc05389d30aae14f44e286ef13860fb443590908217042c6ca43dd86f246f41ee8ed5874a0e2c4da89d112aa3b544e943dd8f4215a48a383dd1ca63ed44c051bd86f20c8e3d18322a1e70c6c8794ed58a660c0c76a91bb91c6272a8dcc183031230ac0c18c3306623cba8dbc31b07b946d6133919c9e3f044c78f4543872a044c4c185430fd108ae11588449e3f01ec29882ff10573c7c09c44af84d60e54257882aa36709ac83cc30302261c7c1ca91ab201e41e28d8c30504d6403a71bc7031c6d46be3178690a35b1cac30883150ea546ae1829010932f158c08289970a7205cc7298342a353184418f81e8895f1e144368673095d469e0438324a34b045c8b34d6b86ae35aa8d1c99b234309944c0519f8eb20d5c1c8919d9aca1e5a703c6f10dd6381a8cdc67513011e1e2988786a327464c7028142a33306140c181e2a32f260c4cf51959e6e07441614deb83a20af2335c7631bd619aa756c70b1d5943ce3858ead07b9371e01a90f2896b01ec20880c101b2371c25a519380a6101a1edc17507b510ee2ac843a9f5b3eb441751918b5a1a8c33448df8922237a8c7c12d006201f227ec40709fa137426b85130d6a13328c6c6c90f5d462e44585f0902b00fc40a480f81c2203a462cdb711893fc62238ff101113e4e0708f92a29b16a4217914d0ff21ff46df888b0dea15c42f94b21809e10245908dc2a31301247474ef58be63bd403e5187884a02223dfc4ef007e03843df422b8e3e08aa283c07b060a17b41dd884510c621dc28389829fe33fc42034e978a761cac18a8e96a30b21640c8518380da03228c0c305201d45fe03d80d2a2fb378429243258a7e0c928bdc411096937fe33f8dfea2f31d843cb4325864a05228bbc265077135b61808d6ca2eb05ac0108027019145ce2958ed58dde1c7476a50bd8e3a43d271bc7631c6d25f62b48715021e140c1c3897d217a1e2424e9076a2e30c146644da79b4e04c28b7c07b01b544ce0b989949d4b05cc899481f8e160e1c3c4881f22423a943a6516d821e267278fc8771e3d3cae29d8de682f305e448047b98ace3caa08ac1150f7139c62b286651ce145ae260868ca12f159c84b51698ace057a87bc56921ed444e78e815e85e306240c282f0a1e71674879400b80160014164827f1b1715c40d6456f8b92188c128911288bf36dc6d18d8b0ade117a8b3c17302d545965968d31085e34728b1c71d0f312b36566842f174131b6636842f15d500be01a802ea2c3) (ReplayFast.packedGroup 6 0x17c13f8a5514fa06247f543a18486362a13dc1a30a36147454485c71bfa3df4003805f146e29547f581891ffa29f413d81e3064e0e82097c12f14cd0c262d78de4825f0d540948a4b06de1fe441887f31b6e04bc183814d14c6422c0968a371fd6295402f8dfd034e2a2412181dd14f504be1aa836f0ad62a1402087f31b6e09f42a8854907560ecc53d8a9302ce295402f8f811bfa2a3454486af1b9e18947da412986de15ac54280410ff61fe441887e50fe61fc46db827d031605ec053912b02520d542878a8f025e0b1453384df06aa0c2439a8a891d2a0774116412fa25605ec13e836f0ff61fcc6db87f10ff21f942b58a85008204a417e818b0a1e13ac274812f14fa0a4c1938a8f0782146c288835906be0eac1d9876f0ee229ec5498a8b0d7e07743a887a68a1f062c13e836f0fe636dc3f887fb0ad62a14020912b02f61fe43f28129025e29f41aa80a70a920a9c0b044df87560ecc53d816714aa017c7c090e9035a2a3411a85c10d523692097c2c9014e0d542a4815f025e08b453d83b31d2904be0b38a5500be07746fe8a8882532a04533807707c21f9c27484df09d6053c53187bd067a0a841498a8f058a13bc07a80f3025204bc00381ad1bfa17342e5850f10ca10d440a47bd94fa002c07087bd00be059c52a512b9f3209f284dc78f0ee226ca2b5c56b1496426c3fe888b09ca2a1c8958a371e92111c7028a891cf6102c24785c7151e15e42bd8a8b0e6a17bc34986950d122a32895cdd304f944a60a78a66a13709f40248f99946e374e0658d8b94aa242e0b38a668ad71ff44458a87009e139446f8491151240ec20385c7151e109439a85f286df0dbc272890a84fb139413e88010fea15ac485c5ab0b4a2a145458dd7067e292a2b5c27d10021fd41b7cac5007a00e45318a4b053f0534533427d95060b2c272827d0fe21fcc14f8dfd035a2a242b58ac5008200cc5428f49146d0a7e272800100ba2b140f78a370b562a247a48a8484fb2a0c165827d0352090453d8d8b14cd09f613e8a8115060b2c2b8829f14fa09fc4858007073a069a14fc5c715122a0c0f98a8d0596146c17e851d03460be427484eb03120a4c14f82a106c60dbc1b58a63151e3e648808a8b0ff61f9c6e981a7048229ec848c6af04ed374e272805f00ba295451b8f491fd62a14525847b1ba5362e13e8a8107962a0c0f98a8d0596146c17e851d03460be427484eb035206b40038d8b14fa0a4c1b5909104ed362e54182cb073a09ea13eca830596146c17e851d03460be42a884e909d60d541a8829314fa0ca413d827d000e362a4ebc9d71eeb0f4c54949d783460bf41aa855109d213ac28d851d1eea059c1a882f915060a4c1d682cb14fa0ca44eb4f758bc616940c787f31b6e18e417e835509d2146c2a4851114aa3dd402f8f7314c637f454682c5059229f479b82a71a961d4454986b30f4d3fae02184e709d602647f54f75807a03ac17e818b06aa295484d82c31eea2a4a874c27703ba2a2484dc59f1f022a34848c6b31525422e17e9014904714442aa46818b923dcc4118680901f203c3e4507f916e1e143cb506f8d921372835c5790af61a2282ec19703cd40962729024963f14a458f50579a2a34a423d8b68a00b0eec19d87969ff7159c25343998d1207c41cc4ff58b924502747c4251d1d3f4e3fa8fcd80660a327e4c47b1c011ece31182510f653f0e3118251011e1ece7bf87b303e93ef61a485549f6b1eb43d587430f1d3ebe132908a9ccb1bbc848492f832e40f2489c1731cc92436489892f04d22432489c26b04ca244a76dcedb1589224604c84c1230521562cc85c30f8622442f84851807e215201ac03510a104462ad81109c0301047004fab8a6644a23dfc5a70f7d0f6e1d183da92f316944bc48e59c2e2392787c5ab1e1d3e663129190805f01dc0174f1b82e6455a40ac5a7102904960928f1a9f073ef401444c38a9e130a7a9c0a320fd3a9e132899a8f233a9c3c84f518c6241ba76bc36d1dad055e2b48156822314ac088447d8ab211f278dc0811ff53c3e02083f89dab078c09f81e49b8306dc0388dc09cdf1da47374ed38b3e00f47834ecf825a01f2749c5670ac6370a700c5ab1d2537c615f83a89bab013c6eb849d1e1e3a3a6a1c5a5158924e611e80931f1523d660c8695182d225604f816e8f8f303c23d8c088f6316947ae44e38a3a1552243c59f119a121c7ae4413872e1ec2099c133129110460cb8e6687bf349469486951a550d9e32e90fa805300a44918df1082223ec7dc89490f8e05d42b6889f1236145c38f83031fa624ec84d84111f721f1c0ba889f0a2e3f4c49d856d12360d9c1d183ab129237c447d88f5005224e41ef8eef1ce6363c49b82790dde0c0c2998f1b0cf21d642ad84e10e3e3b0408888d111a60fc4436848b08260ce427188948f8f3ee44a484111be223ec299892d060a1f1c48d871f1a86375449d8ac7958e3b026eacfb912920f942b185030dd2415a6a1c8fb12361c7c4968305129203ac767810f12752fb63778f1a97b70bf46ea486d8e3e044c43e47998cfe0e5c3cc4411882237c447d441190da00a4491894312721e0c48d872505fe1042257c2ff095d21b64968175005221b44914b8d8d4e1a945b480cd195521b6013802110d92dfe29d845a91ef09943f7c3930fdd21b61d18b8c8f8f)) (q (ReplayFast.packedGroup 6 0x7340e88a7314fe2a242cd87350316066c41a845d056a123c540909b1515062e54485c7146e01740038a6d150a10bc2f9889b1b6e06b416482a314f9054e0038a6d02a6073453f4153825228dc5318031000e29b4272812d037207445398a8900ba171c2cd8735217e2a1441a84251de904a600381cf14d9001e0038a7f02a607641188a63000e29fc155812903160a7c116423182a6001c53f81d9000e29fc0a9823114aa00f413e8a8914f60a343f98db7079e09fe2e38b34846309fc547803d04fa2a242cf81530252001c53f818b0a3214441188a67027e10a453d828d0ffa222c1e480431fd6390c0c284251e5a29cc7bb83a1067a2a3426fc6931de510a60038a7f03b2054a118c00714fe054c01e81d902a6001c53f828d04620f3e0e38a7287930ab411643bd809242e213fc03d04fa2a242cf8ac502a6001c53f827f150a0ef453981d9046309f454485c702a601243f98db70252062c2728a7b166a2954118830d081508c62c085b71fd608c21dec153000e071c53f433d8b3e0a562e385f084ff04a401e827d1512167c56287fb0fce1fe43f287f31b6e054c0038a7f031613bc40a842503b2071c53d8a730b8e2cd452a827f1c86010c07980e114fa0a54116427f800e29fc0a981c703b209f40c58ed514cd09f60a9800703be29fa0a9c153067a29ec00381db14fd054e19e8a7b146e00cc094800714fe062c544859f051a1ff4445827f084a054c5438a4b019609f452a8a8b046a0f241de83cf0b8e070453943cf8bde2a4c1e5c7330d921eb21dec6930d2a136c2608a8c84ff2a2451b8033051a1ff4445859f067a29ec0038a7f150e09fc54685c30be217cc349873315260f443d6427f946e0cf453d8129000e29fc27384e509d6146428e85110d6a09fc52a80cb14960e8426e80b3015e116c6e181c10b023e5213fc33d14f61ad45448a3700660a343f98db70252001c53f818b0a3214442608ef309b60e8422d8a4b091e374c11a8a83038229cc02e8dfd05a209fa19eca87146e0cf40678a54867b28dc13183cb077a2a2419e86ad084a3ad219eca3704c60f2c1de833c879728dc1e580d114950f2e51b80cf14aa0f2c54483a1067a1ab4779433d951228dc019828d0fe636dc0038a7f151a0dbc19e43cb80660a340678a550ffa222c3f98db70b3e3ddc546889114e6171c6c282690be10ef6094818b02a609f411843a188e212447008a8486df09147bf433d839229ca13ec4e5084a10bc542848f2111054e272827c82532a1c5498153229204a2185c749214900d6217803482a704a40038a7f079e299a097c54902c104a60038a7f14f604a409782ad151d04be53d812f02520e1c4d9412f825204bc2d4800714fe063c3fc87e50556298c01e815304ff0a5453e415394fe0aac53180e101e61bbc4d8412f800e0c7c53f4129800e29fc18f800702522a3453f831715261eb43588a86825304a4544859f1502001c53f83171336063c3fe888b115e1fe43f287f30fe22a4c34c85c31e0a17bc0a986e905660a6c5318a7d007a04bc07089b306ae443407981810852388a0a9ca9315021394547827f13661dc43778a8b02a626aa13fca930aa215243c789af02a71af4543412f8ede1e043e18a8a82532a4c0038a7f0e9204a453981df062e28dc019812f151a09147bf88010fea0a32097c6ab0f5904a600381c914fd001e0038a73025e054c094836f0ff220c413f4307878e2a4a13fca6714f60c1c13f8a54860f033c0e58a3684ff2a0453d83b300da17540db81cb058a28dc18380d1025a09fc525412982a629ec0978a810766062c094822f04f73a54533412994ce0c2c51b815314f62a242cf818f0ffa222c457812904f60c362238a8682530c2c51b815314f604bc5408a890766062c5428129045a3a52094c00714e606147f5814d14c60c342128a87092e04a4549430d82a629ec2cf818f0ff61f9c0038a73030a13a42738f05102a2a3454785db1d350c2e0a982fd031601dc0f542f58d520a86312868a84ff0534531415382a62a4c19e82fd0a36144454386c90f5a39843d541539eea299a097ca6702a604bc17e851b0a3a1444525803904fe28dc1d08a8903de1fe4418912914c6051c09680cb14aa299c1e5816715060bd41508a8f0ea21cd4186830b0726255a17aca8305fa146c28e8a7d05ea0b1c4a9839712b10e86097833d800e0714539427f825e001c0e18a72825f299c0a9812e84fb10942178a851cfa2a1a13dc04909ca39ec702840b151e11c42db873515161a6c7aa85ee843f29ec52580d1146d04be53d8a4b019a29541c18e950762059c54141298a9e146426b906909b9001e13e84e5000e16ac2d2859f150a2a2c5448dd71e923e64525400784fa242c533836f04fa001c1648a7d09d20b142758293067a2a0419387f9078204a46dc8a7a825304bc1b7856b150a010452a827d000e0b2453e84e9058a13ac149833d150204a452583c321d2088c54589d703ba2a22097c36f0ad62a140208a551f022a3413e8007059229f427482c509d60a4c19e81291496068c17e818b0aa2152451b80cf150e299c53d83c30d6a09dc11181e71f6a2a4a003c12914960dbc3f987f11b6e09f417e818b025e2a0413d8007146e01747be81a70b922a344858a55048629ec1de821f2121001e0ee8a7b074206a40d38571000e) (ReplayFast.packedGroup 6 0x151664f80cd173d12de33f839704ca2a343cc919d108214242a284b6946f0a0c6f146838cfe28da31bc68303f618da665c72f2175331625f852497272e4c5184c8d8e8635423aac3950ea90aae14c82ab0699321e3ce9154988f09944aa4beb871e1dda19dc8c306761f024ddc39713752f8e39590e697b3131c0144bd7861e41f25c9c76114fd21ee43d82bc963f09944e84a938e521c9c59b4a8f872e0e544da4a8d872e45da3cccd650f3124be138892e9167183c29d88b295170c547484a83872e2a0a544c6751961299e461833b14cd0c363b3872705160c321c2c3851f4d21ee43d82ba917722ec3ed4a8790ae1d424ddc39113752a163b08a7f13a52a0e1c889b892a70e5c1ca8952836706cc0f14a818cea0e5c3ac91b494ff19d41cb91b494fb198c7b64a7b8af2182481e43b199be0ec46644a5d84e22972539cf9b031d1a2e2c2868a825704ac3c3468b8b161a2a536c5d90bb614943a582f894cf099c1c983b88fdb0bfc3f68ed894c73a34063802a94bb196430486d2904b099429983050726044c38f8f1f07761ef46b88841108a2b7c434887705b2403476c81a50b3620947c949858cfe2612412d18b104929561ca8f1e930b26147164a4b9b8a034a522c761233928de060917a90ff069416c436b86d64372424c87f109118de2358636925f184449741499832088c59f4119823205224eec37f20810f4e34d8c0c878f154c1a743c3878e325c1e18cde878f0f1c1e949d781a22f8a4e4c043011126b61398fc087a70f4c64649ab892208da4d2c26f1f8126460b98c048eab1d5417f8dd8931b3d4c7de437786ee3d124bfc675139125968c28f0e92c31b6c39849598a2614542f042418ece0d4a11dc24118a608ec62342418472090463544c587ce0fa4262802892af0a241a749518c621a424a6c31b1c89252e2ac8b1e8df701042d58f808ae715cc37d490b9e122c9a475c263019e2e1a462c5791c4922b613783d48f9319d43e448a3818a354a428c58512fd20c62b290d085532e4c5ec82a906562f5a407c67511861f266da8d668f8f19942b290d48f8703046ff45a18b4236ca3dfc1171a7d1ef613283931b611b9e13283971aca36ba355ce9d0aa917566628c87075e332a2b8cfd902e10f666f08e5702ad0d8e1d1836307b115ae298886310ee3944219455f80ca1304214450f8d2a3e12273c6951c5d10a604f80c8879f2f9c56b80d116790f263e789a103dd0e86311825103e90cde50a83ed14510c3637e86e6860f159c6fa42e18a6e1492163c2e10a490ade3e38b3c856b3724771852d12e50aa65ec8bea853b337c14e8cb8853f21dc7d5429d866e31a214bc06d1e3109f673a8c4e84f716944d2864684630c7c7a14225864e35ca094c2450251087e2238e04835b29740658a4483170b9447541818d4e1c220bbc5a91589054e40689a1051904a62e481a8806308fc7bc4007800e29b401881d70252299c0a78a6302a62a14544800714da139428d8511056e0aa45478a7f0ea213bc39a81971359054e0038a6d0062139411840318252001c5368031055229fa0a3c7e7115a228c7aa85f0806300c45448a37000e29b409482fd056a298c09685110a3a051c28d82b7151e1d4439a819712a100c651b8153149600c40688a7a82a7001c5368a3705fa04a428d851d0a22089415a81bf053a298c0a38a7305ee29f409682c9129504a6094829f02a504a60a98a81006229ec0038a6d0aa21394531812902ee0ecc1ab8a7f052e0ac41a98a8f0ee22a2c1148dd7132213bc542417782ee001c83d8a6c825305dc540803114f6001c536812914c606040038a6d052e29f42a882b1151e15243c789b302a6001c0d68a6c8303298c0a9800714da13946eb8a8503020a5c1588a7d0f7e2a3a0c0c00714da05dc540803114f6146c28e8a7f076606041528a7d043e06f453982f70592062c4ee421f94c606040bb8a81006229ec53f83b30a3a144451b8147025a25940c5c78115250606540803114f629fc1d9815309ca375c542817714c614742888a8f043e13bc2d3896104fa051a0bbca63000e29b40a984e50a3a144418b8a7f03020a94547818b043e09ec54284ef0b4e05dc114827d028e253213ec153006229ec0038a6d03063fac0eb81bd14aa2a24539873504fe231437d417794c6001c5368181054a2a3c18b818b043e09ec54284ef0aa213942a4878f12de05dc800427b800e29b40a984e503361244543421f94fe001c53684e5025a28dc10f8a8504630c3441a421f951e001c53685510a92087c3c781971365087e0038a6d02a604b451b8a87024e08a424b81d71c3e2a24212873510a1062e54783ab02a62a040038a6d0ee22a2c114827a83032a0453183ab062e29fc53e818b058e0ca42af8180835b13943df8a85016e066a0a9c1ad02a6001c5368549032e0c5c0de81d702c22a245398a7f000e29b428d851d0a220ae41518a8f0ea229f417b8735059226320d6c031043d062e53383071505054e0188a7b1502001c536812f055e04a653f83b320f500c60038a6d032e04a451b800714da054c15c8a63006206e40e681d114e629fc544805d0b8e062c542842f1d9e1f246db81ad05920a9453e418b80ba001c53682b914c600c42728835084a0a94767880f14f9054e094800714da154427285190a92144454781530372))) (q (q (ReplayFast.packedGroup 6 0x169458a80331a861ff4457911719f21fec3f387f31b46124467283f51b8e1094678866d0dae3ad45cd8939042231a236bc0b7034919b634986ad0c8e186c67c463d80da10a2000c59f0b8e0cf444d889d1b6e1fd40d58001158914160658b9a89af0cf45f2913c80ab16fc02a8e930336043c0b044338ade070c627442b88be1fcc0c843b580760ed21edcc330b5600ec56243b59b260fd21b3c08f011a1e4c634433999f2157c5cd429184b23dfa13ac2cb1bf908fe0688b5a834b141421981a50ada37e41d3823f04ea46b45458e970a6e19b47428ce484eb15b41d38df9047e26fc718856d1416280c6fc80bb074e42c41b38a0d130a281406280c7052108fe7188271192e0c3c1d8422b884a135a0d2c5050866069413a83da834b1414219822b137e276c4968929140606941cf87251c5a281411f91a502e6398c73c423f9406276c4b181131336276c1cf8cdf0e4a18446788733124e24ac349836704e2283464b855d1cda08fc47688ef18d2122c44283450672390c65c86e90b3618f436b874d1c120bf443f41a5937e276c496892914161c7c0d28dfb022e05cc337838b140e15647168a051e363a3407b8987164a28320d2ca0b13b61a4c4b183031992069464b83b51d4d06960ed81c103b207346788c4f162a30cc2cf81a5006601ec78343b593b60e7c66f836704e2065c5068c970aba36bc8b9823f11da281c634848b021e0d14441833884571414219822b1d4a0c7c6648e910dd236f41da898b05fe254c17f896912ea1c947c643b58c2233c43998693125e065c2e08c3304fb167c539422b8a0a10cc1158cc90f2a045c0b9866f1aae464c672878d060209f2115c31d0d2608ac1da91a1192d0ed617e8aad04c607640e681db03822c546198cf1189e0174019859f0b8e07bc3f987fd1b6e222c6fe8d850bde17c41c9842b076a2104436894e845709c464b832704ca255411589d08a0b10cc4e48e751bf2031c06283a7216214141488a679d2e3942148c3a70f76431c1878ed717ae0434087829121461c624e4c43314ce272408b8173234e39424e4ca67139236f418f8cc91b8a27ac4da8a8113dd37167d782ff12aa39f417f8969101e25d2533c9c91f5e37146f38cc9216a27445188a6713d9379e28281971866325c0ec81db03822c546788c4f1aca171c2cf87f3228236dc6c2839319be30140b38b9b049e31a41068de381962d6a6e2c11702e6456472849c99392282450189db137e09a433a88c311e221cc6b3869d141a18e487d49c98a0a09bc1ed497b8b9a018c0d54795a16a25cc17f89ec8f270efc5cd478d93c2423c4ef478b898235a2336ca03140e0fb45004505955e1e2c33644338f1a10cc64b850512f614143c9856d0f2a26fa282c7930ada048c5cd91a502d605c41c5850504ca26e44aa8761019e03348928b1516b62744021814d02aa3a5c5458ad11f6237146724505937e090c06080cf019a313c6768a05162a2d6c0d884d3139110ce3c68505086625ee541853e8867098c21987930ada1e564f8839d0a7f337c0b38c048a0b1e341318433173633b435a8cf904aa096c6348c4f12f6070c7648b5a88671e4c2b689b9137e0e443b0843302e619bc29f89cb13a2456c4ca89d2886726fc4aa83b9224a210442289d10f0a218c3ca85050a123a5c4e1807b086613fc6e2c9c513860fb44e54b9399ca37145ad49918c6639723c6ce7519da39843c68a0917263ebc64b84dd1322109474b89711cf645c45184b9393f61d8450489eb1cfa04023c6c78d19d91e4e7308de28f1b13747308aaf1bc6048c4c8878d0e5644246f3478d9bc61e347d78a83077221043c287931d362e4c182830f19912e4e5c989fc9d373a7c4af479393723f844e8478d9bc613745578a03125224b44f889bf1416258c74f876104d20e74299867511da23c464b850119f2122c43982770bc641ac778869d141a18e42b4878d0f12374437485db19961e4c22882fd20b9378e1d48cdf1506378c4df4e7d86020bfc5188ea512e139ee0ed81d9039a07046788b151866313c2cf8f5d17ca0cf2339c6750ce539d626c8cec9cc305d4602453f8a7e46b213eca1f14560fb450b423f847208f411f827c9caf18d42aa466d8cda38bc67b4e5189ba33b2722c59f227d390e2ae90269bbb18d46ee4e2f9c5e26ca3f1c7e3006138be4d786411345271e319876c8e5b01ec298886310ee1cb2339c673138d38861cf8e6c937b19d433989bc951309a45444db39aba36ca6f1c39d073e2762396ce210f0d0a4639682911bc538b633f80c11fe538961398fc6845726d4547822a9bff1c7c0898dfe9c3f065c13881e48457044c182822b076d29ee38a85611ed63f7a0ccc19914f537fe1c982d684fb33e413e8b9a8e771c7c180873a9bb30a941204dd388161f1a6e4c03300fa3e3c6b246179dc2185a6e2c47b19ed36e638f83011ae136ce768835090ab1a5442a4db18b92408a237c54f08dd362e2628f1284631c341184d738bae2582287c383221d0f462cc850e86170f441854d65806607ba46fc04f11bd34fe1b68fac971b42c47f349998d522e3240fc31f103d11be2a5846e90db14cc436466b8cd61e22283c79d1d59139e1358506855b170c273410b93320ab40854acf8ed2429a2a1c5330a851a0612d8680951b033456744b7818212da3ccc289136d) (ReplayFast.packedGroup 6 0x59c6014193848a3dc204bc425081102565f28f7680c305542aa4035812a069410181a508e2018404b809503fe08740e78b150d5216e4312866903a233c40dc8c4f155e15940c98c6904c6339401a824d04ee0f0c60241ff986633b404a809700c206942388aaf091e125c2498ce516b6064c63481ab82fe3bb40c841938c4a1aa410781930d561d9c8358668812b08e403081ab19da025467881a500c2025c67b81ff16b614140308211012d08e661981a500c2025c67b809519e207fc5ad803908e244f43fd87d1015a02345cd821119d907fe0ff8c33035607fc61981b9189e33b409d8c6908e212446728035049e2e6c108c6b522d507fe1088b150386313c2e3813b18d218846e68b9b00ca07fc785421188e235943fd87e71b8e33942488cec81bf173c35781f0812b018404a81d1186502560d28061012e025462780df16b6173c3578cf708e200e489e87fb0fa205fc0568c69011a35a45cd81ff898233b206fc0df19ed07d602081fe81bf0744619813b18d216940fa8b9b08be1fcc3d880de83eb04ec63481d11866076c66480df1eba1fcc6db805d180a059c66f824d0596069a09dc63101e1025e03081a508e2025c09d81cf162a07d46788239189e1b5c5ad80cb17360efc8af8035042108e603081b9027507d603081d1027730cc04b81a508e207d4678859f027631a436b8b5b02fb05fc7768f56827730cc0fa817d012e30cc67881a508e2085c09d8b5b011600e41e480ac83eb30cc04b8061034a07d46348cf903ba071458a8c4f22be3f0c7bf8b5b100212743fa819119c907d603081dd03e908466728203891e33b20ffc9a1214107d604b8061077e2e6c58a8de3012e1b5c0d2417d812e33e403081a508e2088c1078b5b18d20d9c311817f0f9e1f344d08da303ea457c0e2821919e1051e2b38d9a812f33dc030809719e205f40a381ab839e2c520a3c17d19f2069423883d11156214c4538db700c22abc6e38ce50356313c6c28f7319da457c12c8b9b09021234104814719bd06ae0dc806082fb33e40d2847107a222ac4d088a71b4636dc0308c331aca2c540be843318d105fe01c898882fb069423883d1115626846198d65162a1ed44538db70d2a061c0be8c4f067a44f46a18f73032210945ad803d1736339404d8bbf00ca0f9407b8e4882fb30cc6b28b1503860182078c20d0405025e03081d100c233dc04b80df83ba2c5204bcc330b4a33e404b8095189d025e7ae87f31b6e3dfc7b982590a7e2e6a04ac1c500c333b40308095012e069424b8b5b091e339401d8c9708e2037c67c86a703ae33c42ce80f118d2023c05683b50f9e109440181bd189e09fc75a8b9a81e3025c06f8cf900c2069424b8b5b0422325a06fc061012a025c0d2849716b6123c672803b0926120c64b8471155e037c634821503a605fc7de81ff0631037e04787e30159025603081a5092e2d6c2478ce5012a1f3c4d083da812b025467c8061034a125c5ad848f19ca00ec04b8c9708e203340568b9b011e157c634409580c2069424b8c3316b6123c672803b012e325c238809519e21a6410c85c30fe61fec3fa8db70fa2205c06680ad17360014602816719be09240d5826d189e071c1d8409580c2069424b8b5b091e339401d8097192e11c41ed87f30ff636dc3e880cd015a2e6c0028c0502ce337c12481cb1ee2313a030cced19ee03c46788599192e1a6c04a8097034a11c40308b5b02fa33e40de8c4f0b8e037c63482118abe0c620beccf7034a025c04a80f1192e33c434d84710c36170c1e888a71b6e368c44481bd189e091413f856f1b6206ac5cd8c69095a0164214406199ee33c4238849100c2166464b869b08e206f462785c701be31a4109821080c3339467b8cf1192e2ab467c81bd189e09140be85c30c360f842cc869b055a0f442168427114e22ac4578db7110e1ed440d812903561c843ae85ef04da0e540308e871c3503c604a81d7012d025604a8cec81bf188411c8ec7100d025667b8c9718660694238809516b608dc01c80df189e03c4678869b04323d6c3fd861b0c421f4467c8c69015a022c6c640df8072325c2d28097034a11c46a187f30ffa368c45783a501bd03c60e5809681bf033488b833918d1025667b8c971866169404b81a508e22ab4021849119ca010404a8cf10d36350c70089650fe61fe43fe84251b6e1f94457888b07a23d54325864719f217bc2ad86210c3a187c63490730abe23844738b9b107e213413f8d83189e037c0788069024e022204acc33008233dc64b85a5155a178c0e58c4f1a8638044b287f30ffa14a46db8da3115e445c67c823f18d208e47c5897b03be001404a8cc8847f01dc556809b0abe2e6c121805f166a25ec0d385cb086a217c43e82d505a6337c8788cb8812f025c58a8c9719da069424b823e812f2c5464b8097047d051e7de81fe812f33b467b866d162a325c0d28471092233942d1809719e21a6c88581471b8d025e64b8cf70f1a33e435685cf012d05fe64b83b107ae266a04bc495155e033c5cd84c11ac1025631085a30fe61fec3fe8db71b461f9c45781a71f1605fc1fc8649059e0b3404a80970ab61d6c440478d892233942d18471222e229c4558db710a60dbc6e38c4f037e33c2336cb15192e0694336823f0daf125c676466d962a325c11f8ced034a11c464b8cf71866)) (q (ReplayFast.packedGroup 6 0x5cc0818b4102b522b64cd894f1302264c1828ea7201d21ee1ab9122902726544d9479b84c61e6c690480f816e43622b0c56120e104160828fdc8f93061c768425b84b6307c12a8b7684b7096c1288b788f731a5469247a5a1fe34aa3d0cca5150a329a3cdc6991a4d0dfe5c880cd16a50df623384a686cb07e412042738a96057a137c2c30f1208a4877425f816e199477b90b309b60fe209bc5510ba63742076c175026e03b41bf83170f3e418a09bc0ed026e0dfc2b49009128625042b687b91f8a3bec89d89ed143e02cc139838b0e4a38b41ec8a24826f03b418b87a104be0eac3dc813684bf03b4870837f0ad2402418b87a10ada1ee47e28efb06ca029c059871d06fa09a43d2826f071619d475e88ef11e221a43ee881304be14cc3cd83031232246c4f08e2d07b2278a3cdc3171912352442886e91e6e0e1212fc67504d223ec47c82d30a0202ec2f180d51d62097a1bec90f122237c489d43659f720d92076c56d01d90dde3e48e9e826f04dc50e42bf873a38b2139c2bf122a44ea0f0c39f1c5903b61be831704e607840ba87b91c4a27ac48d89e1136a35545f686750d3a22dc3c28e9f06ca2762007c0ef01da003a0f0c27306fa0c5c1d583770e4a05d471289d314660e7c1348675101e21ec4ff87610f3623c4439826f20ca065c0f08ebb0d3a0ab42cc8c271dba3252407cea504e50dde139837d062e203c09381750f72389443d826f20ca065c0f0903d0b0641141bb480f84e60df418b81750f723894752897112d22554819880e9103248c48f8f2913ed1f2613487c890f705d41be83a30f4b0c5c45643d5a11a220406780d1166509ce471817506fa0c5c3d28273135a0f541d189c9032e25ec1c18de512c91e9618b87a5134919ae6ee8206885b1804872411980fe04620f0c6150c021d1c3a1873f13ba0b0c15e8965219e16446e081e10cd638a443d842c997310746a94beda06a27aa5f2c2c301ca0af25eccbd90a4205c25eccd53059d0d6e1ad8786886f0fb421b4b8da0d613323e7ceaf0f9d2e0e641833118c12dc63778ecc96cf3cc465d4b49898e132420e81f0967714ac5f64b35993e2c640688b609357123c4d544f58a5a13d2450cb6d0ee22dc21b2c1752016227c290851d0a2e22841b283a321620db48be80af0bdd0bce38e87590dde0bcc7604b25a162450a454c379058622a4117495786f2255a43dc047008a0b0a2e5c87b0b964652573c70d05852ab633a8e3a951b1eb46954a8b871642a241ac83509f20af2543cd07065631e24eec18903060af23d0c7a113b92a1634a8ca894e72b6c5f480d1167d29b60cb82c083fb0c7c0cb870b070a259437181fc948b0c7c16149d7874e275a0cec70b063e1d8c3b289651cd6067454349d786f238ca4e4c379131315ec0d086591e8925ee2c2858b207a1adc7a246aba16a1aaa4bbc0491fe116f628d85bc92cb0de479c494d8cda3c5249cc66d1e2d00261bc80088f9f0c0c3e746378ed618da497c37920bd0dee3d0837a8a0f0de428348e78f3e2532465c37922290b061bc82c085870de416142bd86f20af215dc379057523261bc90148a870c042a148a78e5229b2208c379082121ee1bc8dea909b0c7c49747b586f221ea2dec5111c71042e08585bc86db0db45c647b186f241d21c3c10b1ccd0e0e0858fd686f70dec8794379870e042a1aac67f0969042e3da838306aa213408b8dfb02e6042c1c5893906f21ec2426c379109a1ec41b683830eb22a0c1aa9125129d1ec61c189b086f33a943ac8379109a0e0c1aa88e70706253a1bcc8a706f213fc1b6838306261cac46587b115061ccc3ac869306aa240c483894f130226a4132919d0772156c33e867b108621143bb848b10c621dc37986ed0f223824464899e92a71e14710425d8cfe09747a748cb9196254c1b689fe92a7232c1aa8379141a2a145194939a2b626a2465c8cb070626ba465c3790706232a473d1271315232e3ac8355133629fc4c048c980f62322458c31f0e1a3a8a455c1871d7205c2453c38306da264a100c38d06020eda085c5630215052e288814b040235ea436cb4f10da32ba444c07b12ed220e55a8abf08f6294a440ca8d159121fe58e8ac908f62caa436c47b1945217e0668ba68cef09a433b84b490a70e44522484d86f21ec240dc5550a361d42403c0d116b91f8e56a89d716751f3e38f8dec8f9b160c2c2876c858f0b8c16347b5870626ca3d8c38313351e5637686f30cfa382a3c9cba50f1b032c5b347219692032c5c146fd8c4a13046dd44f78c4a13da36bc0af029a3c32355c9630606276a1b3c18702de05ac1b383a88c5b2d5c3168c908cdb0f9c1f48bd88cd7006c75f464b897a3d4a323c5691f6d18b60668b968c43159c0b0461f81362b9a30ec56902c117be0ba815a8b971bf4335453f816203dc73945298a464322282cf611bf91256126816719b910d621284dc8867019c458442d80d645f21fcc54d11950f6e2a68e4e87af18b434443d18b3e3e6c6b242e189ca0b821e4c62f05990f0e5d988c50d21023604683b4874b173c0f8436783f2378219cc5cf0bae38e216ace9906e2081a169cde102d50b3e6f08170859b055484e8060855b078c2ed903c84db0d2c372829284931114205423f862a392a11ccf611b09080e0688b5883ff368c2b741d186de09146c841a599ba) (q (ReplayFast.packedGroup 6 0x2441c8be10f5a0a8c77342539f722b34491425192220944026838901da3ee42b4858d0b0e088c3c4825302ba24b413886891f06059c49f8a831dd1094e0a682a70b1a009c103803517be2fc4198892284a301341c480ed0ad23aa47dc876f07ca16342c38fc520ee0bac181865d0efe0c5c48886891f0624340b3831b043a094c6358d0f19fe344461b825118a607040e181c5199a2c6468587352299094e1f28253169631c46348c7f18460cfc2d387f91dba0f041c7835e84a70024129824d1a7233e462e832b038207146c38924863731846588253193d0c5e7dc858d004e081a181c58d004e1e2415c820702950bae07680090b1a009c3d6877d040e44d40bac6c90d661312010c3790c3900661bc8fc4801300a400c80211d4a056c0048303062e0224499892d00f60bac26881750942131448886a906450bae49b82eb0012321c4a442eb8606056c4968009062e24cc03d8ea50032008404483e50eb20c6c58e83ed1276244429b826505d50c6e496807b063600a41f483e720d21b24488832384ca0e5c569816715e10c6e2628b270d6624441328af2862f00a41f288b280130024181cea511f5002649f815b125a09ac00483031292366413b891a8607056c496826b00123ee4491876105d71d546374239816e08e214fc02907ca0fa42b380b71dbd00260ad892d127e14ec499853b1d4a00640108089009a01ec14f9109164e1d143a58008853f01ec13583e5016e1f1c4a481750176036448887d70f0a104a13bc7590ea908e62b390e2846b0de40bc423386f23efa100c389009905e6119804c82eb00a47c184d10cd9056e076804c829708d40264139908a1fba08dc19b20760b0a088c56306f23fb2082c37920b102e61bc8c0481071dbc1ab87ab1809018e1bc815a809b018c4c980831316372c477888510ee21a4392804d13360e443b080b906ae26cc899894f0eaa044c17f898304d63a9c87e899f135e385c64389a9056a26c427082810e76216c09c86f10b8a08e42f840b980c6264c026899b0106262c6e588f310961d84100912713623a944a7408380c6264c026899b01061e440a5811b226226c2041c04d1336018c4c9879102e6052a026c175009a26c42b6898b010626cc0bc894f00c6264c5b888e3135101362b6898b010626cc0bc894f00c6264c48289091b9623b447885f710e20de418d84ff009a26a4075810d01fa14b42ad84f309ea0fac4c086e9064626bc1bb89a322d202c41698de10056298c03289a711aa1a0c4cf40838ada0e0403180830e16239c474837b06361e7c2e5406380c6253c7ed899b00c6253c896817305d6262c1c589811d4e3a944d8881306023f948b988f31352212c2b190850209020e2b4808313261bdc031894e810726c40bc856d1df6253c4c580eb1b960a7c477404d80c6264c0ba898713661d6c1bc8e7302ba155c47189a90ada262c6e588ed09162dc44d8804d0dd21dd41918e2e809b0c6c0ba83791ce6268c4c389b30bde0b0c0268e55130205ac1bb874f0f4626ba031c06313ae262a031c113017205d4041899b13620bfc27f8111135236f4270852d0f3a0e5439289af04d612bc52a83bb10822b7c3c2887d05b23af403185cd07c502e605c899b0a0e0bfc04189b102221e543ce89af04d61ffa05ccfef058a0de448483a304ee0db40b78eef0bde39cc78e80b90c3e207418b83630586079c3a1838682230de4484811113363a5418d83a306da05bc1b185ef1ce639543d180431c5e2b62088c4ff135214b408989b305fe04444d78fe50eb20e5439288ef0eaa21dc442826302720b6403b81a32351044634983ab13661eac3ac879504c61d52041c08313160c0c4d981111352238c4cd91b3136604444d488e313360c9c41289808607020c4c5890904ee266c19389812356209213bc3a302ea0db477d41118e3e0de4181873309da1dbc37783691d423b0408880eb00ee01ec46883eb133e1e147f2899b1d2a0e8c18b889f1dde2fe47808d771b1d020e09386551d2a020c0a5c9b104ee052c4d942779362253c3c1856d13622604753899b1206241c4c985df0eb60d5c1c789a9077214b42ad88430eee122c37486ed0de61de4105899f00f60e3c1dc884510c629fc429867d0cf616847048436829715b44a7899b120a24242b483b705fa0de486389d70c0a1c2c4c989af1b4209dc10589811d3e19d44cf88f100f612d43ee88731d76036c4d385e3014e2f8c0b0814b021a3d2c80e82a31cbd0ede2b6899b076e1e0c4c945df8ada266c27f89b10107020c2ef4791810622b46b589b281070c144a78173234a020c48a45df93020eac753900f13ae264a1dbc72b115a26cc27f83131d4a26a44a7855b07560de44d9835719921d6c1c885df0f560edc2868843108a122c43b8791232d22b64828909115a1d841c8912f135e36848cd9004915b44cc4d88327075622b23cac99b0f06262c17f831f2346322a283c26313360de44818907132a0bf417f8305131626c432a84ff13262a0c4c0827713521d8434986110a0e26cc1ab855b233a30043ca8776932b098c093899b06f21ffc4c58655132622b413b830f13622fcc28389948fff044c1ca875514aa0eec3ac899f108a26cc70b8877130e26a407587fe934b2ebc3b88baa932b0d5c4d9465b8f3a196c7e5497b9736059c66f491586f2) (ReplayFast.packedGroup 6 0x132208c41100991286250804c8cc73d1402646619ce201321f2c3e50099196684b804c8ca7440c026437186e20132328d0c50099193e859804c8b17401c026451fa0160132262cfa9009912d67a3804c86f73bac02643739afa013219bc37b00990bde329804c85bb194402642298452013210ec21d0099067e0cf804c84e30dcc02642138426013210dc21b0099088e111804c816702cc0264215842a0132104c2090099083e107804c841b083402641fb83f60132057c0af0099065e0cb804c84bf193c026425d84e2013211bc23700990956331804c845b198402641f98cb201320d0c1a100990576116804c827307e4026412590620132060c6650099020e0ad82dd12e20de450480830ad2158c2b38a330f5628a43ac80c113f63ebc3aa89eb074e3b0a060c759143a0d5c1e691271462299c4f540a589d2162c3b182cc81070134287808306f2282449e89cf072e02947a380c102ce04e409285948273273c511868d09b219fc68241259412273c16e8971218e26dc4f582790e4a0bfc08987bc818301341bc80a502c202bc7a38a091f5e143c16e8971127a097c16780c1218e0e9c01589fb083e049409a9181146104d6026870b0626419a092ca09139e0e5c7d7808306f228cc3d5825d06ae25ec3388c9704aa441c0788c6881830b744b88a0913d60ea43aa81350eb228ca052ca09139e0e5c026850f01060b744b8893d01d6043c07e814d1452057405282cf0056030450e825f02720e9c4fd8761024a285426e83371b161cb433888ef0f2d04e616e89710a5a273c504813913d5097e4e78a230d1a19fc25a40c1927a00ac16783e71412273c1cb82dd12e2097c6a688ff144619fc0608125010227ac03a872505fe044c0d1882905b1097e16e8971145214b45048faf139e013450a813913d60e9c4fd83551446225c338906b098a0972052c04d0a1e0574041814d139e0de4504893d014a19c433f8a231e96354c23681f90a26147c28c8417083a407c4fd825f14661eac1ab803484bf0e6c12f82310f590296026850f02ba020c0a6810f14123ebc052868d20d63d2c2368b4903f207c487589fb0bae173c12e84c509ba27ec3b082dd12e2043c514852d01d628244e783971f5e04e480289eb05fa0c1409182f714620a9c29d8be2898b35346e9425d9412467c51940a580360134287815d0106053450489cf072e3ebc2628469014a07b40fc89fb0ec219ec51180c104b919ee026850f02ba020c0a6810f14123ebc16e8971127a433486085a1142a38a41d4807b15ea083c104830f07b620d488f866f85ca079a262c4b508da407a25aca2309b238520aec083029a03f450489cf072e3ebc16e8971009a24f40b3859514461a3433f84b516be28540cb8c35067e00e43fd87fd0fa2222c0ae802b011602b423884d91a0905760368c51067a341468484d90c2a111423887ad1c0233fa041c379009a24f480590990106057480480fd07ce0b4c2628a230d1a13644e7867f1821020e16e897106f228242b48a330eb2020c4fd86551f5e1d544f542dd86f205cc3378a29009a426450e8dfb071628248998ea5146628c48b983cd060227ec1d389ea85af209c1ca8efc826b28244e7839305ba28a43b383750ad20c9c8998971104a14b417f811314621fbc3858841108a352c56f88770e4a0b5c09a827901d634fa09cced91f5e21dc09c466d854e085c1204669901e013232fc37902b919761c9886e8c9b15a485645099c5a14243e1461f8746187625787508c0b040c385892e83ff36dc0ff45ef832e0c3c15d45df89de33d20acc1590aa917360968f9700f9172e318836c826f1d643b089fe8013002409b45a780121f222d0c00917b116560048f288b230024592458d801222aa0cec0090339161e00486d68a7f002429f436780120d9a2bfc00922f90b4e00482d2859f0024167456d801236ca29bc0091525141e0048a7c898b002453143d980120f62257c00910ad12860048b36886f002440f43e98012367a1f3c0091bc10f96004913687c7002432643c580123d321dcc0092275055e0048156876f002445243ab80123e921d1c0091cd50e6e0048e40871f00246e8438980121f4a07bc00901ed0d06004834081ff002407f4387801235721c0c0091abd0dee0048d4486db00242ca402b801200aa1b1c0090a4a45f40b180a4816b02c405a8323801237840b642f58bb60bd218bc65d00990c0e773804c84a70dd412942eb8d82052a0a7c14f029a0a7e82a804c845f08bc02642538ece3e72128d0090099078639281e0847315e479140298a9a3c0a013c009030e3ae2004c0271292056c004802907ca3cfc488892d11f60c1480940b7816e0132119c15b0f51002600489428443197c0264175878a3992099c173046500a6014813304720132099c009004e056c4968175127e09ac4a181330b2215fc38c87af196600a42c685870cd2088c1078221053e35fc79a8d3282eb0e6c01440eda12a0132014c009004e056c49d8943026616442bf8719126e03b43d4802907ca347c1f68d2d09a624ca076c9370012250c01381331292056c2c8857f0e32163449f86670f5e2182013c04d01da3ee4004858d004e2444103892d04ca05d4128817304a6250a128c0ed125a3ee4175892282eb0134076800904a205d43d642eb8ad20e240ae826501da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4c032834a86df0de43d18089034a08dc1178907129e2aa4036863d02c612f41a5c06113220d2c2c3419386f2069411b8c93129e30bc1b78819032506960d283790b92170c20641a586f224f45ac8c2f079633bc0e281db189a069440087f5067d06961bc8cc70112069461743cb86f2056c044893d0296027c4018b13129e30bc554859f1aca1ff444583cb07a217cc3498425085e33dc671906f091a12043358fd50f550f2e0ad894f06f20f2c67b493d86f2200c589894f185e056c0c9820d0fe61ff4633888b03fe31340e28cef0b3e170c12e8cf7127a17cc39987ac927b0de4212842f19c6124426e480386f207746778379185e167c04481d9198e063c3f98db703860694626440d99de071462641f386f20a3461741a583e60692044c3791732200c6498089019e2c4a0c9c379130102261bc8803192625c4617894f011201640348c4d032620043fa819119c6237c7068cee81130de44a7897712e2010c4018c93185e24f46778949081a02224a4c379129110361bc8907008630bc117809b0056037409380f7177a00f40f7803d081925de1bc8ce906f225c44018c93185e260c0e5806919de167c05b897719c606443fe888b086a3dda4c1c37912e2200c6498b99185e313402f819310021fd41bc819119c6124422384dc92931094223859f1eee338c44e80411f3d200e1bc89711732260c589820d18ce06bc406880306f2070c4a4498380ee0de45cc8971185e2c4c674820d18ce06bc40689a11303359467788df0322338a4b8c37917322d644b88379046e07741bc8b5912e20de411b81c306f230bc6778b59007231347228f7292e3032c58944f9884a13e24a7c37919d125267b98c4c928716bc36f493f821e066a49ec3790d8633da316c3790c591ef628d87bc8df70de45378aa514b22aac37d8a7692230b0416186e512211e3e1bc878e927709740f5493796122c0c23d8ac2926710bc63d48cf884a233a497c5d720b522f60218099117912164968d311a5e1a5c656446f890a11ba271c4e302e11aa636986cf0d52172a12dc25b188924b68828caf0d2a1a6c6584585978e2f2434a8bc4824b16142be838f02490a1e1898389050e0af2492c5810b1e199c4834923974a059c60844238846149248dc0cb174d0eae2d783aa8e232c5c67e842f1a011c06380871106d914e63188dce82330de45ff40fb81f614e408c45d9870e17646ca47bd8a3213a43de4109950626fc1ce89f081f7042407d44bf8b2a0b4a211c06f1dc212fc21148d98ace236248ac37916b510460cb841103d51e564db82cf0f2a15fa18dc31b19550ede1db82fa8d071a0c06083da917714c403d88bb22dd24461878292921b16a42d58d169213040c46449078306061c1174905a1021552481c5951c3123fe71b83368f1f15a43c7449f82aa36a424f82cc91f71dec3b648eba0ee0d3a474cd370e6a34ba473c66311c718c4312822e91b302dc25448d586f231a2452c379192d1e763ce8dbc82870c4404c88a5028622f6032802a91670c048b944378e16277421b48ad94ca2a8c0968a48915702bc015412f86f204ba0b0c37902c122a653885548993131c264841d0d661a2244ac16d112a0f9a426c51d0a3213ac426453f8a26145c03a415f8ace14fc0af42eb85d60572452c0430096050a44fc6c70d7208da442c3ad193521f637486f2878b37d446c83c4906b3d4c788822e8f23369c1dd461f93ba187a30ec9dd0c3919a612e8790833309740cc41b38c0206ca100c2010cd10bce2ad82f2901f1b9441a4637830a203a2e5c1870b950d9612f863684e309c41b246df83121b7c1b6478986f21e221e4c15507910d9e0ad83668a871c7c2a145878166161a2b6d0b10ad91bc60ad86f090df0ebc655485790ae0572431cf531c5521862a6835290b701ec1828a4a90b3031c32b48578d7e052a426c075005520e605b8221094920d61a589c690632c54597877116550dfe1bf8c84804f0194013482997ce2dcc0678ad682eb05d46d748278166067c11b4825872e263a40fc0c7102520768b98bdb2151205642c88148caf043407e802a878b119432b83c4902703f40868026901f0264036802a8fff1b4c23786ca8b97173c2e545ef850617ba3e9c70b14890c6e69486971a5506ce18a81b2847708ec18d4493892622f23e4cbe7167a03345b940fb81f600aa3e3c7610ea903a6074802a86eb1d9c1ba8350852b166414a47c391d62e1c0658b4c8c3f1444274861e8f431e6414283a88f371e843cd869b1a410b8625782e08f7b17841b647b786f2057a3d4c379154d02d605a91688f470de4601479f86f215a43858d4a8f2b01bc015472792fa13fc3d6466d8e4e1ca41c783370f1d00d61bc80348c9b0dd42b481731fba19b47e2404d8c9a0132302c605009917be2f7804c86cb0d9402645618ac20132137c26f0099169e2d3804c8f2326240264199833201323bcc9ab00991d3e454804c8e7740ac02645918b220132392ca6d009907f60fe804c8b0f161c026436786ce013216ac2d5009918de31b804c8def387c026456d8ada0132379c7b700991bc653d804c86d70dac02646ed909a013229bc5370099141e283804c8daf2f5c0264385870a01320a4c14900991aa652e804c8d073bdc026450f8a1e013233ed099009919ee3e3804c8ccb419c02643998732) (ReplayFast.packedGroup 6 0x137611084b7832e08da251c6e90fed0b5e308831f032e24ea0a1d1a51e36224406280f68043056c0a18a1714020b5c4b383050042286480989c28043056c01089f31402050c50b82d712ce14cc18289c30ad21c741cb8265202235c443e808285af056c0a18a17004227cc5009133143244b44cb8dfb13be284c1c588b28287050c75289668287056c0a189df14020bfc4e18397004227cc13283bb0eaa21043ac87851432230c3ce8082828700843c189f282030e5417f811305ad008601081011d4a285a080c02102b628041c88327132e26a48998a188043056c50089670042285c84991808043259c08089df0042270a080c15b14021d8417f8755020209ac1ab8083190e2862010c02102b60c4c50087610722431c49880b7016602bc507855702862864169870b029a1992010c15b14020c4c3b08391064e431c01084a3141e050c26e44a382b628043b08327032e128c50c835714fe12dc04180ed1421128e2b3831309fe196c06082010cf61c2c3c78635223e102c4c884a3116a41ac2898e6889bb056c5008967138609948c08a170ec224c423885091422155c50c8197190e1c2c04184dd0cea3a7c6c588f1073221cc20e869d098e18e44d5c5530f1d155e0ad876112ce28041ab8377224a020c50b825d0c2226aa010c15b140209944f9810d0a1e067c01085570ac628644d48777142e1ba418982c2828724c42ca89c30a122842099d0c702e646940998103028522ae05988aa90df21bc68349ab832e397a4d4ca1313e60d5c8ad47af82b61ebc01a44b1822612c244ec3c106bd011e0218047046d226e37286dd058100c62cf8ddf113622746d187f50062000c0f749a7832e291211ec23d1b4a434a4d1c183030e080221bc31f086d1ca62a687b687131d343a98729071110362068088933f05341ed8bb4881b103434a867c86f32db45d580cb165504961bc812493370de45c942eb86f20baa492c379124922361bc888c8cb70de432d490786f2241a473c37911cd26561bc90ae920b0de4482468386f21a0a471c37911c523ae1bc88ea913f0de444f482786f2209a418c379106120d61bc883490c30de4430485786f2215a0afc37902bd0dee1bc837a8cdb0de433640b586f202d2128c37904a109be1bc826e8cc30de4330430386f20c0a14fc379053d25ee1bc897a8ac30de42b0427386f209ca334c3790cd11de61bc87788e770de439d459186f21642310c3790c410b561bc82d48adb0de42b643c786f20f1a1d8c379076109061bc82408bab0de42ea439986f20e6214ec3790539264e1bc8fb4931f0de48dc42a986f20aa24c5c379222526261bc916893070de4673498186f243da329c3790ca508de1bc823692ef0de483b465186f219424b8c3792161253e1bc8f9c92930de472c493d86f23fda448c3791fb920661bc8f3a8cc70de4331415d86f20572402c3791b110e061bc838090070de4672480186f2323a3eac37919c11e8e1bc8b968cfb0de467c463d86f230ca0a5c379029508be1bc822e8bc30de45df45df86f22ff22edc379155d0d461bc8350869f0de41a745c986f230c22afc379192113f61bc8b56896b0de4588435386f20d4a1a6c379069912b61bc8afe892b0de4676440d86f233c21e8c379189d0f2e1bc8cc886df0de467d42f98a360be4867405586f2015218cc379192e0c645ad434b86f23764427433b98da31ca13fc673010509362348554847b119469e420386f2057424b822e83e7062416040718842149403885e0837343b41b641a985fe0cea0d2c3790cf905e61bc84b481870de4061413b86f233aa061d11100ca10a40a5408986f204ec6498179173203345ac80b706f205e45cc813b192603345ac81a50426319c049823d129e033c589808919e6075c6778cf70d62136425681bd189a017c13f88050faa030a0d2c379011233cc09d8c9302f22e640668b59129e08bc04d846f185e300c0678b1319ee1ac40ad8aa9034a13742128447029a01846718bbd0f5641243bd85de834b0de409d8c9302f22e6406680b716b105e61bc808919e6253c67b86b10276130477984db08e210940bc8c2f046e12440d2417986f2253c09d8c93011233cc0bc855f1626084c101417986f20224679894f19ee1ac4779813b016e05e209dc15b027506967008ce282770de409d8b99011233cc108894e82770de409d8b59034a313402f80cb1626073c1bc8b59185e052c01c81dd03b233bc66381f30fe636dc13a8dfd19ba0b141648cb7068a0ea209dc3790f4606a4589834b06f206946268cc700ba0224679813b18ce086c61781b919de0dbc5cc816719ba093416581a71fa620021b7c3790856338c46f8ce88697076c1bc81a91626086c61787a3011233cc09d8c67034a313467781b986f235943f98db708be361424a8b9883530de43d1808919e604ec63381a5189a086c61781dd03b233bc2e3859f035233740b3880b173106a61bc8cc7185e09341658f7b035106961bc808919e6070c589894f0d6a06e40d28b9901962d646018379011233cc0e18b130d6a06e40d28b9900b630bc0e28cef1aca1fec3e581c1198e02bc05b80b302aa05342378bbd231e109421784fd19c506961bc85db11221e2c0a54089832e02220c9d0c70c6d02261bc836f189a1e8c04481a5046e08bc483894f1552058c05b81930c96)) (q (ReplayFast.packedGroup 6 0x257c1aa875513b226e427f89f90a5a27fc18f891f032e06cc12e8083082619d447688f10bee21cc2ab85e31d7506ce0cb81b3050e020c3d5856115110a1e0cb81b3218e0c7c30881e3036222ac0ae82370c560a1c250455b84ba020a251c5690e3a35c41dd86e910821e1470d87570f1e1fdc18b87ac86ab0d544f841339bf6247c09983a886ab09944dc420b820605e2095c41908a9040664389f10c0a1c2c18f895f070a09e408089d9041618144af89f1190e020c385831f1372099c084866501d601ec3c883551d7622fc039886702550406041826b02010d562b4850f0e1613fc4f881270bc61a4c18f8197070a2f9413c810113b22f8c4dc81090a2614ec1aa89f71102128c205840720d639a2251c5e312be2b3425189d9137246ac33a8a7f13fa40143cb82fd11da23bc47885f70fba21cc27f819713f214b42ab876f15a61f4c1af807b1d6e03ac41d80db017a3fa439687d11201155e27f89f90d261eac4ff874d1ace156c4fa87b5054e05e2251c1370ad21d5c4af86930aee27f43d685330e3a128c2ab4577826e1d7c3ae875912be178c56689d9123a24843998ad30bce17ac44c85770ffa20f46df835f031e1bd40cb870b0b912b4e29d831515a31c2c45a4acd82260bfc1ca826b1e3e1d5483c8417026e27f427d853b13f2116c296807710552ac620b84ca9447102450bc53b082e0082488c1690f4222ac4e484db129e0ea2486c7a11155115e0108ff908ad240e0538a2291f702141f346a9882e131a268c25d0d510f1626883c48737268c1cd48e39562258a143c593050d22865c188a4912b228448a4157809a055a126c5670499202636e88fa8de7061c44a4325809e0c92058c0b121b50eae36e83aa8a83167c48644db8e56285a0f9c18303e5109621284da88bb10942a04405884a1012205c4250815101e212840680431174010445588aa008222bc457004110062008020899f133c01044d389a60082222c4450041111e223802087f70fec01044418882008221ec43d004110e621c80208c27184c010460f8c1e0082042c0850041180e30180208bf717ec01043ff87fe00821fec3fd0041100e20180208c0f181c01045ff8bfe0082305c60b0041113e2278020887f10fc010444d889a0082229c4530041110e221802088a3114401045358a6a008220dc41b0041106620c80208a7714ec01045cd807a17320cec7670339185617f8fe50226389a09ec13d02c10a3e3798b26822b154c7a9835081f703ec08a411f823e0a3a2b0c8e30d1111be460869e8897146483644098c2a0082173cb6121be2e7a0fecb9d16ba032c58b413f8a46145c3a887810ea5039e1c783371c2502060408103010215a4073813f0cbd039e040856902c2202408d40c384ba1b34347822e8103231c024808108122b4470285610ece043c724801d122102062b4843d089611bc4638f410092385c6e189950af215f42c087131c26380c2a880c305ce07f4398808103b2149411b80af1156195c07382c085cf01247a088c708de112c21e8e171b86265418780c38e260af470985510afa380c4b282e717c62f942a985810f5a240c0618d9c88df0ef470b918888b31164010846f15e528fe24790b88de734942178d14864b12446e1432188b21bca07cc11701f20c9419080450b2913ce51f872486b714c41ad84f2956325d41ab895e955f2bf464180d116a12aae12e81970cc52aa60d082368f9f27bc51a89750f9e3b6229ec53d00412a9e5948fcd18812a9618f82ba80632f9c6088c0d17ba00c45e54a93981e304434b8be6951b0a2415d47118e22273a542cb7f004129f606087aa902b195c0b0446f994210bc652409d813a11ba3d1c815220113f625a87a3019613f222dc45b0041231e4638e170335135626a802094f71d9c3d54a77821e058232dc4b50cb6157a537c2b914db08dc2da8a30895f12bc1194a678d7a1eaa531c233111929762e38efe94b31df43d54a4b8e7a08ca44ec54d0cbd213e193889c8de710bc01043d98ad2213c37987ac84a315a4287825107b11ea60038ab106561ea2522ce17004128ce1d48dfa946308dc823815c945302040104a2381d6058250ecc8d13b92866275857e87630ec44524a1786263ff220bc4170041285679580209427088406087a694230a241604a0f91560a242c34a0d92c22c820adc2a3069904260ad81088f43056c3d04a0b82b64632393c15b0e4d28260ad90aa937b056c4de46ab82b61aaa4c9c15b132521ae0ad886a9257056c495492782b6249a494c15b1251280e0ad8a02940b056c5024a0782b6281a500c15b1419258e0ad896293e3056c4f847a782b61e9a3d5c15b0f551eb60ad87ac9383056c4e049bf82b626fa4fdc15b1415276e0ad89da93e7075c0ef82c30c22077c0eb8d77057527ae342895893c702dc11089df84ba08da105c20b0041275e0cb830f0585273e22c8020939316040c185930e3207ca4e1c5631c2e1c54231850f081126ce2a5855321050e2618f8388810f021c01049b182b61a3454649af874e0a0c1a749ad9cfe00824d4c4b5162e0ca457d4967832e07aa49dc5b306d924c612e8197094208ba32ec2650cb922ce1828dfe90fb17ac0be45b9846a05742dc86668f3b02ec16747838c820222262c31f09890ea60ad83a88cf70d5c01a465b81a213f22abc3051ae1) (ReplayFast.packedGroup 6 0x572191c101013e009c3358b35155e0ca42ed4321804605c2155c17100460aaa181c189030e25c418142ab89b20aac17ac68d1a550aae26c8d07092a020c17a8c79065626f408082ab10090bd60b884d902da0534013890b041230fc17a8082860724f408042f59a0e12544de880503b2076c5938d250f72121c694820f18f10b2e04f88630cd50b2612e8aa8856f2864015413d88ca1094233854f0c6a0f1c0b287ad056e1cf409e8340856f14ec26a87ac84f7083410d820084c31654263424b808a461a123c01b230d091608084fd15f6290419885550c6a2baa121c25d05420bd424c41ff886a136429d84170afd07560c481831549074620c80208397116c21a828e834f2f545e78fc3167105a624286cb0105046626c803081d3195c07441058a2e148422a40f78c2610243d640dd9026057204ace01179900c60188c14808f230434e40318062011c5ee8119012a0e2c195810106ea1eaa04ac0f717ce00c406e8c09008e065c5e58bdd14d20464603810518223e843d582010ad2013404a8bd108562dcc261864702020ea40b480c70f360b6c174865f1ffa195a04ac0dd012904160cb8bcb01ba302402381910fe62f740ff8bd1012b07140e1809481ef00c407b87ab032e2f2c06e8c090b56010408c876f1db503de7d78031832e011c12e822f060603dc60a86a5006203ee399823281ef065c023825d045e1adc60a40dd832e011c07b80fb03160374082418b845e12740ae41058106011c0cb80fb08e203dc2f18bcb17ba098c0ee81c515ae2f44019880b051a1fcc3fd81ff0fa205fc06b87df08dd03ee0cb804701f608bc07b814b009e30543628e470f5903ee07b85b1032e011c07d86bb02ba013c04b861281f703dc7a08ad7008e065c5ee80fb04462cf40e28bd11f8630442e7839881f703dc7a08ad70b62011c0cb8bcb023205747e6804f1bae1fe4723809709da0f046df8603182a1e9c3b7878106be304c3cd85a90df2062436a833681ef011c0cb8bcb181a167c07b8be7045e05746eb85b7093a013c04b8f05031e305460887f90d4a1c246df80811e4a062a07bc197008e03dc0a585b701f6041477280628317305429a84ed032e2f2c606859f0ede0b743c087231826106437c86d506d905de0fb835f0c321dbc33340fb832e011c12e82010f56305207bc25d008e065c60a80f704021eaa07bc25d0446303c0418c0d0d2a304460a906b009e03dc6e185351f421eac20b872280070d7c41b88331342368c0f78003223903de0cb8bcb0b3e04642f680f7009e088c60780b7012e101c2dd84ed18261dc42b985f481ef011c0cb8bcb17ba052c59e85b71eae1fe43f280f708e205f207bc197179600e404b840500a601242768bb115ae01ec07a40dd8d8a305204acc0d15ae0c846044047808e006404a8c1501371a4c3d54095808e02543e48209008e02543e4820f182a303c0418b3d179600e408c86b31822186c04d8c1304f611c415b81d500c5026e2d287711f0e05da04ac083012a09745f34095812a011c0cb8263010608dc3528c14812b020c1318047079e037404f809b1822019404a40dd842a075c3664095808e098c1e78187046e037407d80948137098c1e7804500c5011e1068217104e03dc1068be7042e303c1098bcb0232011c32283b3064e2fd460a90b70ff20f041af876f1101011e1068be7016e085c02380bb0136029c0c38a690316301c0d38077117a034c3eb881103a226fc60881cb048a2f420e8c09b1eca130c878834902b226da0e5c0bb03da068c0e582610ce21b320d3c1870136011c07b818b180e30540d3806d0c6e208432b89b6834f2b5c1068be704262f440f281d10a7230420c5c38b064503de1068be7042e303c3498a93074a0f4a023c20d008e026c5b98be71052084c10b8bcb181e42dc3f987f51b6e205c07b8bd100be3dcc7b381a7182230340ef8bf505920b2c5f790f1180d03de08c81c703962fd41e98574808f026c5b98187042e303c1068be71052090c1258247008e084c5e88c11180e2f2c0e380690396062c47382ad216e00ac5f78327058a3e243f940dda30e037404f915081bb049c5e58b3d030e00ac06e869901ee2ec234cc0391f2103ee3e483cf00ca2f2c59e85b7009203ec04182211e82025c7ac8c0c81f7012401586930d32303460a81df1e923d0422680c1230e03ec3d34881863e08ca433c76704651b4e3698082907b184c0414645820204645e58c0f06ae169485b87fd115e191430c8662812b2f2c60a8c090d6e1a940c885ab181a0254608483b86a60cc4080479b97ba0cc45f746cd8f361b3404142a985521fde1a681008fc338dc07347978c1e020a095c5ff02551d7e2a581608ebb08841fc472388aa020401046f58ac629da31dc53522d9099e1338675072e1e5c3ae91ab21ea1a7c34e87230b3218ec3f0460588ca1aa20afc049080d04f620c852480ff01fc2b3813d02bd0c46188890881db03b4041419b83362b9c6e141378106183c09b45e7801e20da2e4c2d7010515de217845a8ac308840414557881e37dc20b443b88d620d21aac0b7012d06ce422884710ee1f74098890301b504de269841708a904ce2f1843b0c1d0406099895f020227f429989f1060a04dc4dc8a8304ca128a09bc13312be27c408089fd060a27fc80989b8820327c408081370266))) (q (q (ReplayFast.packedGroup 6 0x1fda0a7c66b041e0f6c1a740a180020b2c05a8163077204846fd80a10cae159c0098e831c1e1b0426a918707a9028600082cb016a058c1dc81211bf6014c11080dd09aa461c12e83d4808f000429185210a3a145c023816f029a02840a7815b00a615fc234824d03d21d7432884d5021e102a0f4ca7d0002145c291804702de0534050815b0a3a14840a780530afe09340588633046e03742df8425088a0ae4157861d0f59056e023816f029a159c000851d02b609347418e0f0efa299a0adc04702de02840a7814d00020f9c0288237044229f2050c04702de05340508a7d02b505b6195872082b7011c0b7814d0ace000428e815b07b63a0c1a7866b0296060c02883e682b7011c0b7814d0142037400085670246145c24084e3032e052c0c380f78f5a06743d540dd8ace000429185210a3a145c25283f900a609341a7857f0cd6060c0a540a18ace000429185210a3a145c36486bf0eba1294126834f00a619ac2bf818310ad011e0008163016a061c1544001814200040ec817102da028400081d300ca053406e40018002056c023400182e202840328dfb008a461c07b800082b705c4050806502da05340de81c301b9011e0cb80eb1bf6028403b81e304c609740ad80fd008d056e0ad88f8808f05b40a680a1008a05c4013814b0c72020c03b80bb0b2a03643ef827f008d056e4b882f11252040448c82ff071a1e42050c20104ba05c40b68201000205440a6814f02b60a6442b8235055e0ae435b831703d21f141198657014235d440d429982b604340b880fd02da053c2ca8201000205440a6809f102601b414c86a50d6e07e4110862b20861ef44824299846e0a8c15782b9176a384c080866b0a22146c11987510d86196c54a8299100e28f214cc3291535056e086817102da0804000810f029a056c4c882d710cd056e11a815b0d7a1adc080865b0eba42e44e7871106560cea100c00102da05440a6820102e20a640cb8a5902950a662a8809f05a108060b8816d02a2000408680fd053208043d580010f1e0cb638587ac86470c7c20481e684030874100859506430c843d3831f14390c860c48781070a0c7c3d64201877e1eac10084d906a2040410082dd0f5241442aa4299800205b40a8814d02e20c840cb815d013e410c1a789af05320652190c2370572384c3d543038e921d2c22c843508b5056e0ad885685eb183c2698a1685a329ec33542498e8e1cfc2e9842281cb0a3c4e740d181a219ac14e40d1820219ac048c30316cd00060868000804731c47008c22800305b40a68151000203441918023012237d417a409180460c8c068817102da05340a8810f00020c8407e809102020cb416585950b1a009c212806d22d6111468782491a6a2cb462e8d3101ca08242cc85c7198631141689140865b11c41ed84a9069e1194151842522d631140d0ce011a39008e19180d102e205b40a682cb02a2043c000809102020c8404f83c500460324013805900da0cb426a81a1133e08dc44f86b522c9068626a84810816068432885b10d6a34c45608d0f188a31740838e2b05a2330a196c4a7078e0a2c268432382e205b40a68151021e000419082cb0122040406886710492027c12e885904fd096626784d504fd039610480e50b1a009c14c806d03cd092611b8169054616cc1a783f904920f6a068c1710596043c0008321013e083c110808301a20c8c64f8cab065a096462487c50cad0cb61078215185228fc651819101fa204c3f9802700da36dc57b8f7f18910c8e135885913790346000822102e205b40a68321059603445b7916b16d10346110820f013e2164011868d004e32c40688b2c864300046fd817102da05340a8810f0122040423882cb069a0d4407282a30aa21da43b585950296141c110868d055609fc5b78d3118fa311417cc59f02f9024619380910bb60be448a8471053a235415382a306de0c8c31e4091864e11c40488b61064231ac1988cbb054e0a8c6888c37064716a40be432195660be604f866a81230c9c048809f05f20c8433542f9813e03942c6829900da0be43354091865e0cb4194832b08e20b2c5488b4b18c60a9c07282a318fe052c61185a9053218e41108039052a020c56283ad0ff63b743e88773015a022c048802b107e01b403288b70d410b2e0c4818712e2040414e82cb06070cac1948c62859706240c3897102022d9c14e4001821e05b40a8814d02e2000416580fd0b2a06242c081830b1e053c4b88ee5029609740808667053a263c3b78303097a0c842aa877f13ba076c2a08edd15062d9a190ca9d06522aca165c171103e0002155c3a30c0611742e9400182da05440a6817105560c8400082a30646009c1658a531492034412e8a98864709740ae4001855605b40a68001069a040449e819705d50a56666832b18c90006191817102da0aac1908693029a204c0138209077e0164036837504561ad436383cf052a0f4c5a38b6b16de09640004295988230ac6218c21052a0b4428243d3867e1fcc6db83d31a6234d426b8c5c87a73d6462c82591ee10f3e5b08c371a1e3d6468543759a0e34a465f8b2718ae30fc2d282d11fea450469585c112a10c8e0b8816d05560c840878151029a053c191834f069a1da4409802700da01bc0cb823721721284485834184561ae4353895908b50c8e1918337832e) (ReplayFast.packedGroup 6 0x974033407f80ce065c12e877880cf109421a848f091a065c05b814b024a1964417805309f2380c033800108ca059c7de87ab03d1019e0c380b708ca01fc8c3806500ce225c0b8834920d640942054125832e02dc0a5820b034a0584029800102ce04948c3801b0d1e225a092c1610296061c27c8001024a014c08781d7081507a65298a49019629820ebd02f20d64572092c64f0f1e04943d683a90eca0c7c15e83a30cdd074e5b58ba901962ca20d7c04f06a905b602780b7080d04e609c83e702e215fc1a284c50e61053e3958232822b1e94041410581061eac3468484816314942aa8fbd016103de269808281bf218408040dd86a60a8c1b8409d832e027412e84ad01ee2c3456e85a9013a020c06e8b090ee2037c585861b0d2a2c1c582810515d208345618039158a1ff4457864908e224dc21a8444820b020c06e8b0901be2c2c5828695160e03dc58684ad0ee22b7404e8263147207b40a580a711be2c0c0c887f30ff2053c6d183c108ee11cc0d7835f01aa0cd419987dd0a8d037e07b8b0d095a0374584877115ba045458085f50ff20f041af832701be2ba41988af9160a04140b681e6822b03dc58684ad01ba2c243b88add0bea1fe41e0835f06562ba406fc0df21d6079a06ec09d041e03dc5868add0b52088c5618039158a1fcc6d181d301ba189408a84f703cd074e04e8b0503a62c2c260824283a702741078ae904462b0c04784ad01ee2c3456e85a900722b143f98da3119a0e843118b0115ca07dc036832706622be41728fbb12c903de07b809d160a2c3c36487aa82df1b24041416d85ca0ea207bcb0f01ee1a4c196415b8c8e040207bc09d01061b24582409d95de259c04e8b0b160a056c584869701ee020a0adc967160a1ae458787ad12ce2c1435c815b092e10d4204415b95de259c5828b0f14762b0c3f180cd1596058c124414f895a1fec3fe87d1115e05fc561822316121dc44bc41159b9e2c3a06fc0df013904160828acb15ba027457481c510162b92082c211013b2b540828b05032e027451d8061029a23241d582c2820b2bbc5618105046a2c142e786ad0f1603345654105822a0414565411595de033456141058d461bf458240f78d862c3a071cb95019e2c3a06ecacb15d206bc58540b18dc2271a000c055020204140c380010a46148428e8517021a02c2050c105000204844094055820a00040908813064e0284082818707720154000852101ee0374071816c81bb08dc15180dc81c737ec000851d024204140c383b9064e05bc0a880f70142048c07181150d1e3d44009826d0412053c8c3844702b6074c1948b61186e34347e48cfe83a718f4401899b1c01056e5a88c2b19823f2465e414f82b600d208ac32700aa0004290851d02de05440a7810481ef015400085210a3a05bc0a88d59014204140c383b90a46145c08a816d0d9203da0b6c635098d03de0b78151020a015400085210a3a03dc0a7cd530cd503de00085170a3a048c082818702de054407b8f50822b061c11b80510afe24e42d08d790d6220243d683a5055e1d42050c105030e0ee402a8001024214846fd862b1cba083c050811507aa1a9435e84ca822b01148c384d31271028600081050c5639740b78151030e0ee405040dd8632037419481e8814318ac72e812301c6148c290851d0a2e395c107826d022a1eac05041158efa0282082c1050002043402a8f4b07ce060c0a5829f0b26062408a814f03b6077415e8a1d0f020c220a7c001021a01547a583e70306052c08a88570f561eb418f813e822b0154000812105960ee47a58656816b0404048829c80ab02d412e814f00aa011c000812309b204540b18019131604040cb814b205a3cdc3d5893c822b02d4023814f09b2015400081210a42147428b8dfb02de054408a804503ba073c8c38723029611542db8daa822b05bc0a88047029e136402a8115021a053c02a80010a46148428e851706c6060c1658321029504560fe84fd0aa60454122816d0201053e02a8105829a0ee40c482a8816b000409080b5029a0ee48a9816e816b0cdc02ac001024210a40c383b9008e3d4c000812301c6148c290851d0a2e05bc0a8855504da0154050825d030e136424a8d0716d232fc5d38329019604045938045016304e42bf40a1830e0c641ea80dd03d2011419482010afd015605880a10002011c0c383b9024237ec05a8045230e184c0a7810500aa08dc08783bc829f061c1dc86bd096d02d605880a10002011c0c383b90a42145c05a822b0d7a1b0c22d893f046d02d60b78151030e0ee400081210f86205409c89a9020102c605080010a3a011c7a9816f02a215540c383b909b21f0c05880b51bde2bca05ac1510a46147428b80b5046e1df46d582310f4d02d6291851703a6075c3a887ac81631dec53740a1800214740238f5302de05442aa80e3024609b4104825d01421dec3d540a18f5a148c28b8e3d0e920af2023c0010242048c071851d008e062405a81630cae093413680b0808f011c01a8001008e0b2c05a81630ace0ee40a780b1014203740f48329040304e408041e98a8a2d8206ecb8f190603345a840a18002011c16580b502c6159c1dc80a1029e02c428e824d0272083c08080dd07b61094223815b85ce0ca45c78b5101962bf20a7c2cb0a3a0f9c029804507aa00d40a780918122)) (q (ReplayFast.packedGroup 6 0x1148c3801f14ce01a444b816505ee18e404181e910a20374124c20f1f7a051e5298a61019a2a6206ec4650ace0f8c2eb8179000219c41c580dd06a61d5c12483e504c641fc34e40dd82f200040238347028e03740038a7914c22ad42158a7084930d4c2ec8211821e11720f4c01b0d1e020c344882d00fe001c55e85bd14f229842f6824f13a9074e2b3804704b6109423284a90182299c0d58063008a461c032911b0356096c21284650ace011c254808308e2087410781dd182e2f345ef887d167d06ae0d28567008e096c2128465095203045338179000205940b38567008e096c212846509520bdc12a80c1010611c401a81e907aa124c10e820f0302074c1088ac915da06ac58e421180f623e44718769021e08420e9c47103a609242f5817d16ca10bc564425b84ba1372124cc7112662bb20fdc1fb020108c611c868b0b9e172c150823084871d245094231832e052a110c2210d9d0846155836c825714ec09541fd8ace02dc17b837c829f10cc8c341398f261c8409c87b30126023c598413996fa032c5a2411d9306340c1958c7518e61a5463b4115895e03ca07fc5fb010503ce368811481c303847a080810d9a199c36884ff046503862db85b10d9902d61a680b481a32c840b0407186ae1e0a033c6550201016e057856309ca0edc0a7872f0ada0344080404781fe019c22180470272047407f805b00ce110c2238439088a01c402383ff08020fec27284ed029a2c841878d6f053626dc0fe816702ca14946b98a4b02d209740e0808309b201d42c284cd1156154c4a78101131e00f414687f30ff236dc3f280f301c2330c6258f73171d07f605781ad09b2097437b89070f8a22aa0d6c4d30f4e0b2c2ca82ce8273158c729916c823b13fc02340ff808e13fc033804707f6111c0cb844503d6097426c8d5103ce016c05785630802139421c8443027212f403686370aaa03fc08e89b71b2a0bb414b413980ce011c1fd8447032e11146a881e700b602bc221843907fe100427283e7059e0b4c2bf8205029a0bbc506405b8dea011e023805b00e20b240cb8067088e1114038804700b616ec201813909a602bc064806d03ca097402341398b0215ec16480af05a60b3c0a682c104ba026611783450cc5016e0388197064a277a023c07100ce111421c84470886065c041805b09b2124424684810ef206941fe821102f2011c0b38165013207a47d08139035a1a545268a5b0196290a0d6c1ad149d04e65238a5f0196294204ccfbd01621a341d48e4d0735016e041807100ce111421c84470886065c2678099006a016c77283251b86090c0318981046e07f4009802d027213040b181670a4a091412d8d81049220c4118425b8db61c6411f8297064509266c08231207e1dc42cd8c431a6a063c2e187f30ffa36dc44585f311d2335c0e0829118b508c611885f50b523b743fc884f137508c66208c4310aa311209cc14b03a61334347832703e2214419c871902720d7c41b89a103de06065bd8ae301962d0a09cc831112a032c4d2405b8132020c0388067088a111c0cb8581080604e428e84eb157e2af45248a710b2a1a6c0f48a6102d62a64057814d00b621346e481c1115904e6835819700ce110c2238439088a01c404c85bb080606042c0857d0af200d426780831146168426682d30716152c230813902c2019c222807102d2083405381970b76098c40c8597088e0fac08d82fd0382092411889c11dba096a118c3bb108628b4510885d0ab211fa09cc14d029618d46fc8138830316042ca80c50afe060413681e705de0bb4118426d85be0b8c118c001136d06062c0857f0afa15e445887308133019c2678071088a10e42238443032e02642c085bb08061eb40c0823104da15fc1f3874120d61eac4d584cd052e079a136d06b114508c62c084eb0a9e16545c6418190d6048c6ca878f0f5502667728325046102464e6839313d101c6033848f00e2134c04880991bae4084118409184da28fc00a848f2042375c033807109a600d42db84450872110c0cb824303fa05844bb80630ad20604518902d099a083c0b3816301220d442928293047e0b7c1c1429d8c4a441a0a4c14915b6032c5ba426d80ce01c404cc4d3091e16dc221856309ca35bc6d54071891e019c22384d90d821af41368a3f09ca019c223848f09b21b0435e826d147e1a9c22284390886065c038809905d6027c14e4099832e019c22184470872111424784d90d821a9c35e826d147e01c404c829d819201b40f2407187aa3c9c14e814d003e127c44d84a100e21774294429d87aa02bc1ea8f27029a252479383d5029a127c44d829d1e4a15fa14ec14d04be0c5c29184ff0eda283c14cc58912e22324171896084db0044009804f01920f52126c7010f1d09262068d810ee220c46218bab18b634d40198f80848b342c68786951a19090e2a58ee5064a05820c0c5b7030108c60b085690f5508460cb80b7091e052a0fec4e51dca04ba0ebc915075e2d3a092cc29075e18f203fc7cd0aa9019e0cb806700fe08ac09281ed0ac6075c0fe804f035e16040fc85bb045e043c4ce82c11422145c1a2859502e107f60cb8237105e16dc46741ed832e05b420281f9046d075e0928067032e075c0d7857b03f2198a0ebc12500fe019c0cb823705d616dc12f86bd012e012472e83d4824b) (q (ReplayFast.packedGroup 6 0x7142b382bd0dca0eac00642078182412a0bfc0290046065c61f8471016e07f45b48039067e1fec3e8817f015a31e40458206837306e4105c0b7004600c409c8620837306e401180b716d232ac104c02310bd06e6076818b8182026a076c02901da008c1058197016e052c17b8ffa81db02dc0414029846203b411880230372062c46489dd064213e42b08028831708c4104825d0ab6062c011840c831703040118197010608840c58489093607ec197824f0465097601185ad0b6202dc25242098b9e008c0fe8690837308c412e8231091e1e5c07f80c103720a8416b88c91bca27720dcc231091e1e5c07f80c1064208cc13d820b03720a0c1048468850708c424780ff034a0b420dcc3d3037109ee011822084bb03fc141825d12a2065c1174231816e0304011856706320d1411881390136077413d4231868a159c18c80c1004604e404d8cab10be2da209cc1670001003601181dd046204e4006427b96d2246c59340c18942156c2b280230182128413d84a713561c2c08289b28943030405b84b6804702dc01142998812106c22d408389ba020a118c69304610886110808282030a6408041ed83da020a099c13301050d061a0808283ff1a4c0ff4327864e2a0a21ac693086912765468100850f0a1c04143038d260c0a17ac2f50105126634984d882ef1a4c0bb41198d26046224bca370201124e3498f3c8923219c08040c381060c9c061448f8c0e020a0e5c693039512363498a6c890f0c9c555808287b30f640804485864e410a241c3271465120619388e288ff1a4c518446f8d2616e2234c9e30105119e498808288cb27ac04143d78d260f5a22cc9f30105115634989b0888f1a4c3d74443935e040211ec69304791106193866a86970d2c080443f89a2020a084c327021110e6349892488670c9c473442f8d26452a214c69321ad08e63498238884b23ac080434f869e0402211c89f010510662f78100823f047c080440d9072020a201c7ff01051006349872687ff193408043fd8dee020a1fdc8dd02010dee1bd808287f31b5c08043e58a6e020a1f1c79f02010d96041836502010c5e18b808287b71e64080425384a60402138c27102010f4e2d38100879f020c19386688333066404143c78d262d221e2c95702010efe39d81008773164408043b7959e04021dac69321d50eae1938e5687531a4c30b43a78de204021b5c36b02010e9619389ba861b0c3408043a18dda020a120c24102010e6e4c6810087331a4c83543878d2621421c2c69307310e061938e5c86fb1a4c6d543759cde04021b8cfbd02010dbe4cc808286c71a4c4c943558942020a1a9c32712c90d4669f8100869b1a4c8b04349a1f204021a3cc8701050d1632c8100867736f408043399c06040219bd0fb02010cbe1f18100865b38d4041432992e20402192d09f02010c8e34990448643253c0804319905e0402185d08702010c261938bf685ef0c9c31a42f18d2640b2177c693206d0bb6349903085d73f8c08042e78f760402171cdf902010b7e19388fc83e31a4c0f842d7870e0402168c38102010b266a7810085570c9c34742a98ed60402150c76902010a4e3b3810085230d24080425f84be020a145c6c301050a2635e808285071abc041427f8d4e020a12ec6a30105096e308808284b31a1404142558bfa020a127c5f90105081e193820684930c9c3b641f983f2020a113c6090105082e35d808284071ae404141e98d6e020a0e9c351020106ae1a98100834b0a2c08041a1868a04020bcc347020104f61418100820b1a4c3d640b1864e0ea2047c289020102361d381008037006c00980c522a2461a03fc01f002e461a011c197004606840bc807f03a6052c0d2800102ce02345338180811b1354023847108a61eac61d8b4318463104047859d0769008e0bc802300fe133c26a8567008e2624000816502ce02c446c8635068a023410481050cc204f434141058f56041422983d4811b068403f84d5008e11c40e987ab18762d0c5bd8c430b460232058c0c10906083c05841a183a606ac03f84cf09aa011c23887ab0d1a06820e9c07f09aa011c330832d0d0502c653383d508a211040a380b0835701fc12c40a18142059c0d2402380fe135426785890306061c4d1814b0046114c1508a67003e133c01280c90306061426a8471035638046208c4518422dec2e18f691e5d06ae023827f1a39008e0c181870296268c0c4807f008e11c45338035004606ac080898f0662380465e41ab93461bd40c181870296164c03f81ab008e135453381d3205211c401182cb0b1e1624267865902ce1a1c0c085411c0205f413f8b6283a7060c0c283228357268c14f81ab0616282c3a189dc835701fc227843f0306061c26784d5008e11c401182cb006a164c2c78183030a16246dd81ab020219644a7855102ca0e9c29283230e6106ae0c281890662312c57e8b511f86330a06ec19f00ad01fe1058567008e096c212846509520bdc06081ab03a605e4000804502ce461c44b801b00d2299c06e868f03d2087434487cd00fe001e454800714f2202c53040dd81ba159c023825b084a119425480c103a605e40008167035601148c38a67112e19c41c58639010609240f482630d3a22dc3c2822683d3065c10140dd8ace011c12d842508ca12a4060825503a605e400081670356) (ReplayFast.packedGroup 6 0xf0c2d78168804b1ccc15081970ab6119c4628255036a1c940f281791d1605c200fc00509220a845fd8031113a08ac000810d01fa0abc14880af1156119c023855b05a601bc0368a29068208ba00bc005003e16040c28025002e060c0c389c91b8603240a68c0b16ea2f4c5e6842b17bd00fe053873300b600fc248801b030a060c0c389c901d605340188bd3179a2f7c07b880b10b5006e24882a10036053404e83db0b2a010c0bc82910e4a23142334043815e0b3a01fc32100b60c143998233003605341ed809d0b2a00fc07b8417129a1aa4236802b0ab628a4655807501c607243698dd5139d00fe19087330466006c0a683db013a1654221803f008502760aa850e8087016c093845d029a02bc6c5802b083e131c2a7857f0a1624bc392403f800a016c093873308ba01ec1908233003605341ed8443060a062c04e8043043e461c22c80af032e156c02c8069059e053c5328a99157a2ad453c8a7104ca00fc52e414f8086016c093873308ba053c38d87390716016c18281b911de21dc0c984b120260b220dcc05b060a36bc0c98845104a274a0c9c05b00f621dc2b584b11df204c204ec18b02aa053404e8a4900c234ec25d84b91156004409080750afe07040e481bb036a232c1aa8168831712f445e8a4900c1006e02d8127006203dc830801b00860b4c063918682ff15a4287417d8a32292455a857715790506057857f09d622aa097c55b04b60c7c0cb8753051208da07fc53b1452106c14c80470041030e18f80c18ab602cc0cb80a080b70014097805b068e25d43ac896312d203044ae8fe511da122c2fb83950aba23e44aa826503c225ac27f896d04b60c7c1d081970ab6078c15685c1083a06d44518657134e2a943a786e91042252c6128c9d1da62ee2060c005025e016c1a3897512d2258c3ac80c112d625541cb85088183001409180c102e204bc061896d00b61cac4b4896311f20314063895504ca0e5c07f83ed0282326467f816f19f90506002812f11f2016c3958123018205c406280c701fe030c2ad81ec81ff105c29d82f5001a012415b40c1800a04bc061896d00b60d1c4ba875902461cac4b4896311f20e2c0468955090214244b580c1082e14ec17a800d01ee149402484eb0a9e0982060c265011a0e2c2ae83ed218e0c4c06081670a3e1652060c0050eee214c374867106e6362c20380c0818713fc02dc17d0282158c07f80c3025e25cc47c897502fe023417180010e2e3ecc08f8161009e18dc09e83b700b50506002812f12e625a44b1896d02fa25d41e680ff011a0004097817d12ea25cc4b18443027a0a8408582fd028105f607f82eb000a04bc2b4831701fe25a44b188f90ec20e44863850f12aa14240cb855b090e25ac219876508d6165486540ff825e25cc4b180ff1fc223cc425818b12b903fe002812f12ba258c0be8975072a0c5c4b980c312d223e41ec829312aa1ba413281e112d60d946dc852f1dc603dc20b824d01fe1c8a0bec12f12e61aac4b18141a0262552061c12f12e6258c061853512da05044ae86ab0e3e05f4563897482fb04bc4b981410d5625742938963072a311c251414182fa064c0978973037225d4097800102c202cc28b817112c60b9c0a08c47201d06e6002817d0002064c0b0851702e204bc4b480c30a6a25b42ac851512e6258c37790c70a1e255431b826505f62fac09e4193825e030c29a896d0a4e25cc2a6856912ea064c002812f12d2258c1e68442832704bc2b489750dde258c4ae828111b6212c0c5c65d12a905f609780c30a6a25b4289897302fa00141c5812f12d2258c04689550e3a0f34716897512d60c5c07b832d090d05f609789730d560e2c061853512da149c4b1895522e609940be414185fa1aac0c984aa818704bc22e81410a2a25cc4b180c312ea05fc4aa901305fa125c355417f825e258c1ab86e712a9030e002856302c20c5c1d38715138602bc23190170b62011c061417d894625d20a0c211025f3a940be810302e63a040b988910ad204bc0a0855b14c505f608187bf234a0194448856902e622740318dfb132e24448d2412f825e27ea0bac53d026f040c1a1412f800a265c5038a031bf60e2c0818891025e15a429e8175140104be4cb8a071bf60e2c08b8173112215a440e8a0081db22ac097820506aa06f42ad82368183200c0b78800816f01dc17a40a183d6078c034918681070014747405384023ffa014c1f91551008e0fd825f0469003629d8136801710cc3664005816e00142ad8082800b0014060809b016e0034011847101e60f7c5b48d25032e083c61f82f918f10016060809b016e008c5b480051956082c10440058046003469280b716d200a423881970386076461f8c5719a600e42cf821902fa1fcc3fd8c791b6e1fc43e880ad0116001400582ab04ea32fc0d08d068053065c014818b016e008c61f800d08e22da4692859f02fa31e431882d4805300a47af802304161812014c0b7001a0304011810f0052412c02980e4805300a4006818b1c7d014e029840b0b6e0c1c11c4029801a030401184f901360a3a006c029001a02dc0ed84b68053003412181db016e003410581df07a900360dc81dd016e159c0768023001a37d4105823c801b02dc2b3800d01420582006c02303fa00a407681b902fe02dc103860d0e86187c50e83a3032e))))) (q (q (q (ReplayFast.packedGroup 6 0x18e4c380068087001c4c38007003203f40058007062e016c0938043120e22ac0cb80310516030451481ea8087002c00fc16f0061002e0038569062e420c3c480b90e5222741538e5317e22234198820d17bd001e0038111000a001c37a80af0166065c08784ff0ab6002c00f83db008600ac03181e5036a1f141198065045e119c382894880cb001437a80af0ac6139403740638dea20f41138255035e118c38283d30035010e02d855b120e3c94119883d040601ec593401f800a002c00386f5015e065c087855b0ac61394220822f12921c1400d81891e4a243c0f482651141006e05780b3032e156c1f3846704aa07940f581b50536161a005c0070dea02bc0598197021e13fc2ad856309ca006c13280430a6a20f4514916d0e2e3f443828047087a007c220800b04be243c0a084670bae0452021c00500ee016c09386f5015e02cc0cb810f09fe156c8c3807f024201a40328171008608cc031822704aa3d040ef82d708c60dac812843b1285018e00286f5015e065c2ad856309ca018c037c371042e100a031c00500b6043c27f822f12921ba402cc2c91c462742021c0050dea02bc0cb855b0ac61394031401b800a016c09380070dea02bc0598197021e13fc2ad856309ca006c8c3807f00b20484034806502e20e2c78f804300c70f3c22081af045e3f44231825f0e0a119c12a895908ca0c241e44043832e156c1198c2918922e2c083880b195a31840ef81a106d5006e00386f5015e02cc08784ff0a6a28a48b68fd1087a006c00fc3db00560ca4190810102ca365200dc005000e14d47e880470e2e45b441e86f5015e065c27f855b0ac61394220800b04be08cc18480e11142127c12c86de802b1ba407589a6800f00540038a350036005c4f7401b802a016c00d8a2d0a5a274c00283951442016c08982ff03c209945138a55016e20aa00dc015000e28d200ac00700b6005400d8b1f04ed006e00a805b003614b402d861500ee172200dc05b1396099413b4015800a006c003805b024e007c12d831f0ab6065c2e4919903c601a401186ff00c6005427580fd093a461c0cd8aa506ae0c9c05882df049200340218487093e177a031c00504b60c7c2ad81970b9246640f1806900461bfc02d8127115608dc0ae8355077a170402180a10026043428f8485154a068403185170e8a05c41d880bb012209f42ea83b31959018e2ad819704b60c7c8cc85c903c601a4455815d046e008c37f805b024e010c0508013090a043455281a10a3e0f9409780ed02c618b41bf83b31109010e12d831f0ab646640cb85c903c601a401186ff046e0d541f2853b025e04aa011c05b024e0dcc5f29187115614ec014823704be187200fc01b000e27b200dc01b06ae0c3c00b84190ab6298c09c82e28037005c0038b1f0ab608cc45240178246136c2ad8286800f008c0028017003e016c2998945144228b44a389ef09c2001c6e5801b23023b2c7668e8911e201ec03c80cf0b36171420a8871096619e47034017803e005c399803f8ab60c3c208401f80b60c1400f803f000235ac046403f803e0004046805b13a609948c0401f800a03ac00b805b0a661ccc093803f00020e2c5108a2d13de1f3c76c81a30fd617dc7f4801e807f016c075830506d214cc000838b000e0d5c3f689e4802f016c1828077002e03ac0988877108a00fc021836913ca35b40034043807e016c03b8305002e03ac0988877108a27bc47b89d2807f016c03b8305002e03ac09887e90f0a00041c58d5b0119005e00b8023800e21ec02d401780ee001c00b801b80b60c144f781130db21c7c711838d0fd21ba456f84f2802f016c182853313ae1ba46f94007800e23443c2801b002e36ba00dc00711b6212c02d8305002e0eec13289d2802f1ccc1c58329151e110c012801b002d001e00380fb032e156c0ae80232236018c53980651025008e003809d007e156c0cb80fb00462d0c5a781d70b3e09945b0818f02ce1fcc1ea8b331b6e071c7b38b468047001c04e803f032e156c11b80fb00460dbc05d80cd07aa30a465881c70072167c7c08c4880471ccc003802501f600fc0cb855b046e02740ae829f0052008c021827f0122011c211833f0ffa222c2cf806f019203c41ea81c7170103c614f802500b6049c09c816702c610940d2836d0b8217c422e829718920f441d78c52819314442a484eb028e05f4287802680df011c04e81a30f7a01ba04ec05b0e3a4032048c12516f6059c61b406f80b60cfc3f987f90ffa36dc1e0888b067a01bc5c58ba3175a109c2a1812880df0014115805b024e1ccc22e813902c6331438d873900de0d7c4bd85e1100613bc048406f80b60c1476090131395010e5d3849502ce21ba012c02500cd00fe07d800700b60c143998a0916aa00940cb855b0332322c1c180cd02722e52012c13d05c6023409c8424800f1ccc01f8017046600140038f5301660c84221804314d61bcc1b3802502b200744884043800a085c7a98321029a055403083db1046146427488ab087e08ac023883d1452116a003c32103a606ac11981a5011e22ac0128167000a055405781970ab6119c41a81b5000e0182012c005115602bc059803105a608ac0328637003f20f41fe401780b61ccc1828491002e007c0a683db013a0a8415480af11560f9c0128217101e03c410982c10e32) (ReplayFast.packedGroup 6 0x3f3c003411b9186001a08ac007000a3dba086c18d000d041675d800682033a7c00340fd800a130a07dc501000d03de0f8800681e33d7c00340ed8bd2001a070c5e5000d034e135800681a319d400340cf8c7e001a066c695000d032634d800681871a5c00340c18c82001a05cc0050c86001a05bc0051b8502960028968813b0014501409b800a24d2048c69d000d01be2f6800680d717ac00340698d3e001a032c269000d018e04d800680b7041400340298052013e00289c5000a001c8d58a1e8053001401485130a2e14ec510803f000e001426d804f00b219dc50d4059800a2712027c005138a001c135867505d6431c0bf870b1d3e165447884c710e638744d54029800a009c4e28029007f00144f04029800e19d42b4872b02460c547fe802915a21d0c30686010fc100a60038abb1a5608fc1c3862f0745009e0028a208047001428885170ae1005e6d68006801b001c8b684ff0e2a412a005c5351f65002608f88aa800f001400586e9000e016c5018929001201dc01380170166003450384e50ac61c3c087871513f600fc500855d1c46276c86381090b2a22ac80d806b0c723564243400d8046001400b800b09da40ec013800900ee001c50186e900b6049c09980c30019008e00280071406156402d800b0dd227ec011894b09ea03ac4df802911a21e14759803f802e02cc013800900ee001c494800b0dd2016c1ed859505c6018a014c00713f6005c004892900161ba402d8d4113b6431c51488aa8047005c05980af000e24a41f3802700161ba402d88750bee1e144698d4113b6431c2ca81711ac60b8a00bc00700460014276805b000e005c4fd8533004e002403b8a0300161ba4093803f129611742ad819710f200a41bd88650e32155c27486db1bd201a201fc007004e24a400580f7082e0cb401f804f140215a400c83e902c2096407e81391b15013e01f802701ee001c00b89fb125201a4863804f0b2a1d7c354403f810a002200bc005004e0024005803f0e1a005c755800c802f0014003803f140e0d1c5008a0300161ba44a5801710ea276c4a989be807f1c3c0054027800a001c5028a03007e001c502806500b228043ac80250212009a034c00900ee002c374800700c6016a032c007140a0164500800912521d6403290c7117a26fc013839d05c501960028007140a00fc5014059800a001c501805905d600fe01f89be80c7388c4ed4059800a001c501834713f61c7415f89be807f07844ed40238dea281a004c5c90011006e502867f137d002600380230012276c00586e9000e27ec02d8d4111a21e145008e21137d00260038009140e1bd401f80070012281c2b184e51252002c05784410e0a006c088403f807e001c0118a010012281c494808d05c6000437a811f01661d642ca8026807f00140038123004628040048a0713f624a4501838b00021bd40b880b30176042408f8595140a26144df4023800e0024503871500150026002800713f624a4501800b0dd2016c093871d004605fc01f89db0d56044c6a08ecd1cb623440758adf137e0c2c1ed839f03c202bc45582d9140a0f9c0cb81a30b2a002201fc005000e27ec02d8a030e3a008c0bf84ed00161c4c6e185330dd20bac08487611c36009c47688ef0bee21a44a5873701ee178c4e74023800e27ec2768a01004600fc027c0eb15160002011c00713f6016c09389db0d5645cc1cf89be8017001c494805b024e065c2ad800b13f60c7c12d85c906e6028451480228017001c2ad8197009e281c0058a0100b6049c399823300b20bf435582c307f203ac08490a880b3001438e8007009e281c501800b14020bcc59d8e770c7219c441e8168809f016c02c804f00f618ea027c10f000a158c003892900b6405c1608503133a0fac29a894902c20344053804f0af615ac3ed80d301b602ec13180af01320b3a02cc19705fa043c161404d832e30fa021c49507022a1a013c005000e26fc50185091409007e0a682d280170c5c3c787650ad2121c19c4007800a001c2b4831700b6002c287855b032e241c1bd822f014e0534057802705d6431c187801f0556121c45588e50236110430c81b1109a112c37d81e3145208ac2f18a9f076622ec53a8a570d022a5a013c00b000e15a428783170ab6241c0cb837b015e0f9c0a6802702e21e84003855b032e0dec18b8907115615a428780af07ce009c0b8822f1126001c00585690a1e0c5c2ad8907032e0dec05783e7004e05c4058814d06d60bf4329804300121ba403b804d000e15a402d826503662092026c007068e016402d4043832e08bc48381b50ca602c40fd83e8801300142ad837b015e0c5c483856903ca213429f8075044e002420f88350aa9009e0028043000e156c0cb837b015e002c0a68317045e241c2b4805b024e143c1a38167009a009c2ca86370ca606540f280a50e2a0a6c41e85d108ba01ec51e8794809b001c2ad819706f602bc005814d062e08bc2b484eb08820f6a021c00b000e15a428783170ab6241c0cb837b015e0f9c0a6822f071605c400f8043064e0f6a021c90707ce0e2c0b88197045e009c3298327032a0a6c1fd401fa18e009c31b858a8017001c1a3856900160c941ec82530f6e055c3898703054e394c15c8241041a0f4c0da825503c5002e021800b003e001c0268569062e018c15982af0ca5)) (q (ReplayFast.packedGroup 6 0x333c020808981a6413a02bc97d0ad22a841e58cd701120cdc841817f019e322c3ab8205199e400c23b8473043608346168c6500820cac19980571db501c60058071011702246458cd7019e2a841e58cd3008e333c801847708e6086c1068c2d18ca01040c88edb0ff20f04037c35f065601ba044ccd70192030c66a8cd319b2093c002845301c501c60058197185a2a841e58cd3008e093c6678041032216ac76d87f90ff6034c1e087e719160d7c1fb8133041e0a542ac8b5518ca0e2c23a806f866a0ccc02bc8490775002e04580710ede02b4045800b0466030466b83cb06ae2fec551819700de060c2d682a90c52015c81287b080df1dbc056800b0466335400580ad0ede08cc04580c119ae065c61680ed031e1ff444587fb0fce01bc07080d319a6322c0238133199e1bd402081470146336a005c00b011601c60bc89d08017022c182876f046602b42ae807101121aac0058495100a0d5c04f400b81a61dbc005814712da25541fc86ef17d502260b98031049e03ca038c08b0ede08cc0608071011230641d68d0d02e6027e04686aa8017043c005408b8ede08cc060808b0ac6043c05a800b013e34a2045c9fb140e064c056817513f6281c29586ef0ede08cc05680c10206022c0a386ab183a037c4eb875b1bb5040e06080891a52011c68d89bf032e0fcc1f88c43158a1fe41e081ed06b103ce08181170a7a0512045c76f0466334c023808b13f61dbc1198a07028e1bbc66d408b8ac6027c04540df827a0dd41718139021502b63b780df02f202b206fc037018208cc05a82fd13f60bcc50340b5821e002c0a78d28815b0c3c056831d12a902b64da875901a61d52045cf21049e14d202bc151033500de01b81db006e16bc18f82b3056208cc02b87050ac6027c117800b0b96096a02bc2b104560a6c1598207006e16bc18f8bb3028e231438c823d03be072427488cb0dba209c0578057037a26dc1f384170b2a06da02bc22b015e209c2d7820707ce06ec0184037816a0c7c37482fd04660acc158829b061e0c7411586f504c607640e08147118a27244db820b0296037c124824f008e105c02b80370396165428b853f02e20de40c0802b07160a342d2808b04021fec3e887e7015a030476d83bb108a21a44f78a351a821202056c3f5015a2d9206fc0f704b902d6159831f056202d406f85b5028e02e431386292049037e119822f02d203dc079800b118902d618f823305620a6c05780b3041a07640e080df136e02d408889c902b212fc12480e4816b26dc119820d016a059c0b2893d0492093c0058417139206de03a88aa81bf08cc05a80df0356197c2a9816703320924127800b082e231410f84cc83332e9c61f8c791016315a005c24f008e002a079cd2919560324692409f8b6a051c272819a8137093c04d406da09e125201cc20f0bc603cc0238ca3042a30a42cf8cb10b86085c5a78039114a2a6404f806d189208643f987f90ff61ff46db83c10fce222c7b98b8b03ae08940ad822b19660d7c12780a387ee1bbc2f9409f841e178c0798199013e028c12484cd049e105a0ccc20f0bc603cc242819903ae0b8a0ccc215041e085c2428a9902b608ac1fc406d8bc6083c0798a990332075c0368225036e056c0ae41998bc6083c079821707aa06641248cb9203106661078217169e00e41ea901902ba1dbc2cf8f33090a0d7a0bcc0d301a205e2094cdb502510636686816706f105e60948db50331050e6558c3f164e07147fa8c56825f3214442855e8137092402384171509015620b8248809f01540b080a7016602bc3ce80d6805300a4069804f0602403a027c2c50906034c3e38972805300a44e880d30ad2016c1ec804f07fe0d22027c18d12a900a6014804f05fe44cc4b9404f82f221043c2811a80530c0409740278052009c04d8569009e02940d48058805300a4013803f014a15a4188804f82e6050c08c400985c6019c09c80c700120c2a014c029009e009c127803f04bf14ec189870b13ba22d42ff860b071e23fc3c7400791ea001a12ec3df000d047608e800680e301c40034245848a001a002c00509be001a12dc31b000d0966002903884ab099c00341ff800e00140ff4097800a025a127c005086a001a126c0050606001a124c007000a12620bbc00502ee001a08cc007000a0462121c005080d057e002815e84830014202423f800a1c8a11ec493000d08e60028456846b00144634081800a02020e5c0050396001a118c0051ff108ae00380050919089e003800508fd0886002846f000d06a60d48006843f0f5c0034213a0a6001a108c455000d082e2238006841324b40034207800e001421c4205800a2652101c42f000d07f6214800683f708e400341f9800a3c420f8c401000d07b61bb800683d72ab400341e9878e001a0f2c677000d078e1da800683af001432541c78ce6001a0dec005059906ee1d4800683732a0400341b5a17a001a0d8c005073506be4bf8006834b0e6400341a3870a001a0cdc007000a0df20ccc413000d06561b18006832710c4003418da0f2001a0c5c4e7000d06168d58006830700141a6800682fb43d400341798f82001a0b7c00521710576003800506450566002903a82af00141788006829f00144a44147800a0bbc0034133800a0bb4003412fa022001a095c0051fb104a66b38006824b) (q (ReplayFast.packedGroup 6 0xcac0c58a34805b016401681db03b20c7c030817f0486016c0724061801608cc1098889164d00b60048025006201840328233100a0e2c0b38ba700ce0fb468a802d02da032c5b44067801600244b7818b145d0196004802500c2065c018817f0052090c03388051a2a059c1f6806505c601ac17b81e880d70664172893c80cf018402d40658012279c48b895b12720e2c0c54061804a002402c81970062034c030817f086e1c2c3e989dd17ca03ac0a681391b16068c3388583099211844d5863908fa024445b88bf0f0a01cc4b689cb0f0e14340be4061804a002c03188b1048234541f68a2c80b3002401880d319560164097816700b6018c0bf870b032e02844ee89a717ca18040a681a31b150166012800901a632ac18f830f046600a40bf8243211e328202ac53b142a1cfc11f404d8012034c62f855f10763202024c0d30011005e00e824f0035002e03780090cf6005c33880490492007402684cd01760094004800b049e034c2ae80c1063e1024022874d00ee1ba406c8e110fb10136012800b00920924127853b0aa611ac19084090711005e012800901a603043b7804d195e32c40ae8625002d013601280090016030406980911172122c0928049049e14ec023804d0cfa347469a820f0446087463e8b6f188a02a40c887f30ff2368c1e081f702ee18642c0860b07110136012800b0092093c29d824901821dbc25d81a5063e1024022842d039e04542de821f0346018460c4049804a002406980c10ede32ac694815d0446087402481a31a550126004802501a632ac0608d2904462da405580a9043a30fc1078c79092a0d5c311815303ed011612784090135009e0318caa803b093c02a401b8a7a021c01040098012009a00ac22d0e0e1e3a007c24f142a0922004c17312c60094007807b049e006c00e83ed005a018c3b78009096a2b8458d8edd0b2e0902004c025002a048c007807b049e006c00e83ed005a016c26d806302be26fc0688d13008a03c40808008808b0094007824f0036057c00e83ed00f61f544df80651942073c61c802d00c61dbc47780950e5a01ac0778eda805b2c9c0af8d14803b281c00dc00f049e01ec00e8045003600b2022c0f1003b158c27280150246003c127807b003a00b40d2862f002e162420e85cf05c2016c10989fa805b34ac591806300b6020427d401d81a226fa00ac025003a003c29889db021a372c4fd88ed09fe17dc5038fe90ab20fb400a84f0803b003c127807b003a0164031805b00ce0124078801b01022c8a00ec071001e093c03d8027024e00743b7804500b6012404084b515c20d7476e88370b2e268404b802d05190126012876f001e093c27d8a070ab20fb4493892b137e276c3ea8ba1017a02fc089835d0bce0d6a022c0250ede2c9c0408d1507de01b4026401d804a093c0318b27157601fc0248bc302a20534022824b003a107c6c58d59034a02e404b90568093093c24a8359106e268403c8d150092020c0cb8d29111e30fa03cc025049e0fbc850804c80e3003c127807b024e031c0338063164e12548c3819f009230fc8268d14806b09240788ca8801f01c450080710112022c02d8059082e02740108535006a009c493892b137e27ec50380d106c205fc0cb8837040a26844e78aa701da3b745718c4500f213045bd8181017a05340078bb6813b022c02d80590bc6025449489bf0236040400489da812b23c44398105137d0086010804708b5022e0128071011214ec2048a010116026c478823f142e21c42078a050036235a045c08b0716102429d8071011215a404d89cf047e285c11a851903fa006c59191790276348c61e835d04ae3592045c40900e2022400080950ad2026c07f8161142e3c2c0454095940201c6012876f018215740058759063e018c29d840900e21d4c374871b0eea23843c281eb137d02260138a2900ee28040448067011605942b480b1012a09240788059003604ec55b805b174a0d740d8853b106631dc78c845f18a90256514808b0162094c2b48095029a014c40a40959452022c05882530ad224340b0408b8ad200046a381611156075402d82ca80cf009c0b1816700ce1f5c3c289db023626fa044ca010ad228a403b8027125226fc0328089017604e406c81610fae22ac3c28101023d02260128077137e01940688123010215a40b882e307161d84080850911de23c450288770fba21cc06d81050122029c23d85e302c203ac09882fd0112016c6518d15156a34740e784511996068a044c53b15a1019e2b4800102e2365c0b04027804a009c044806703da26fa044c027004a276c4df80651c42034409440598492006c0788d2a804f009c500403f849e00c2013c92904a20462012c09d004e0094044809d02e6034c0528277007d009602c8089004a053420c4025804a016602c809d06ae06e2044c76f0062011c12780631816065c04a407180c61d32037c76f00c500ee6698c2d0076093c1248417008e333c2d5914500ae01bc04580c119ad01be14e9121017100ee127876f008e333c2d5803b2289015e005807100ae028c616803b199e011c669403b92fa015c04f8b5515420f2c23c803b08ea06442d58edb01121fe4131820f078201bc63240a3879608541a58c65066232d415282a304dd0226645803b01120f2a04fc3cb0452088c6eb8c2d1916) (ReplayFast.packedGroup 6 0x8c19a8333007a20fc62b88b7038600a202bcac5187d01460028249032e30fc0fa8d14807b0cd4199883f032222dc3f98ec5012100860028249004e065c61f8d150082125455c82631a520144025803d0042083463c81910fe61fe46db8da30782008c19a8333107e1f5c45b802900ee070c06a911918ad00a613189cf0bc60714034856f18ad009e00280490492009a002c0630009009602b8024801300a400440618a12009202fc791001101560f0802480a706d4004400b801606ba028d057004901360c28008809711ec012404781520092021c0ab004900f62398024807311d4012403788f20092017c559004900b6182800880570bfc004402380160d7a010c4770049006e06780248033002c5134017801625d2008c397001100361dd8008800f002c4e94005801200940018047000a0034069800710da32b40ae8011044200643128cb0802303dc01c4007804a000c0238005001a105c00d80071a322dac23d80111a5d001e0058009004a00340018047000a005c4cd8007000225dc01083a5075a0d3c1df900303b2026c06e808f0359008601280211a19001e0128017000a000c20b81970296061c0238883000e05940b3802308a20214514802b00a60684074402b81620bdc66580f70999008e012800b0012000c00381670716005c002800d032e052c023899b01a6026c43f818d030200bc0668d430ff20f0401182fd077621043c291631469008e005800d082e079c0f1835f05ee1332010cb6108f633fa00bc417001a006c31c801182ba087400880170033002c06889d2802f002c00480d3012222dc4608785109625d44e987ef13de0e5c080808d1a1d004600281a2800f0094001800d008e001459f82730e52302c60b80ab204a0f8423d859d183208741078bcd1e962f7c0bd81ef20921fcc3fe888b000e306c260811502d605242c088fa800f170c31185f3110e1ccc37581471839001600480070006011c06980170466328c006800517d205345dd8967006e065c65987a3185100160048003000e034c00b8233153202bc10380b307ce105c2288019000a46940b882c70021001600480af000e081c059800301a608cc54c84170afe00640068cad000a1654104826d02ae05743984017801202bc00382070166000c0698063153207fc3958011234a05cc07c4011801600244ba89d3035227ba003c0250012002c053800d0006034c003809b0436083403b80870386112406d894712ea274c3eb87df0f0a230412a4007801a000c00b80090016004405380d3000e036c4ba8a350fb621dc36c830f13dd001e00182330266003420b80770042145c011814d000e05ac0028c1a8047002c004800d082e01dc01085170006004410d80af016608cc099802302e206b400283db074a0912011c00b001200dc17e80d307160eec4208adf12ea28d4160827905b627bc45989d28023006429e8010803304dc008c23300590036204801103b600340018453089e00f2008c0090046034c0088063169d004605782070006114c20b802b002204840638075003e072402580190085012e20b800308a6031c09081bf00e9010e10382cf045e208415d402b8166081c00184170bc6113c01180430176007c01583e7059e050416984eb136e174c0aa8d590dc6060c49d8098803f012c00f40438012002c06980d70fbe274c46081048047000c227844508a6105c05380430046001406380c500a20024012829f01a621b4026823680a3002400580a7053e034c0c185ad0c56089c0268af7196206fc0d381670476274a026c2330e7e018402882b68047002401280430046000c22280d3082e2e1423d80191711010e001800d08a6113c20481db007b244c016c009001600944ba8a35060a015a011c025014e000c2228453082e02ec065800d10fe006614e8182801b102411940038032017c00480d30062000c655806300120034018816701a6000c64d8a95003202cc06380230aa611ac01683c5077100b6004800d0062059c06980031936157c1c090c2804704240ad40038012002c0068019041a086c05d80a7005a034c0b380d70fbe230401189ad0ce201a4048803d092a30fc63c8a87000500f60068019005a008c4d6816702c6086c063803d03b2288c02d403d82aa232445584eb0256018c14987630ef6087c02d88a706a5008e00681670032055410682230aa611ac07e81d3023a0654021400d803202cc004802500ca00b400c80d3001a32ac5d38bc30436088c1068c3f1a5231e401e80cf111e024c88c87f318ae368c0e18f8b164e02fc51181c10b9a015a006c02d0d52152c032846d0aa62ac420b8055059e008c0c481871192003402681d90471015601686a90a96019432f854f082e0152032c05f00330024012800b00322da405580d319561254016806515621aa45d3846d01962c9c0ee81cf0386349461f81ef0ff206641e082ab06bd01960128009006200645b480ab01a632ac0b388051a0e07340ec81db038230fc5938d2518ae0174083839314b90066016841700321aa42a7875f04e6000402ac16500b60154031401980c204e400c806280c305842b48062805b00b40b9803080bf0534018405980be041a016c0090016034c01684ed0dea13fc08781f1046632ac24a8bc30446086c1068d29187e31e485b803d0ff21f941e080f506be)))) (q (q (ReplayFast.packedGroup 4 0x46002800b000e00244ae400b801600440098005002f000c127825e8023001c0088954802703c41248013038e3412009c0f104920b140248013002e071c01a8ba50f1a2c8c0e781dd0033070c61e8d2300b2315200bc0050246002c00984db015e007c09a40138492059c018400b80260014005805b024615a400081710596058406382851155004e002800b000e004c0b388f904a1004e002838b0016000c127805b0092001c5228197061e0ad401d897312da255401780fb00a603442f1873511da23c42fb87dd10e61ed4278809105ca012c7d181e6801709240e38210800f44cc002c0070016005c002824f0006079400c400b800a05cc01f400580c6002c0108027000a09240cb80130046315c694801b187e098c85b87fb0f9603c4695825d089a076c0a18b2719a600ac019805d00f9008e29a85630016009c0028249157607140e1825d03a246ba009c249002600a41248f63038a0972009c2491a52006c61f849518ae00a41068b6900862b143f987f91b6e0f04011803703f60aac00980b6806f34ac12e8f7304620f745d34029829602cc12c80b703f60972005c021000a09242db8115001634aa010c0050492009c0cb8c3f092a2ae41318d150b56010401086390446083c5b48c79008e00dc01c8051101a20dc02b87f31b6e) (ReplayFast.packedGroup 3 0x14175800b000e001409185690092004402d801305fa00b44a081f1032e04243b08a2b056a2744017810101a2018447688f1144a17dc3ee887300061ed402781050122007412782e905ca178c31c81e7210611446ca40138022016c18780248023001400580490ad2048c39583150212004400681b300ee01ec022853b00062a7c10181c719a1004600282c50022005c024824901e2071c6828035039e077400c89228023002c0228003006203c40e38d051646059c0968793029a2f02005c00b0022004c0038955000a001c4ae804901a2046c02a88f112d621cc0018091049e18e429d870b033a1e3a009c00711f1)) (q (ReplayFast.packedGroup 2 0xc0d58271069e0d441078215071603ac32b82bd08420bf4126807700bd000e002825300120c341f182dd000e09e418f8002800f0e8c0044003800a002c003800907c60b74129856905260054385866d02fe04fc30e85110a76208c007807b00062bec12381f880130014004800b002226d402689ec8023) (q (ReplayFast.packedGroup 1 0x140088003021202c42b480490012003442387dd009e000438581f280070014005800905260054129856900921c2c0f883e306760c340bf80e702de) (ReplayFast.packedGroup 0 0x28011000602c4004800705fa1c2c0008664800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31682 : (runProg 6 (evenMask 217) (s31682,get4 s31682 0) p31682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h48 h63 h64 h78 h79 h84 h87 h90 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s31682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1090 u87 87),(R (R Z5756 u48 48) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1772,(R Z7365 u16 16),Z1772,Z1772⟩,(R u84 Z2663 84)⟩,⟨⟨(R u84 Z177 84),Z3721,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1279 u26 26),Z6414,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1970,(R Z7637 u40 40),Z1970,Z1970⟩,Z2810⟩,⟨⟨(R u78 Z496 78),(R Z4338 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1420,Z6840,Z1420,Z1420⟩,⟨Z2205,(R Z7803 u40 40),Z2205,Z2205⟩,Z2978⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1561 78),(R Z7094 u64 64),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u113 Z2510 113),Z3195⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3557,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,(R (R Z5830 u48 48) u112 112),Z1136,Z1136⟩,⟨(R u107 Z1830 107),(R Z7410 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z233 65),Z3797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1340 90),(R Z6565 u64 64),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z1990,(R Z7667 u40 40),Z1990,Z1990⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4535 u48 48) u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u90 Z1455 90),(R Z6870 u40 40),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2239 107),(R Z7833 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u90 Z927 90),(R Z5481 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1599,(R Z7152 u40 40),Z1599,Z1599⟩,(R u49 Z2527 49),Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1153,(R Z6006 u40 40),Z1153,Z1153⟩,⟨Z1870,(R Z7482 u64 64),Z1870,Z1870⟩,Z2748⟩,⟨⟨(R u8 Z310 8),Z3832,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1358 90),(R Z6706 u64 64),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2032,(R Z7729 u64 64),Z2032,Z2032⟩,Z2882⟩,⟨⟨Z611,(R (R Z4698 u48 48) u112 112),Z611,Z611⟩,⟨Z1497,Z6939,Z1497,Z1497⟩,(R Z2294 u112 112),Z3085⟩,⟨⟨(R u84 Z1020 84),(R Z5549 u87 87),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1658,(R Z7280 u40 40),Z1658,Z1658⟩,Z2575,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1174,(R Z6166 u64 64),Z1174,Z1174⟩,⟨Z1890,(R Z7577 u64 64),Z1890,Z1890⟩,Z2778⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z6787 u40 40),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7776 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5015,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z7015 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u109 Z2361 109),(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u84 Z1036 84),(R (R Z5682 u48 48) u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7332 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2626,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1122,(R (R Z5779 u48 48) u112 112),Z1122,Z1122⟩,⟨Z1780,(R (R Z7377 u16 16) u40 40),Z1780,Z1780⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z189 u72 72),Z3738,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1286 90),Z6430,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1976,Z7649,Z1976,Z1976⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z500,(R (R (R Z4352 u22 22) u48 48) u112 112),Z500,Z500⟩,⟨(R (R Z1435 u20 20) u26 26),Z6844,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2222 43),Z7809,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2984⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5446 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1565 78),Z7114,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u113 Z2514 113),Z3206⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R (R Z5853 u48 48) u112 112),Z1140,Z1140⟩,⟨Z1841,(R Z7433 u64 64),Z1841,Z1841⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z251 8),Z3811,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1344 90),Z6586,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1994,(R Z7675 u40 40),Z1994,Z1994⟩,Z2870⟩,⟨⟨Z568,(R (R Z4570 u48 48) u112 112),Z568,Z568⟩,⟨Z1467,(R Z6877 u64 64),Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R (R Z7839 u40 40) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5494 u22 22) u48 48) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z7166 u64 64),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u49 Z2531 49),(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1157,(R Z6026 u64 64),Z1157,Z1157⟩,⟨Z1877,(R Z7511 u64 64),Z1877,Z1877⟩,(R Z2759 u22 22)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3847,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,(R Z6730 u64 64),Z1362,Z1362⟩,⟨(R Z2046 u111 111),(R Z7740 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2886⟩,⟨⟨Z616,(R (R Z4704 u48 48) u112 112),Z616,Z616⟩,⟨Z1507,(R Z6965 u40 40),Z1507,Z1507⟩,(R u109 Z2314 109),Z3096⟩,⟨⟨(R u84 Z1024 84),(R Z5570 u87 87),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1662,(R Z7291 u64 64),Z1662,Z1662⟩,(R u49 Z2588 49),Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1211 8),(R (R Z6270 u16 16) u40 40),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1925 109),(R Z7604 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2782⟩,⟨⟨(R Z455 u77 77),Z3880,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1399,Z6808,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7783 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨(R u79 Z767 79),(R (R Z5031 u48 48) u112 112),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1549,(R (R Z7026 u40 40) u64 64),Z1549,Z1549⟩,(R u109 (R u78 Z2365 78) 109),(R u109 Z3150 109)⟩,⟨⟨(R u84 Z1040 84),Z5696,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7342 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2639,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1126,(R (R Z5797 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u43 Z1789 43),(R (R Z7385 u16 16) u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1293,(R Z6445 u64 64),Z1293,Z1293⟩,⟨Z1982,(R Z7654 u40 40),Z1982,Z1982⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1442 90),(R Z6850 u40 40),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2226 107),(R Z7817 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2989⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5458 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u63 Z1576 63),(R Z7131 u40 40),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2518 113),Z3210⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1144,(R (R Z5863 u48 48) u112 112),Z1144,Z1144⟩,⟨(R Z1858 u40 40),Z7459,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u78 Z282 78),Z3818,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1348 90),(R Z6606 u40 40),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z7686 u64 64),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,Z2874⟩,⟨⟨(R Z586 u16 16),(R (R Z4602 u48 48) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,(R Z6895 u40 40),Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R Z7847 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u84 Z970 84),(R (R (R Z5500 u22 22) u48 48) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1630,(R (R Z7182 u16 16) u40 40),Z1630,Z1630⟩,(R u113 Z2551 113),Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,Z6090,Z1161,Z1161⟩,⟨Z1881,Z7543,Z1881,Z1881⟩,Z2769⟩,⟨⟨(R u8 Z365 8),Z3858,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1371,(R Z6758 u40 40),Z1371,Z1371⟩,⟨Z2078,(R Z7756 u40 40),Z2078,Z2078⟩,Z2891⟩,⟨⟨(R u78 Z710 78),(R Z4963 u22 22),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1516 u77 77),(R Z6991 u64 64),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u109 Z2323 109),Z3102⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1669,(R (R Z7314 u16 16) u40 40),Z1669,Z1669⟩,(R u113 Z2603 113),Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1240 84),(R Z6346 u64 64),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1943,(R Z7617 u64 64),Z1943,Z1943⟩,Z2787⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3884,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1407,Z6821,Z1407,Z1407⟩,⟨Z2176,(R Z7790 u64 64),Z2176,Z2176⟩,Z2960⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z5047 u48 48) u112 112),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u78 Z1553 78),(R Z7036 u64 64),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2496 49),Z3176⟩,⟨⟨(R Z1063 u22 22),(R (R Z5712 u48 48) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1748,(R (R Z7352 u16 16) u64 64),Z1748,Z1748⟩,(R Z2651 u20 20),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,(R (R Z5809 u48 48) u112 112),Z1132,Z1132⟩,⟨(R u107 Z1818 107),(R (R Z7394 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2681⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1336 90),(R Z6490 u64 64),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1986,Z7660,Z1986,Z1986⟩,Z2847⟩,⟨⟨(R u107 Z547 107),(R (R Z4494 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1451 90),(R Z6862 u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2232 107),(R Z7826 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2993⟩,⟨⟨(R u84 Z922 84),(R Z5467 u22 22),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1583,Z7141,Z1583,Z1583⟩,(R u49 Z2523 49),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,Z5989,Z1149,Z1149⟩,⟨Z1864,(R Z7468 u40 40),Z1864,Z1864⟩,Z2734⟩,⟨⟨(R Z296 u72 72),Z3827,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1353 90),(R (R Z6669 u40 40) u64 64),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2023,(R Z7704 u64 64),Z2023,Z2023⟩,Z2878⟩,⟨⟨(R Z590 u16 16),(R (R Z4656 u48 48) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1480,(R Z6920 u16 16),Z1480,Z1480⟩,⟨(R u107 Z2272 107),(R Z7852 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5537 u48 48) u87 87) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1649 u16 16) u64 64),Z7230,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2555 113),Z3322⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z1166,Z6134,Z1166,Z1166⟩,⟨Z1886,(R Z7560 u64 64),Z1886,Z1886⟩,Z2773⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3863,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1385,(R Z6775 u16 16),Z1385,Z1385⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7767 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,Z2916⟩,⟨⟨(R u78 Z715 78),Z4992,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z7005,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u45 Z2334 45),(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u84 Z1032 84),(R (R Z5658 u48 48) u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1674,(R Z7323 u16 16),Z1674,Z1674⟩,(R u113 Z2613 113),Z3393⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3712,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1254,(R Z6398 u64 64),Z1254,Z1254⟩,⟨Z1961,(R (R Z7622 u40 40) u64 64),Z1961,Z1961⟩,(R u63 Z2801 63)⟩,⟨⟨(R u90 Z488 90),(R (R Z4102 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1411,Z6829,Z1411,Z1411⟩,⟨Z2201,(R Z7795 u64 64),Z2201,Z2201⟩,(R Z2971 u26 26)⟩,⟨⟨(R u78 Z815 78),(R (R Z5419 u22 22) u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z7069,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u113 Z2506 113),(R Z3182 u64 64)⟩,⟨⟨Z1076,(R (R Z5738 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1756,(R Z7360 u16 16),Z1756,Z1756⟩,Z2659,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1091 u87 87),(R (R Z5763 u48 48) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1773,(R Z7366 u16 16),Z1773,Z1773⟩,(R u84 Z2664 84)⟩,⟨⟨(R u84 Z181 84),Z3733,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1281 90),Z6418,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1972,(R Z7642 u64 64),Z1972,Z1972⟩,Z2816⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R Z4349 u22 22) u48 48) u112 112),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1423,Z6841,Z1423,Z1423⟩,⟨Z2206,(R Z7804 u40 40),Z2206,Z2206⟩,(R u90 Z2979 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5427 u22 22) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z7101 u40 40),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u113 Z2511 113),Z3198⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R (R Z5843 u48 48) u112 112),Z1137,Z1137⟩,⟨Z1833,(R Z7422 u64 64),Z1833,Z1833⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1341 90),(R Z6566 u64 64),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1991,(R Z7672 u64 64),Z1991,Z1991⟩,Z2867⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4536 u48 48) u112 112),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u84 Z1457 84),(R Z6871 u40 40),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2240 107),(R Z7834 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z936,(R (R (R Z5483 u22 22) u48 48) u112 112),Z936,Z936⟩,⟨(R u79 Z1601 79),(R Z7157 u64 64),(R u79 Z1601 79),(R u79 Z1601 79)⟩,(R u49 Z2528 49),Z3308⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z6010,Z1154,Z1154⟩,⟨Z1874,(R Z7485 u64 64),Z1874,Z1874⟩,Z2755⟩,⟨⟨(R Z326 u15 15),Z3833,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u90 Z1359 90),Z6721,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2038,(R Z7731 u64 64),Z2038,Z2038⟩,Z2883⟩,⟨⟨Z612,(R (R Z4700 u48 48) u112 112),Z612,Z612⟩,⟨Z1499,(R Z6945 u64 64),Z1499,Z1499⟩,(R u45 Z2307 45),Z3089⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z5554 u48 48) u87 87) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1659,(R (R Z7282 u40 40) u64 64),Z1659,Z1659⟩,(R u49 Z2576 49),Z3331⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,Z6182,Z1201,Z1201⟩,⟨(R u45 Z1892 45),(R Z7587 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2779⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z6792 u64 64),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7778,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u79 Z755 79),(R (R Z5016 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u90 Z1546 90),Z7019,(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R u109 (R u78 Z2362 78) 109),(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1037 84),(R (R Z5688 u48 48) u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7333 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2628,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1123,(R (R Z5780 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1781,(R (R Z7382 u16 16) u64 64),Z1781,Z1781⟩,Z2668⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R u90 Z1287 90),Z6434,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1979,(R Z7651 u64 64),Z1979,Z1979⟩,(R Z2836 u87 87)⟩,⟨⟨(R u90 Z501 90),(R Z4355 u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1437 u20 20) u26 26),Z6845,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2223 43),(R Z7811 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2985 90)⟩,⟨⟨Z883,(R (R (R Z5449 u22 22) u48 48) u112 112),Z883,Z883⟩,⟨Z1572,(R Z7117 u64 64),Z1572,Z1572⟩,(R u113 Z2515 113),Z3207⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R (R Z5854 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1847,(R Z7443 u64 64),Z1847,Z1847⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z260 8),Z3813,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1345 90),Z6590,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1995,(R (R Z7677 u40 40) u64 64),Z1995,Z1995⟩,Z2871⟩,⟨⟨Z573,(R (R Z4571 u48 48) u112 112),Z573,Z573⟩,⟨Z1468,(R Z6880 u64 64),Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R (R Z7841 u40 40) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z959 u20 20),(R Z5495 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1625,(R Z7169 u64 64),Z1625,Z1625⟩,(R u49 Z2532 49),(R (R Z3314 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6050,Z1158,Z1158⟩,⟨Z1878,(R Z7521 u64 64),Z1878,Z1878⟩,(R Z2760 u22 22)⟩,⟨⟨(R u8 Z354 8),Z3848,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1365,Z6738,Z1365,Z1365⟩,⟨(R Z2047 u111 111),Z7743,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2888⟩,⟨⟨Z617,(R Z4954 u22 22),Z617,Z617⟩,⟨Z1510,(R Z6970 u64 64),Z1510,Z1510⟩,(R u109 Z2315 109),Z3097⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1665,(R (R Z7301 u16 16) u40 40),Z1665,Z1665⟩,(R u49 Z2590 49),Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1221 8),(R (R Z6290 u16 16) u64 64),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z1930 109),(R Z7611 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2783⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1400,(R Z6812 u40 40),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7784 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2949⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R Z5037 u48 48) u112 112),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u90 Z1550 90),(R Z7030 u64 64),(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u49 Z2490 49),(R u109 Z3151 109)⟩,⟨⟨(R u84 Z1041 84),(R (R Z5698 u48 48) u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1731,(R Z7344 u16 16),Z1731,Z1731⟩,Z2640,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R (R Z5802 u48 48) u112 112),Z1127,Z1127⟩,⟨(R u43 Z1801 43),(R (R Z7386 u16 16) u40 40),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u1 Z206 1),Z3767,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1306,(R Z6446 u64 64),Z1306,Z1306⟩,⟨Z1983,Z7656,Z1983,Z1983⟩,Z2840⟩,⟨⟨(R u43 Z522 43),(R Z4408 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1443 90),Z6852,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2228 107),(R Z7820 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R Z5459 u22 22) u48 48) u112 112),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1577,Z7134,Z1577,Z1577⟩,(R u113 Z2519 113),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,(R (R Z5864 u48 48) u112 112),Z1145,Z1145⟩,⟨(R Z1859 u40 40),(R Z7460 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u78 Z290 78),Z3823,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1349 90),(R Z6626 u64 64),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z7687 u64 64),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,Z2875⟩,⟨⟨(R Z587 u16 16),(R (R Z4604 u48 48) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1474,(R Z6900 u64 64),Z1474,Z1474⟩,⟨(R u43 Z2252 43),(R Z7848 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3052⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5501 u22 22) u48 48) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1636,(R Z7184 u16 16),Z1636,Z1636⟩,(R u113 Z2552 113),Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1163,(R Z6098 u64 64),Z1163,Z1163⟩,⟨Z1882,(R Z7545 u64 64),Z1882,Z1882⟩,Z2770⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3859,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1374,(R Z6767 u16 16),Z1374,Z1374⟩,⟨Z2081,(R (R Z7758 u40 40) u64 64),Z2081,Z2081⟩,Z2892⟩,⟨⟨(R u78 Z711 78),(R Z4967 u87 87),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R Z1517 u77 77),(R Z6995 u40 40),(R Z1517 u77 77),(R Z1517 u77 77)⟩,(R u109 Z2325 109),Z3103⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5579 u48 48) u87 87) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1671,(R (R Z7319 u16 16) u64 64),Z1671,Z1671⟩,(R u113 Z2604 113),Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,Z6350,Z1242,Z1242⟩,⟨Z1949,(R Z7618 u40 40),Z1949,Z1949⟩,(R u63 Z2795 63)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3886,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1408,(R Z6823 u40 40),Z1408,Z1408⟩,⟨Z2177,Z7791,Z2177,Z2177⟩,Z2963⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R (R Z5048 u48 48) u112 112),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1554,(R (R Z7062 u16 16) u40 40),Z1554,Z1554⟩,(R u49 Z2499 49),Z3177⟩,⟨⟨(R Z1064 u22 22),(R (R Z5720 u48 48) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1749,(R Z7353 u16 16),Z1749,Z1749⟩,(R Z2652 u20 20),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,(R (R Z5818 u48 48) u112 112),Z1133,Z1133⟩,⟨(R u107 Z1819 107),(R (R Z7396 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1337 90),(R Z6510 u40 40),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1987,(R Z7661 u40 40),Z1987,Z1987⟩,Z2853⟩,⟨⟨(R u107 Z548 107),(R (R Z4496 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1452 90),(R Z6863 u40 40),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2233 107),(R Z7829 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5468 u22 22) u48 48) u112 112),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u63 Z1585 63),(R Z7144 u64 64),(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u49 Z2524 49),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3603,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1150,Z5990,Z1150,Z1150⟩,⟨Z1866,(R Z7473 u64 64),Z1866,Z1866⟩,Z2737⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u90 Z1354 90),(R (R Z6670 u40 40) u64 64),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2025,(R Z7711 u64 64),Z2025,Z2025⟩,Z2879⟩,⟨⟨(R Z591 u16 16),(R (R Z4676 u48 48) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1481,(R Z6922 u16 16),Z1481,Z1481⟩,(R u107 Z2276 107),(R Z3077 u64 64)⟩,⟨⟨(R u84 Z1017 84),(R Z5540 u87 87),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7237 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3324⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z6150,Z1167,Z1167⟩,⟨Z1887,(R Z7563 u64 64),Z1887,Z1887⟩,Z2774⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3864,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1387,(R (R Z6778 u16 16) u64 64),Z1387,Z1387⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z7768 u64 64),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 (R Z718 u77 77) 78),Z4996,(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z7008 u64 64),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u45 Z2335 45),(R u45 Z3115 45)⟩,⟨⟨(R u84 Z1033 84),(R (R Z5667 u48 48) u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1675,(R Z7324 u16 16),Z1675,Z1675⟩,(R u113 Z2614 113),Z3394⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3713,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1275 u26 26),Z6402,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1962,(R Z7626 u64 64),Z1962,Z1962⟩,(R u63 Z2802 63)⟩,⟨⟨Z489,(R (R Z4104 u48 48) u112 112),Z489,Z489⟩,⟨Z1412,(R Z6833 u40 40),Z1412,Z1412⟩,⟨Z2202,(R Z7796 u64 64),Z2202,Z2202⟩,(R Z2972 u26 26)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5420 u22 22) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1558 90),(R Z7081 u64 64),(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2507 113),Z3185⟩,⟨⟨Z1077,(R (R Z5743 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1768,(R (R Z7361 u16 16) u64 64),Z1768,Z1768⟩,Z2660,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R (R Z5769 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1778,(R (R Z7369 u16 16) u64 64),Z1778,Z1778⟩,Z2665⟩,⟨⟨(R u84 Z183 84),Z3735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1283 90),Z6422,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1973,(R Z7646 u40 40),Z1973,Z1973⟩,Z2819⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1432,(R Z6842 u40 40),Z1432,Z1432⟩,⟨(R u43 Z2213 43),(R Z7805 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5428 u22 22) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 Z1563 90),Z7111,(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2512 113),Z3199⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3561,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,(R (R Z5844 u48 48) u112 112),Z1138,Z1138⟩,⟨Z1837,Z7426,Z1837,Z1837⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z244 u77 77),Z3800,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 Z1342 90),Z6574,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1992,(R Z7673 u40 40),Z1992,Z1992⟩,Z2868⟩,⟨⟨(R u107 Z558 107),Z4544,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1459 84),(R Z6872 u40 40),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7836 u40 40) u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z954,(R Z5484 u22 22),Z954,Z954⟩,⟨(R u79 Z1604 79),(R Z7160 u40 40),(R u79 Z1604 79),(R u79 Z1604 79)⟩,(R u49 Z2529 49),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z6014,Z1155,Z1155⟩,⟨Z1875,(R Z7487 u64 64),Z1875,Z1875⟩,(R Z2756 u22 22)⟩,⟨⟨(R u79 Z341 79),Z3842,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1360,Z6724,Z1360,Z1360⟩,⟨(R Z2043 u111 111),Z7736,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2884⟩,⟨⟨Z614,(R (R Z4701 u48 48) u112 112),Z614,Z614⟩,⟨Z1503,(R Z6953 u40 40),Z1503,Z1503⟩,(R u45 Z2309 45),Z3090⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z5561 u48 48) u87 87) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1660,(R Z7286 u64 64),Z1660,Z1660⟩,(R u49 Z2578 49),Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),(R Z6230 u64 64),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1918 109),(R Z7596 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2780⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z6796,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7781 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u79 Z756 79),Z5019,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1547,(R Z7021 u64 64),Z1547,Z1547⟩,(R u109 Z2363 109),(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1038 84),(R (R Z5693 u48 48) u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7334 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2633,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1124,(R (R Z5781 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1782,(R (R Z7383 u16 16) u40 40),Z1782,Z1782⟩,(R u84 Z2669 84)⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1290 90),Z6438,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1980,Z7652,Z1980,Z1980⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4384 u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1439 u20 20) u26 26),Z6846,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2224 43),(R Z7814 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5451 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1573,Z7125,Z1573,Z1573⟩,(R u113 Z2516 113),Z3208⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨Z1142,(R (R Z5855 u48 48) u112 112),Z1142,Z1142⟩,⟨Z1851,(R Z7452 u64 64),Z1851,Z1851⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3816,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1346 90),(R Z6597 u64 64),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z1996,(R Z7681 u64 64),Z1996,Z1996⟩,Z2872⟩,⟨⟨Z579,(R (R Z4572 u48 48) u112 112),Z579,Z579⟩,⟨Z1469,(R Z6882 u64 64),Z1469,Z1469⟩,⟨(R u43 Z2246 43),(R (R Z7842 u40 40) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z960 u20 20),(R Z5496 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1626,(R Z7171 u64 64),Z1626,Z1626⟩,(R u113 Z2549 113),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1159,Z6082,Z1159,Z1159⟩,⟨Z1879,Z7535,Z1879,Z1879⟩,Z2762⟩,⟨⟨(R u8 Z356 8),Z3849,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1368,(R Z6742 u40 40),Z1368,Z1368⟩,⟨(R Z2048 u111 111),(R Z7747 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2889⟩,⟨⟨(R u78 Z708 78),(R Z4960 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1513 u77 77),(R Z6976 u40 40),(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R u109 Z2316 109),Z3100⟩,⟨⟨(R u84 Z1026 84),(R Z5575 u87 87),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1666,(R (R Z7306 u16 16) u64 64),Z1666,Z1666⟩,(R u49 Z2591 49),Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1223 u20 20) u22 22),Z6298,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u109 Z1931 109),(R Z7612 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2784⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,⟨Z1401,(R Z6817 u64 64),Z1401,Z1401⟩,⟨Z2155,(R (R Z7786 u40 40) u64 64),Z2155,Z2155⟩,Z2952⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R Z5042 u48 48) u112 112),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z7033 u64 64),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R u49 Z2491 49),(R Z3153 u127 127)⟩,⟨⟨Z1042,(R (R Z5699 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1742,(R Z7345 u16 16),Z1742,Z1742⟩,Z2645,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5807 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1807,(R (R (R Z7387 u16 16) u40 40) u64 64),Z1807,Z1807⟩,(R u84 Z2674 84)⟩,⟨⟨(R u1 Z211 1),Z3769,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1334 90),(R Z6470 u40 40),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1984,Z7657,Z1984,Z1984⟩,Z2841⟩,⟨⟨(R u107 Z542 107),(R Z4410 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1448 84),(R Z6855 u64 64),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2229 107),(R (R Z7822 u40 40) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5460 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u63 Z1579 63),(R Z7136 u64 64),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2521 113),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3599,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z5866 u48 48) u112 112),Z1146,Z1146⟩,⟨(R Z1862 u40 40),Z7465,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u78 Z291 78),Z3825,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1350 90),(R Z6650 u64 64),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z7696 u64 64),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,Z2876⟩,⟨⟨(R Z588 u16 16),(R (R Z4630 u48 48) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1475,Z6902,Z1475,Z1475⟩,⟨(R u107 Z2270 107),(R Z7850 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3067⟩,⟨⟨(R u84 Z972 84),(R (R (R Z5527 u48 48) u87 87) u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1647 u64 64),Z7195,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2553 113),Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,Z6118,Z1164,Z1164⟩,⟨Z1884,(R Z7554 u40 40),Z1884,Z1884⟩,Z2771⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3860,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1377,(R Z6769 u16 16),Z1377,Z1377⟩,⟨Z2087,(R Z7762 u64 64),Z2087,Z2087⟩,Z2893⟩,⟨⟨(R u78 Z712 78),(R (R (R Z4974 u48 48) u87 87) u112 112),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1519,(R Z7000 u64 64),Z1519,Z1519⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3104⟩,⟨⟨(R u84 Z1030 84),(R Z5584 u87 87),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1672,(R Z7320 u16 16),Z1672,Z1672⟩,(R u113 Z2605 113),Z3388⟩⟩,⟨⟨⟨Z139,Z3707,Z139,Z139⟩,⟨(R u84 Z1245 84),Z6354,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1950,(R Z7619 u40 40),Z1950,Z1950⟩,(R u63 Z2796 63)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z3954 u48 48) u112 112),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1409,Z6826,Z1409,Z1409⟩,⟨Z2178,Z7792,Z2178,Z2178⟩,(R Z2968 u26 26)⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R (R Z5049 u48 48) u112 112),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u78 Z1555 78),(R (R Z7067 u16 16) u64 64),(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u49 Z2502 49),(R Z3179 u64 64)⟩,⟨⟨(R Z1065 u22 22),(R (R Z5727 u48 48) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1754,(R (R Z7356 u16 16) u40 40),Z1754,Z1754⟩,(R Z2653 u20 20),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R (R Z5828 u48 48) u112 112),Z1134,Z1134⟩,⟨(R u107 Z1827 107),(R (R Z7397 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2686 49)⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1338 90),(R Z6530 u64 64),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1988,Z7662,Z1988,Z1988⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z4533 u48 48) u112 112),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z6868 u64 64),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2234 107),(R Z7831 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5469 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u63 Z1587 63),(R Z7146 u40 40),(R u63 Z1587 63),(R u63 Z1587 63)⟩,(R u49 Z2525 49),Z3301⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3604,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1151,Z5998,Z1151,Z1151⟩,⟨Z1867,(R Z7476 u40 40),Z1867,Z1867⟩,Z2742⟩,⟨⟨(R u8 Z303 8),Z3830,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1355 90),(R Z6686 u64 64),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2026,(R Z7717 u64 64),Z2026,Z2026⟩,Z2880⟩,⟨⟨Z602,(R (R Z4694 u48 48) u112 112),Z602,Z602⟩,⟨Z1493,(R (R Z6926 u16 16) u40 40),Z1493,Z1493⟩,(R u107 Z2277 107),Z3079⟩,⟨⟨(R u84 Z1018 84),(R Z5544 u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1653,Z7261,Z1653,Z1653⟩,(R u113 Z2557 113),Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z6154,Z1172,Z1172⟩,⟨Z1888,(R Z7565 u64 64),Z1888,Z1888⟩,Z2775⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1388,Z6783,Z1388,Z1388⟩,⟨(R (R Z2101 u72 72) u112 112),Z7772,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R (R Z4997 u48 48) u112 112),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R (R Z1543 u14 14) u22 22),(R Z7010 u40 40),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,(R u45 Z2337 45),(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u84 Z1034 84),Z5670,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1677,(R (R Z7326 u16 16) u40 40),Z1677,Z1677⟩,(R u113 Z2616 113),Z3395⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3716,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1276 u26 26),Z6406,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z1964 u40 40),(R Z7631 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u63 Z2805 63)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4332 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1413,(R Z6838 u64 64),Z1413,Z1413⟩,⟨Z2203,(R Z7797 u40 40),Z2203,Z2203⟩,Z2973⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5421 u22 22) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u78 Z1559 78),(R Z7089 u40 40),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2508 113),Z3186⟩,⟨⟨Z1078,(R (R Z5744 u48 48) u112 112),Z1078,Z1078⟩,⟨Z1769,(R Z7362 u16 16),Z1769,Z1769⟩,(R u84 Z2661 84),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1094 u87 87),(R (R Z5774 u48 48) u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1779,(R (R Z7371 u16 16) u40 40),Z1779,Z1779⟩,Z2666⟩,⟨⟨(R u84 Z187 84),Z3737,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1284 90),(R Z6426 u40 40),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1975,Z7647,Z1975,Z1975⟩,(R Z2834 u127 127)⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4351 u22 22) u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6843,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2214 43),(R (R Z7807 u40 40) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2983⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5444 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z7112 u40 40),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u113 Z2513 113),Z3205⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,(R (R Z5845 u48 48) u112 112),Z1139,Z1139⟩,⟨Z1840,Z7431,Z1840,Z1840⟩,(R u113 Z2712 113)⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R u90 Z1343 90),(R Z6578 u40 40),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1993,(R Z7674 u40 40),Z1993,Z1993⟩,Z2869⟩,⟨⟨Z565,(R (R Z4569 u48 48) u112 112),Z565,Z565⟩,⟨Z1466,(R (R Z6873 u40 40) u64 64),Z1466,Z1466⟩,⟨Z2242,(R Z7837 u40 40),Z2242,Z2242⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5489 u22 22) u48 48) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u79 Z1610 79),(R (R Z7162 u40 40) u64 64),(R u79 Z1610 79),(R u79 Z1610 79)⟩,(R u49 Z2530 49),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1156,Z6018,Z1156,Z1156⟩,⟨Z1876,(R Z7500 u64 64),Z1876,Z1876⟩,(R Z2757 u22 22)⟩,⟨⟨(R u79 Z344 79),Z3843,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,(R Z6725 u40 40),Z1361,Z1361⟩,⟨(R Z2044 u111 111),Z7737,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2885⟩,⟨⟨Z615,(R (R Z4703 u48 48) u112 112),Z615,Z615⟩,⟨Z1505,(R Z6958 u64 64),Z1505,Z1505⟩,(R (R u45 Z2312 45) u47 47),Z3095⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z5567 u48 48) u87 87) u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1661,(R Z7289 u64 64),Z1661,Z1661⟩,(R u49 Z2579 49),Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1210,(R Z6242 u16 16),Z1210,Z1210⟩,⟨(R u109 Z1924 109),Z7601,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2781⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R Z6800 u40 40),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7782 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨(R u79 Z758 79),(R (R Z5024 u48 48) u112 112),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u78 Z1548 78),(R Z7024 u40 40),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u109 (R u78 Z2364 78) 109),(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1039 84),Z5695,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7337 u16 16) u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2634,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,(R (R Z5791 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1784,(R (R Z7384 u16 16) u40 40),Z1784,Z1784⟩,Z2671⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,Z6442,Z1292,Z1292⟩,⟨Z1981,Z7653,Z1981,Z1981⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z6847 u64 64),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7816 u64 64),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5454 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1574,(R Z7127 u64 64),Z1574,Z1574⟩,(R u113 Z2517 113),Z3209⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,Z5860,Z1143,Z1143⟩,⟨Z1853,Z7457,Z1853,Z1853⟩,(R u113 Z2719 113)⟩,⟨⟨(R u78 Z281 78),Z3817,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1347 90),(R Z6598 u64 64),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z7684 u64 64),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,Z2873⟩,⟨⟨Z581,Z4576,Z581,Z581⟩,⟨Z1470,(R Z6883 u64 64),Z1470,Z1470⟩,⟨(R u43 Z2250 43),(R Z7845 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z962,(R (R (R Z5499 u22 22) u48 48) u112 112),Z962,Z962⟩,⟨Z1627,(R Z7172 u64 64),Z1627,Z1627⟩,(R u113 Z2550 113),(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1160,Z6086,Z1160,Z1160⟩,⟨Z1880,(R Z7538 u64 64),Z1880,Z1880⟩,Z2764⟩,⟨⟨(R u8 Z359 8),Z3854,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1369,(R Z6747 u64 64),Z1369,Z1369⟩,⟨Z2076,(R Z7753 u64 64),Z2076,Z2076⟩,Z2890⟩,⟨⟨(R u78 Z709 78),(R (R (R Z4961 u22 22) u48 48) u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1515 u77 77),(R Z6981 u64 64),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u109 Z2322 109),Z3101⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z5577 u48 48) u87 87) u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1668,(R Z7308 u16 16),Z1668,Z1668⟩,(R u113 Z2602 113),Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1238 84),Z6314,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1939,Z7615,Z1939,Z1939⟩,Z2786⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,⟨Z1404,Z6819,Z1404,Z1404⟩,⟨Z2175,Z7787,Z2175,Z2175⟩,Z2958⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z5045,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u90 Z1552 90),(R Z7035 u64 64),(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R u49 Z2495 49),Z3158⟩,⟨⟨Z1057,(R (R Z5700 u48 48) u112 112),Z1057,Z1057⟩,⟨Z1744,(R (R Z7347 u16 16) u40 40),Z1744,Z1744⟩,(R Z2650 u20 20),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1131,(R (R Z5808 u48 48) u112 112),Z1131,Z1131⟩,⟨(R u107 Z1815 107),(R (R Z7391 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2675⟩,⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1335 90),Z6482,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1985,(R Z7659 u64 64),Z1985,Z1985⟩,Z2844⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4490,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z6857 u40 40),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2230 107),Z7825,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5465 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u63 Z1581 63),(R Z7139 u40 40),(R u63 Z1581 63),(R u63 Z1581 63)⟩,Z2522,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1147,Z5978,Z1147,Z1147⟩,⟨(R Z1863 u40 40),(R Z7467 u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2731⟩,⟨⟨(R u78 Z293 78),Z3826,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1351 90),(R Z6662 u40 40),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2022 u47 47),Z7701,(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2877⟩,⟨⟨Z589,(R (R Z4632 u48 48) u112 112),Z589,Z589⟩,⟨Z1477,Z6910,Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z7851 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z988 u87 87),(R Z5532 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7201 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2554 113),Z3321⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z1165,Z6122,Z1165,Z1165⟩,⟨Z1885,(R (R Z7556 u40 40) u64 64),Z1885,Z1885⟩,Z2772⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3861,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1383,(R (R Z6773 u16 16) u40 40),Z1383,Z1383⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z7765 u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z714 78),(R Z4976 u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1523,(R Z7003 u40 40),Z1523,Z1523⟩,Z2329,Z3105⟩,⟨⟨(R u84 Z1031 84),Z5653,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1673,(R Z7321 u16 16),Z1673,Z1673⟩,(R u113 Z2612 113),Z3392⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R (R Z1251 u72 72) u87 87),Z6366,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1960,(R Z7620 u40 40),Z1960,Z1960⟩,Z2797⟩,⟨⟨(R u78 Z486 78),Z4076,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1410,(R Z6828 u64 64),Z1410,Z1410⟩,⟨Z2195,(R Z7793 u64 64),Z2195,Z2195⟩,(R Z2970 u26 26)⟩,⟨⟨(R u79 Z809 79),Z5054,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u90 Z1556 90),Z7068,(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u49 Z2505 49),(R Z3181 u64 64)⟩,⟨⟨(R Z1067 u22 22),(R (R Z5733 u48 48) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1755,(R Z7358 u16 16),Z1755,Z1755⟩,(R Z2654 u20 20),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R (R Z5829 u48 48) u112 112),Z1135,Z1135⟩,⟨(R u107 Z1828 107),Z7398,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1339 90),(R Z6546 u40 40),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z1989,(R Z7666 u64 64),Z1989,Z1989⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z4534 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z6869 u40 40),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2238 107),(R Z7832 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u90 Z926 90),(R (R (R Z5476 u22 22) u48 48) u112 112),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u63 Z1590 63),(R Z7151 u64 64),(R u63 Z1590 63),(R u63 Z1590 63)⟩,(R u49 Z2526 49),Z3303⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1152,(R Z6005 u40 40),Z1152,Z1152⟩,⟨Z1869,(R (R Z7478 u40 40) u64 64),Z1869,Z1869⟩,Z2746⟩,⟨⟨(R u8 Z306 8),Z3831,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u90 Z1356 90),(R Z6698 u64 64),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2029,(R (R Z7722 u40 40) u64 64),Z2029,Z2029⟩,Z2881⟩,⟨⟨Z608,(R (R Z4696 u48 48) u112 112),Z608,Z608⟩,⟨Z1494,(R (R Z6931 u16 16) u64 64),Z1494,Z1494⟩,(R u107 Z2278 107),Z3083⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5546 u48 48) u87 87) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1656,(R Z7264 u64 64),Z1656,Z1656⟩,(R u113 Z2558 113),Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1173,Z6158,Z1173,Z1173⟩,⟨Z1889,(R Z7572 u40 40),Z1889,Z1889⟩,Z2776⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,Z6786,Z1390,Z1390⟩,⟨Z2102,(R Z7775 u64 64),Z2102,Z2102⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 (R Z721 u77 77) 78),(R (R Z5007 u48 48) u112 112),(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z7013,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u109 Z2360 109),(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u84 Z1035 84),(R (R Z5675 u48 48) u112 112),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1678,(R (R Z7331 u16 16) u64 64),Z1678,Z1678⟩,(R u113 Z2617 113),Z3399⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3719,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1278 u26 26),Z6410,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z1965 u40 40),(R Z7632 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u63 Z2807 63)⟩,⟨⟨(R u78 Z492 78),(R Z4337 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,Z6839,Z1419,Z1419⟩,⟨Z2204,(R Z7802 u64 64),Z2204,Z2204⟩,(R u90 Z2976 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5423 u22 22) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1560,Z7092,Z1560,Z1560⟩,(R u113 Z2509 113),Z3189⟩,⟨⟨(R Z1089 u87 87),(R (R Z5745 u48 48) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1771,(R (R Z7364 u16 16) u40 40),Z1771,Z1771⟩,Z2662,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31682 ok31682)
