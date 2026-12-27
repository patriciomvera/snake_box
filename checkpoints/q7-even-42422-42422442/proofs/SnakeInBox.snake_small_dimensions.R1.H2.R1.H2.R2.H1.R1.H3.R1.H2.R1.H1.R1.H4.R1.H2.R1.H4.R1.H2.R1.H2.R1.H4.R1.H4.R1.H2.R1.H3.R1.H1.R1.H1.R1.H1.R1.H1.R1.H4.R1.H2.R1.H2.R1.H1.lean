import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s39484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 104465416306744) (lf 57349)) (node (lf 97318121824393) (lf 113259898847256) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472298791108) (lf 116560447045686) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15772246187) (lf 792723703766220812) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111943) (lf 3219847) (lf 130854635290686) (lf 110512261111943)) (node (lf 16308920467) (lf 927833887449874460) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 8265042170506912530496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8892402629997261095088) (lf 1044923084413141012) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83572884127876) (lf 1135014319085289502) (lf 83572884127876) (lf 83572884127876)) (node (lf 16845889715) (lf 6715371534432717832222) (lf 16845889715) (lf 16845889715)) (node (lf 8389369941) (lf 14966423564) (lf 8389369941) (lf 8389369941)) (node (lf 136905708437736) (lf 1098969579281874982) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88521357582479) (lf 1144024267454660680) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369674949) (lf 100066832859176) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 720652915320127496) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 1062946280089419812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1062963873080770640) (lf 1335443)) (node (lf 10994736873683535806474) (lf 7822284261949826400280) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858267791) (lf 131954818023496) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 1062946278478807052) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 139651063988259) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 16107044892) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 8855446067257749012544) (lf 2023635) (lf 2023635)) (node (lf 8389566579) (lf 93468420816916) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268893319) (lf 12886237248) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 14161412256) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 130853696176238) (lf 2089211) (lf 2089211))) (node (node (lf 1008911880453079192) (lf 1144046259834699888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 40136939708425) (lf 9150449844055423057960) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 96767761776648) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 1044938478649671716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 129754318340146) (lf 13221568645)) (node (lf 95119232770189) (lf 9298086838244058185752) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 138553498501216) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735783) (lf 8781316789903305113614) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955787) (lf 1597468) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543159) (lf 1080969471201902620) (lf 4362543159) (lf 4362543159)) (node (lf 8120901705) (lf 9371954905720602493000) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 1098959680723943444) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84122774184073) (lf 17046986878) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287656606) (lf 7379562407478526738462) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925349) (lf 122606552809508) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 134151156957240) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565637) (lf 6198817661073102192664) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 113261241024556) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 8560036922513145774088) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 1044926379994841126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 936856487249707076) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 774706000279355420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670280) (lf 9371846809433940754486) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510992464) (lf 9529917454) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 878296495940796446) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 1008922871206674460) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 9372062998708729348180) (lf 2056413) (lf 2056413)) (node (lf 16712130791) (lf 801730904363253796) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 927847081589628992) (lf 1269899) (lf 1269899)) (node (lf 1597507) (lf 9371873817837565493278) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1728688) (lf 7852597349) (lf 7852597349)) (node (lf 1148555359906676926) (lf 15973220462) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8486322021408760414342) (lf 8855193843688383250456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415749) (lf 9371846803936382615596) (lf 14027415749) (lf 14027415749)) (node (lf 8855486620552901755048) (lf 134149546344456) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244351) (lf 1062942977796014122) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 134152230699064) (lf 1106053)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970471896088716) (lf 138550679928886) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930661) (lf 91268860657676) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900803497552822404) (lf 3441021) (lf 127557308317776) (lf 900803497552822404)) (node (lf 7852204083) (lf 1134999473395925020) (lf 7852204083) (lf 7852204083)) (node (lf 9003002017000365523092) (lf 9371846814931498893376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 10738630676) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 13087604776) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845791403) (lf 8264898036627138740254) (lf 16845791403) (lf 16845791403)) (node (lf 1843421) (lf 14966439950) (lf 1843421) (lf 1843421)) (node (lf 16712106216) (lf 103365502828586) (lf 16712106216) (lf 16712106216))) (node (node (lf 105014031999119) (lf 1080980471888609364) (lf 105014031999119) (lf 105014031999119)) (node (lf 5302198343) (lf 116559507521576) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 792711608869699592) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 7674647265562168016932) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1071984266475061352) (lf 872488965)) (node (lf 15771984011) (lf 9298023787849274884120) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 116562057658446) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 1062926485121597452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 864791188308672540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826967) (lf 9298239982621621616704) (lf 1826967) (lf 1826967)) (node (lf 8389599349) (lf 882802293920530452) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546503) (lf 13826023502) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 123155906297886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 14966587448) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 68727732084845) (lf 103366039699506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 303139) (lf 756688302966538264) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 9371873823335123632168) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 1044923083607834632) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359007) (lf 12617809956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 130854501072952) (lf 11074183301)) (node (lf 97318390243469) (lf 9150539907251877609496) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 139654083887216) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 96767761825806) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113259295359110) (lf 107215269134364) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558569) (lf 927851479636181020) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 9372081006510169096264) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863572) (lf 1098981673104474132) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 87971199107220) (lf 954870335600754742) (lf 87971199107220) (lf 87971199107220)) (node (lf 175926223028280) (lf 8855301933377975222302) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 116010289250342) (lf 1925351) (lf 1925351)) (node (lf 1139544861982818492) (lf 129754989854828) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1026913085091496068) (lf 7379409281792660979736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1044945627757707400) (lf 136350985551916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 1044931879700856840) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326247) (lf 104464745218086) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 1044949475376562256) (lf 7305658333200028598407)) (node (lf 132503030833321) (lf 900806791724777500) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728707) (lf 9371873831031705026614) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 114358739402766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 878301993499017246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94300641436780481776779288) (lf 1144030862041055260) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1826971) (lf 9372063005305799114848) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 936838893184614436) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279072873654468620) (lf 1080969471201927232) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 14161428530) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 846768000416923684) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 94568200896536) (lf 22542605918217) (lf 22542605918217)) (node (lf 13624713357) (lf 9150593961442522431532) (lf 13624713357) (lf 13624713357)) (node (lf 7449976939) (lf 720657313635139596) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 1062952877561839658) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 127555966730344) (lf 1597573)) (node (lf 1044931881915957412) (lf 7600878297068635340824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 61028197556295) (lf 116561118134336) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314358828) (lf 7231889365801174908940) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 900812294652502148) (lf 3383707) (lf 130857453863016) (lf 900812294652502148)) (node (lf 3825508373) (lf 1116987273641295900) (lf 3825508373) (lf 3825508373)) (node (lf 729111) (lf 9150512907644345892928) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 846766899831537684) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080579607) (lf 13087637548) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065121946) (lf 94568603549726) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2072797) (lf 116011094409236) (lf 2072797) (lf 2072797)) (node (lf 8389615723) (lf 1098971778305130538) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843072142) (lf 1080987068958376032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 138549740404776) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 720657313366704136) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 855774093315080228) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 15839133804) (lf 2483134469)) (node (lf 59926403964965) (lf 8265042148516679974936) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 139651802185806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1071960074803331084) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 954870333587488792) (lf 1946263557) (lf 1946263557)) (node (lf 105015642742935) (lf 1008906378532012060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568218308758) (lf 9372081002112122585152) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8389566565) (lf 11812372500) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 16107462768) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 139648580960286) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 134154579869812) (lf 123709958095056) (lf 123709958095056)) (node (lf 1711436586065690716) (lf 1062947379332612146) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1368227) (lf 864774695634042904) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 9371954888128416448552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 10738532360) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 129753378816036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 13153894456) (lf 1006706695)) (node (lf 130304007577741) (lf 9298167903037351002136) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 7379562420672666271798) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374734) (lf 10738581518) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5435940877) (lf 123158389325852) (lf 5435940877) (lf 5435940877)) (node (lf 66524279136297) (lf 1117002666804314140) (lf 66524279136297) (lf 66524279136297)) (node (lf 679963) (lf 9371900865823608832078) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 8781587009179482718228) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 7822320294045380313118) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 122607493316658) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 1071964474192019524) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 8855148807692109463576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7181295691) (lf 7600878308063751618604) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899561) (lf 882808890184990728) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326251) (lf 96768432209962) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1677795333) (lf 3375481) (lf 1062977068025610344) (lf 1677795333)) (node (lf 1080969475564863656) (lf 1080950779503951900) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 64327135043605) (lf 9371900852629469298742) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 134149948997646) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944596496389) (lf 954849988058570782) (lf 15944596496389) (lf 15944596496389)) (node (lf 16845889725) (lf 1144037459110920220) (lf 16845889725) (lf 16845889725)) (node (lf 2056395) (lf 1004380791356112904) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 11007164452) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 1135014321366990912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565910847266882) (lf 9371954882630858309662) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6778560549) (lf 130856045215854) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 792727003911766052) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 7822194189957278826520) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027366541) (lf 9298239971626505338924) (lf 14027366541) (lf 14027366541)) (node (lf 16040960235) (lf 747685508469276684) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 130853293113386) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1540272) (lf 1597575)) (node (lf 1400875) (lf 9297978751853001097240) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 138551351017536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 103365905317900) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 1387139474911428628) (lf 13422362652) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 581655) (lf 8855392024062220468288) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 792727002838024212) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 12215148598) (lf 3691241495) (lf 3691241495)) (node (lf 16980123837) (lf 8855211861385427648542) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 14161182740) (lf 778271) (lf 778271)) (node (lf 16980599019) (lf 12617908384) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 1144037459110920259) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165191) (lf 9371765736944066543656) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 1098968476816965668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 1098976173398360114) (lf 4630814725)) (node (lf 103915728511147) (lf 9371846792941266337816) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412361) (lf 138552693194836) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 127552744914956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988677) (lf 1144021517937393688) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974220161174) (lf 900825483422728220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 8855392028460266979400) (lf 5973385241) (lf 5973385241)) (node (lf 136905641320661) (lf 97866467393556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573028832560988180) (lf 16643981379) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819292319) (lf 8264961087021922041886) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1826976) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 104464342564920) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3020234789) (lf 1080947480969052184) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035271) (lf 9372062974519473537064) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 8560027915313891016712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 103365905530918) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 15838576696) (lf 10134560903)) (node (lf 130304812884109) (lf 9298275989428408090648) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 9371810780636921724982) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 103365905334286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149538950201356) (lf 138551552344092) (lf 149538950201356) (lf 149538950201356)) (node (lf 8120705081) (lf 1008919572671741980) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608356753915930) (lf 9298167936022699835476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 134150351650836) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 1144021519950659638) (lf 10671579283) (lf 10671579283)) (node (lf 106115624304816) (lf 9298059819944828796958) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 14966816944) (lf 1990819) (lf 1990819)) (node (lf 140204578824383) (lf 1062977066146562152) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 127005875298439) (lf 92369177608216) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663115) (lf 9297978762848117375020) (lf 1663115) (lf 1663115)) (node (lf 132506789159081) (lf 107761266884616) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359031) (lf 1098975077511102506) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 15839232108) (lf 40134926082057)) (node (lf 1080969475564863656) (lf 11274616860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134705007206597) (lf 9298276005921082507318) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 96767761874964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1946329093) (lf 1008895937332641822) (lf 1946329093) (lf 1946329093)) (node (lf 12684976283) (lf 1135043453861691420) (lf 12684976283) (lf 12684976283)) (node (lf 1810525) (lf 122604673761288) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 91270202982438) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14295834821) (lf 9298275992726942973982) (lf 14295834821) (lf 14295834821)) (node (lf 15638241445) (lf 15839518828) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 801737501701455908) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999369) (lf 9371720692151699734552) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 9372080991117006307372) (lf 15906611397) (lf 15906611397)) (node (lf 16846282987) (lf 882793497290637324) (lf 16846282987) (lf 16846282987)) (node (lf 3293509) (lf 1062947380406353970) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 107763951239224) (lf 90117)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (node (lf 990906280788394124) (lf 123157516910646) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9224444023324234301610) (lf 738667308461096972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325701) (lf 3375485) (lf 130855037943876) (lf 92919001325701)) (node (lf 1089971177395601554) (lf 1008898681950502940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 8855337980866691924032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919390896) (lf 1062937482922655764) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954846693886673028) (lf 1144003926154002462) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819194011) (lf 7084306415907579953182) (lf 12819194011) (lf 12819194011)) (node (lf 6241820701) (lf 1004392886386851854) (lf 6241820701) (lf 6241820701)) (node (lf 16712122612) (lf 11141382182) (lf 16712122612) (lf 16712122612))) (node (node (lf 105014166282391) (lf 1144024264971190339) (lf 105014166282391) (lf 105014166282391)) (node (lf 14295801989) (lf 105564391079976) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 792710509358055432) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 1098975077108449316) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1071971072335528016) (lf 1597587)) (node (lf 1342130965958639626) (lf 8265006119719660945432) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967695) (lf 136352864600136) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 1098975075497836556) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403045515) (lf 107212584484888) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 16643981340) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728663) (lf 9150593972437638709312) (lf 1728663) (lf 1728663)) (node (lf 7852679253) (lf 801737500627714068) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282175639) (lf 12885450816) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 105563719991326) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 14966718624) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 134152231059572) (lf 2056435) (lf 2056435))) (node (node (lf 123158188531870) (lf 1135043456478969976) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729796874309) (lf 9298023796645367906344) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 87970057486344) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 1062952877159186468) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 134152364916786) (lf 10000375941)) (node (lf 130303739125925) (lf 9371873814539030609944) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965263) (lf 139653010145376) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 81373390077966) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955783) (lf 100066497314844) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825655849) (lf 1116998268757737500) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 9150666034429723279432) (lf 5973286937) (lf 5973286937)) (node (lf 139104664461525) (lf 9932570644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 7600923336363444011038) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1044957720103157796) (lf 1990885) (lf 1990885)) (node (lf 1139548161054572732) (lf 1310776) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 774711505958748292) (lf 6346391613663047041048) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107132035209) (lf 116559775957036) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 91268592222216) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 11140530214) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 1044942878306795588) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 10603446300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 7822347328837284118582) (lf 696403) (lf 696403)) (node (lf 1657386792662171728) (lf 936852086116188174) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1080980466318344220) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810587) (lf 9372081013107238862932) (lf 1810587) (lf 1810587)) (node (lf 16712130743) (lf 90170691354660) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279038238836817932) (lf 954870336271843392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1826992) (lf 7047258181) (lf 7047258181)) (node (lf 1148553160883421374) (lf 16375873652) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1035927981061849222) (lf 9150341748868272947224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906513099) (lf 9150512896649229615148) (lf 15906513099) (lf 15906513099)) (node (lf 9150634525732254580904) (lf 792711609138135052) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 11408965674) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1441848) (lf 1138821)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298741900) (lf 139650191573046) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 68727060930605) (lf 792727002301153292) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 3506557) (lf 129756331606096) (lf 900812293645844612)) (node (lf 3422855189) (lf 1144006672784883740) (lf 3422855189) (lf 3422855189)) (node (lf 729171) (lf 7822347334334842257472) (lf 729171) (lf 729171)) (node (lf 111830139851395719213236274) (lf 792723704303091732) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 116558434312324) (lf 819747502097350696) (lf 116558434312324) (lf 116558434312324)) (node (lf 855787295240175770) (lf 9150341752166807830558) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 116009215361044) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 882798996190953514) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 1135023667417153620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6912811079) (lf 123156577386536) (lf 6912811079) (lf 6912811079)) (node (lf 7449944167) (lf 846754804398145544) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 9002812838871671652388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 15570698344) (lf 1409359877)) (node (lf 1053936882281627786) (lf 9371810764144247308312) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 123159127523406) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 9395699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 878307490654584856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642841255) (lf 900819985864507420) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 9372026958916594040896) (lf 2023623) (lf 2023623)) (node (lf 8121131109) (lf 1044931880506163220) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282224791) (lf 14228676692) (lf 12282224791) (lf 12282224791)) (node (lf 1432179870104207390) (lf 131951999451166) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1585320401457348688) (lf 14161510560) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 855781796473192498) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 774702701744455704) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 9371900844932887904296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 1062937482117349384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 104464611000356) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 134153036005432) (lf 13221666949)) (node (lf 130304007577765) (lf 9298113859841822457880) (lf 130304007577765) (lf 130304007577765)) (node (lf 7584096337) (lf 138555109113976) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 103364831592462) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113260302033034) (lf 109964249595932) (lf 113260302033034) (lf 113260302033034)) (node (lf 35737953558553) (lf 954873077803057180) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 8855392031758801862734) (lf 761883) (lf 761883)) (node (lf 1117027414004498644) (lf 12617678868) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 84122707067016) (lf 1008906383028650038) (lf 84122707067016) (lf 84122707067016)) (node (lf 21475369022) (lf 9150449838557864919070) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 122607359016998) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 134153036365940) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 7600770210677578252312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747592) (lf 138550008840236) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803301) (lf 11812274184) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 114360350015526) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1062963873886077008) (lf 1122313)) (node (lf 132504104607917) (lf 927828389891653660) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 8265096208204882935862) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 127552879132686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 900809546275553310) (lf 1220629) (lf 1220629)) (node (lf 12819341491) (lf 1080987063388209180) (lf 12819341491) (lf 12819341491)) (node (lf 1728715) (lf 9372081019704308629600) (lf 1728715) (lf 1728715)) (node (lf 17114783927) (lf 1044925284241702948) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 1080971125838446656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 14966734898) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 8560036937906308562980) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 6715389545532692463640) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463885) (lf 9298167914032467279916) (lf 15906463885) (lf 15906463885)) (node (lf 8255283307) (lf 792714907673067532) (lf 8255283307) (lf 8255283307)) (node (lf 3473729) (lf 12617859114) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 129754989985900) (lf 1138823)) (node (lf 1044928033423917192) (lf 7822239225953552613400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 123158187999296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 93467883945996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3408255) (lf 134155988795496) (lf 1138699)) (node (lf 7852204069) (lf 1144008871808172060) (lf 7852204069) (lf 7852204069)) (node (lf 680007) (lf 9298086860234290741312) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 7674584206371291693076) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 1008900885470511148) (lf 1677910023) (lf 1677910023)) (node (lf 1126003272882405530) (lf 6715389548831227346974) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 794719) (lf 950373880517230612) (lf 794719) (lf 794719)) (node (lf 8523833451) (lf 11409817642) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 139649252048936) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 792714907404632072) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 936838887815708708) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 15973351534) (lf 4630618117)) (node (lf 59926403964941) (lf 8855337958876459368472) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 123159530176596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 12617613324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3020136461) (lf 1008913529116033048) (lf 3020136461) (lf 3020136461)) (node (lf 135802505322663) (lf 1116992771199516700) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 9150512912042392404040) (lf 6510288981) (lf 6510288981)) (node (lf 8389566549) (lf 801722101290909716) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 16107724912) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691372703) (lf 7379517371482252951582) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714698912) (lf 134155385176180) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1711436585663037532) (lf 1098976176351641650) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1400995) (lf 900803493189877784) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 9150666016837537234984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820872) (lf 6125057697579801018376) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 130852890460196) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 1098992666072973368) (lf 2617319431)) (node (lf 103915460010125) (lf 9371954879332323426328) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 7600923349557583544374) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 90169483231246) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435940873) (lf 131948911812636) (lf 5435940873) (lf 5435940873)) (node (lf 66524279136281) (lf 1135017065582231580) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007691) (lf 9372026966613175435342) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 114359142055956) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 1135007172595253302) (lf 2080612379) (lf 2080612379)) (node (lf 106115691421857) (lf 8265042151815214858270) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 14161412152) (lf 1925315) (lf 1925315)) (node (lf 14093884494345342271550) (lf 13154648132) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120682653817520134) (lf 9150296712871999160344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214667) (lf 8264961094718503436332) (lf 5302214667) (lf 5302214667)) (node (lf 128108474212521) (lf 936852085713534984) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391797) (lf 103365905563690) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2751668233) (lf 3408249) (lf 1071984267280367720) (lf 2751668233)) (node (lf 131953275011240) (lf 1116979577059786780) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632900) (lf 9150593966940080570422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 738678309751390228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946361877) (lf 954852741804097566) (lf 1946361877) (lf 1946361877)) (node (lf 12685041835) (lf 1117024657037197340) (lf 12685041835) (lf 12685041835)) (node (lf 1663131) (lf 1004392885984198664) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 765703206855852070) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 1144019869408149568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 9150666011339979096094) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 1728700) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 765702100364902436) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 8264916047727113371672) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611409) (lf 9372026947921477763116) (lf 15906611409) (lf 15906611409)) (node (lf 16846266603) (lf 96767761809420) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 134151828045866) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1062957276011003972) (lf 1204363)) (node (lf 1342096881098178570) (lf 9371765728147973521432) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 100949364644899552838074382) (lf 139650862661696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726061) (lf 882802293383659532) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1387172460663029780) (lf 13825064988) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 974871) (lf 9150539929242110165056) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 765693304271880212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691175943) (lf 12214362166) (lf 3691175943) (lf 3691175943)) (node (lf 16980091053) (lf 9150359766565317345310) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 14966489108) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 114361021759568) (lf 2072827) (lf 2072827))) (node (node (lf 123708011454617) (lf 1144037463741677664) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503777927) (lf 7379562412976084877352) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 738678308946083848) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 11006312484) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 11945836594) (lf 9463472261)) (node (lf 97318390292621) (lf 7822347312344609701912) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 139652204838996) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 129751768203276) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 94567463469188) (lf 107212987154460) (lf 94567463469188) (lf 94567463469188)) (node (lf 1107986125593821334) (lf 927847081589604380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 9150539933640156676168) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 103364025581588) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028832560988168) (lf 16644595832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325175) (lf 9150404802561591132190) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 116010289233956) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 114359947362360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 1116976278524887064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 100067101294636) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 90169080578056) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 1044931881714122790) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 15972810808) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 9372062965723380514840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948553) (lf 7600959378354602573878) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 936845489046421518) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 149538950201352) (lf 139648916504604) (lf 149538950201352) (lf 149538950201352)) (node (lf 3825541145) (lf 1080977167783411740) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 9150666041026793046100) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 747687708834709540) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 900825489529700416) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304800) (lf 9371846796239801221150) (lf 106115624304800) (lf 106115624304800)) (node (lf 8929278100447367282850) (lf 116011631509572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 1099005863165591656) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 819747502366670982) (lf 6715371531134182948888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15772278987) (lf 8855337969871575646252) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 114358336749576) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424567) (lf 11812552746) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 15973449838) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 819747494782369820) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 9372080996614564446262) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506789224625) (lf 801728704534691860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704491029) (lf 1008913529518686238) (lf 5704491029) (lf 5704491029)) (node (lf 16845873323) (lf 1144050653250650140) (lf 16845873323) (lf 16845873323)) (node (lf 6510321749) (lf 855758701561626632) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 103365234393126) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357615255) (lf 1080973874818842696) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369576645) (lf 9372080983420424912926) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 15973736558) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 96768029556772) (lf 3326217) (lf 3326217))) (node (node (lf 97318121824421) (lf 100065759117336) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832672909) (lf 105565330604086) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 1044923083876270092) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 1098976177425383474) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 127555160834104) (lf 90119)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963874826322060) (lf 131953610063926) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941613) (lf 846766899294666764) (lf 1941613) (lf 1941613))) (node (node (lf 110512261243017) (lf 3391869) (lf 134153572876356) (lf 110512261243017)) (node (lf 3825623077) (lf 1080956277062172700) (lf 3825623077) (lf 3825623077)) (node (lf 1098999269653364884) (lf 9150485886046581620800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367650955440) (lf 1071944682177413140) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 116558434312338) (lf 1144021518340046878) (lf 116558434312338) (lf 116558434312338)) (node (lf 16845889707) (lf 7379454321087469649950) (lf 16845889707) (lf 16845889707)) (node (lf 8389369885) (lf 122605076414478) (lf 8389369885) (lf 8389369885)) (node (lf 136905708437736) (lf 96768433061930) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 109962437656616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 846753704886501384) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 11812503588) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 13960085584) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 8855301930079440338968) (lf 11611234443) (lf 11611234443)) (node (lf 131405532717255) (lf 138551887888456) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177901) (lf 11812306956) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 34638307680295) (lf 16912449564) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 9298167925027583557696) (lf 1827015) (lf 1827015)) (node (lf 68727597867109) (lf 96766955814932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 109961766567966) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 116010423418930) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 1441952) (lf 2056427) (lf 2056427))) (node (node (lf 1008911880453079192) (lf 1144052856904466556) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120437257) (lf 9371810772940340330536) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 103364831543304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 1071960076413943844) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 127555966140472) (lf 11074117765)) (node (lf 130303739125901) (lf 8265096191712208519192) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 136355548954736) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 738678309348737038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86871016292486) (lf 107214597963804) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825655833) (lf 1135012667535654940) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 9372026963314640552008) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513108) (lf 936852086518841364) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88520954912905) (lf 878307492667850806) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028280) (lf 7822284265248361283614) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 14161313828) (lf 1876163) (lf 1876163)) (node (lf 1139548160517701820) (lf 107764757299268) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026915284316102818) (lf 86871619387416) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1044949476249747652) (lf 123156845821996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 96766150508552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227943) (lf 1044938478783889446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 1062957276816310340) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 819741997224149020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 942163) (lf 8265069186607118663734) (lf 942163) (lf 942163)) (node (lf 1657386792662138960) (lf 12617629710) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 1117009263874179100) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827019) (lf 9372026976508780085344) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 103365100175396) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164980977407000588) (lf 1008913531800387648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 8855392005370522796062) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1062965522482430002) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 792724804888477732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 9297915701458217795608) (lf 1384489) (lf 1384489)) (node (lf 14027415693) (lf 9371873825534146887724) (lf 14027415693) (lf 14027415693)) (node (lf 9150666052579047833768) (lf 846754804666581004) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375425) (lf 882808892466692138) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 107764757430340) (lf 1204357)) (node (lf 128104984289417) (lf 139648178307096) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 109964048269376) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 765688906225369100) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 130855843250256) (lf 7379454317793297612932)) (node (lf 7852154917) (lf 11543085084) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 8265069192104676802624) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1080971124227833896) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 9297915704756752678942) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810645) (lf 122606285127700) (lf 1810645) (lf 1810645)) (node (lf 8523849851) (lf 1044928582776586282) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 1144030864524427348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4899528711) (lf 131952670539816) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 8781289765007005958152) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 97867541135396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 1071986465498316908) (lf 2483101701)) (node (lf 1417261) (lf 7600959361861928157208) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 136353267253326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 936852085981970444) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 900809545872900120) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 927841584031383580) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 9298276011418640646208) (lf 1630359) (lf 1630359)) (node (lf 8121131093) (lf 1062946279015677972) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 136350046027806) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 129756533358700) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065756268) (lf 936846589766008882) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 352291) (lf 10200776728) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 9150593959243499175976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 1071944681372106760) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 114360215797796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 1540152) (lf 13221798021)) (node (lf 103915728511117) (lf 9371900836136794882072) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 139654620758136) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788374758) (lf 936836692953399310) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113260302033030) (lf 116559171977244) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524816023607) (lf 1008916274136809500) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 9150539936938691559502) (lf 680011) (lf 680011)) (node (lf 1135041812513980628) (lf 9002893894868871446548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87971199107208) (lf 1008913531129298998) (lf 87971199107208) (lf 87971199107208)) (node (lf 175926223028280) (lf 9298023791147809767454) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 14966669354) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 1540256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10846928731713944436742) (lf 7822131139562495524888) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044949476249731208) (lf 139649520484396) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789388489) (lf 1044909887320424456) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195179) (lf 127554489745446) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677795335) (lf 3424627) (lf 1071971073140834384) (lf 1677795335)) (node (lf 132504104607913) (lf 954849988058529820) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728659) (lf 9150539923744552026166) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 129751902421006) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1946329107) (lf 900827138461597726) (lf 1946329107) (lf 1946329107)) (node (lf 12819341483) (lf 1117015860944044060) (lf 12819341483) (lf 12819341483)) (node (lf 2056403) (lf 9372063014101892137072) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 1062939682751217700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279072873654419468) (lf 1116999922857476160) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 55531042054213) (lf 9150593953745941037086) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 127558314950712) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174537) (lf 7379472332187444281368) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771269) (lf 9371954890327439704108) (lf 14832771269) (lf 14832771269)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 127554758180906) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 130854501613678) (lf 1204359)) (node (lf 1044931881915957384) (lf 8264961083723387158552) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100948774286038799349235726) (lf 131954281152576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177963) (lf 801737500090843148) (lf 16175177963) (lf 16175177963))) (node (node (lf 1006739467) (lf 3441023) (lf 134156257230956) (lf 1006739467)) (node (lf 7852204053) (lf 12214255644) (lf 7852204053) (lf 7852204053)) (node (lf 778263) (lf 9371873836529263165504) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 9002749779680795328532) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 1008913530458210348) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372394033306) (lf 7379472335485979164702) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 778319) (lf 1062965520469164052) (lf 778319) (lf 778319)) (node (lf 17114833147) (lf 97868347342898) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 1144037459110920227) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490512007) (lf 7084369471799921393704) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 846758102933078024) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 1044925280483213348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 16376004724) (lf 2483200005)) (node (lf 59926403915789) (lf 9150485864056349065240) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 131955623329876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 104463000387596) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887652997285959254020) (lf 1080971123154092056) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855784546461073558) (lf 1135007169977434140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 9298086864632337252424) (lf 5973385289) (lf 5973385289)) (node (lf 7852564565) (lf 7674647256766074994708) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330428896601853558792) (lf 16643981347) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200686117047) (lf 7600878300367170224158) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958095008) (lf 1310803) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 11946688562) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1466531) (lf 927825091356753944) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 9372026945722454507560) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 792723703497785352) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 134151425392676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 13959299128) (lf 2617368583)) (node (lf 130304812884133) (lf 9298239960631389061144) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595529) (lf 9150449851752004452406) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 91268994875406) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5435924489) (lf 131948912074780) (lf 5435924489) (lf 5435924489)) (node (lf 4362543145) (lf 1144024264971190300) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 9298276019115222040654) (lf 614427) (lf 614427)) (node (lf 8121147447) (lf 9003056024455457079316) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 1135014320695902262) (lf 1946378259) (lf 1946378259)) (node (lf 106115691323553) (lf 8855337962174994251806) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 14966718520) (lf 1925283) (lf 1925283)) (node (lf 115457101795695841518534718) (lf 1062963872007028816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 9297870665461944008728) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695947) (lf 8855256905078282829868) (lf 1695947) (lf 1695947)) (node (lf 136905372803273) (lf 1044938476770623496) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506485) (lf 882802295396925482) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899151881) (lf 3424633) (lf 15570796648) (lf 4899151881)) (node (lf 131954281685164) (lf 1134993975837704220) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762089264516544363790356) (lf 9298167919530025418806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 747685509006147604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 954849988058832926) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685041819) (lf 1135039055815114780) (lf 12685041819) (lf 12685041819)) (node (lf 2056347) (lf 122607358771208) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 96768164626470) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 1144021520621748288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 9298239963929923944478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1827004) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 846770199440212004) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999397) (lf 9150359763266782461976) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832771213) (lf 9298276000423524368428) (lf 14832771213) (lf 14832771213)) (node (lf 15906726091) (lf 87970325921804) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 97868346490930) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 13154779204) (lf 1335435)) (node (lf 1342130966025822242) (lf 7379562404179991855128) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 131405666967755) (lf 116561655005256) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 936845488912203788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 107214597963811) (lf 10403029131) (lf 10403029131)) (node (lf 1387172460662915092) (lf 14227767324) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 103367511432038938879508502) (lf 9298113881832055013440) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131123) (lf 846770198366470164) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472877) (lf 9297933719155262193694) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 116009483894820) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 127555161292904) (lf 17114816755) (lf 17114816755))) (node (node (lf 105563922088088) (lf 1135039060579942512) (lf 105563922088088) (lf 105563922088088)) (node (lf 8486430125394151096454) (lf 8265006128515753967656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 747685508200841224) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 882808892064038948) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 1071960077353467954) (lf 10000343173)) (node (lf 130304007577771) (lf 8855364980474223640600) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465225) (lf 131956428636256) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735787) (lf 130851279847436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 107213658325020) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 954868679756480540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 9298113886230101524552) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 936830091722686484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028832560971784) (lf 16912769148) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 9297978755151535980574) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 122607359000612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664395965) (lf 127554087092280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552453) (lf 1134990677302804504) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035269) (lf 105564659515436) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 792724803009429512) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 11812519974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 16375513144) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 9372080980121890029592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16175079633) (lf 7822320307239519846454) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 11812323342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 149538950184968) (lf 139651063988252) (lf 149538950184968) (lf 149538950184968)) (node (lf 8120639529) (lf 1135020364117164060) (lf 8120639529) (lf 8120639529)) (node (lf 1810643) (lf 9298239993616737894484) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 765702107344224292) (lf 16712130803) (lf 16712130803))) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 106115624206496) (lf 9150512888952648220702) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 127558315540584) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 15570567272) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035927981128999074) (lf 7084306412609045069848) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893197963) (lf 9150485875051465343020) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 127552476479496) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 97867943788586) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 16376103028) (lf 92919001325703)) (node (lf 12282388627) (lf 864783491727163420) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 7600959383852160712768) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919587536) (lf 87970862792724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108257235091) (lf 1080971123556745246) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259563) (lf 1144052852273938460) (lf 12819259563) (lf 12819259563)) (node (lf 8389402717) (lf 1044957718224109576) (lf 8389402717) (lf 8389402717)) (node (lf 13872496542763149099064) (lf 1044926383753330726) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357615247) (lf 1135017070347386952) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490495621) (lf 94569274638376) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 16376291444) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 103365905514532) (lf 3178765) (lf 3178765))) (node (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906414733) (lf 109963377180726) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787)) (node (lf 3375433) (lf 11946819634) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 129754184122424) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 131951596797976) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472298791052) (lf 136351656640566) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727060930667) (lf 90169349013516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 756688309476966532) (lf 3416479) (lf 9003056057440805912656) (lf 756688309476966532)) (node (lf 3825623061) (lf 1116985074618007580) (lf 3825623061) (lf 3825623061)) (node (lf 1098995421161226388) (lf 9298059838636526469184) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085497268139327664) (lf 1098966279941685268) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954846693886673028) (lf 11275624488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12013887643) (lf 7822176178857304195102) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 1044957718626762766) (lf 15101305045) (lf 15101305045)) (node (lf 16712122600) (lf 93469226237994) (lf 16712122600) (lf 16712122600))) (node (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 113260972589096) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 720654014831771656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 801730897383931940) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1062977067220303976) (lf 1089541)) (node (lf 15772000427) (lf 9150449835259330035736) (lf 15772000427) (lf 15772000427)) (node (lf 113813078204559) (lf 139651399532616) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 97865930522636) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 819744752580083736) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680279) (lf 17046683676) (lf 34638307680279) (lf 34638307680279)) (node (lf 2023647) (lf 9150666030031676768320) (lf 2023647) (lf 2023647)) (node (lf 68727597867093) (lf 103365905383444) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 116558836432926) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 122607493185586) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 97867272749106) (lf 2072701) (lf 2072701))) (node (node (lf 123158188531864) (lf 711652306021744664) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259970569) (lf 9371846801737359360040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 936836692550746120) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1098981674178215972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 129754989428792) (lf 13221601413)) (node (lf 103915728511141) (lf 8855392002071987912728) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223433) (lf 138554572243056) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485263) (lf 747685508603494414) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927828394254614662) (lf 105564055535644) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8120639543) (lf 1144019866924613660) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 9298276015816687157320) (lf 761931) (lf 761931)) (node (lf 1135043461982863588) (lf 1062952876085444628) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 720660063086346376) (lf 900827140072210486) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028280) (lf 8265006123018195828766) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 14966620196) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 127555966599272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 6715326495137909162008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 936859236700815496) (lf 131952938975276) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915945) (lf 103365905285128) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 12617826342) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13154877508) (lf 13356032135)) (node (lf 106114751766697) (lf 864777994168942620) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 9298086854736732602422) (lf 1745107) (lf 1745107)) (node (lf 1657386792527921232) (lf 8781587005880947834894) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 819744752982736926) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 1135023662652096540) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056415) (lf 9298276029010826690656) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 855774099891798052) (lf 16577880247) (lf 16577880247))) (node (node (lf 1279072873654468628) (lf 1080969471201902627) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 9150539910550412492830) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1062972119552196658) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 747687701855387684) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 9371702677753190219800) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906463941) (lf 8265096202707324796972) (lf 15906463941) (lf 15906463941)) (node (lf 9150666052578913616040) (lf 8781289767206029213708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408193) (lf 936852087995236394) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 114361827197008) (lf 1335429)) (node (lf 792726454291169416) (lf 7084369463003828371480) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 61028331806735) (lf 113262583201856) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144620) (lf 846770197829599244) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 900812294652502150) (lf 3359103) (lf 134154378182736) (lf 900812294652502150)) (node (lf 7852154901) (lf 900814488306286620) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 8855365002464456196160) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 738671706507608084) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910035) (lf 1144021519011135528) (lf 1677910035) (lf 1677910035)) (node (lf 1126004373065187482) (lf 9371702681051725103134) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16980353237) (lf 116010289102868) (lf 16980353237) (lf 16980353237)) (node (lf 8389615731) (lf 1062942981286101034) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627843104910) (lf 1144030866671910996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6912860231) (lf 136350717116456) (lf 6912860231) (lf 6912860231)) (node (lf 7449927751) (lf 78074452492296) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 103365099323428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 1099008063262589036) (lf 4630585349)) (node (lf 24741897609229) (lf 7822320290746845429784) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 138552290541646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 1062952875548573708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946263563) (lf 900827138058944536) (lf 1946263563) (lf 1946263563)) (node (lf 135801968418983) (lf 954863182198259740) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 9372062987713613070400) (lf 2023575) (lf 2023575)) (node (lf 68727329300565) (lf 1098975076034707476) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 138549069316126) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 129757338665068) (lf 123709890896033) (lf 123709890896033)) (node (lf 1711436586065756252) (lf 1044932980823097394) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1351843) (lf 819738698689249304) (lf 1351843) (lf 1351843)) (node (lf 99135754491495030974873608) (lf 9298167911833444024360) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 62129453998121) (lf 1098966279136378888) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 127554355527716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3178861) (lf 12751192120) (lf 1105927)) (node (lf 130304812916909) (lf 9150593950447406153752) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206735) (lf 139654889193596) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317913796814) (lf 1062937482520002574) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1006739465) (lf 116561319460892) (lf 1006739465) (lf 1006739465)) (node (lf 31339772715033) (lf 1080973869248479260) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007699) (lf 9298113889528636407886) (lf 1007699) (lf 1007699)) (node (lf 1135043461982748884) (lf 107762072190996) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 87971199090824) (lf 1080971125167358006) (lf 87971199090824) (lf 87971199090824)) (node (lf 21475369016) (lf 9371810767442782191646) (lf 21475369016) (lf 21475369016)) (node (lf 1892515) (lf 116010423550002) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902398014) (lf 1062957274937262148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144912192706764834) (lf 8264852997332330070040) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663051) (lf 7379517379178834346028) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 9127264264) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244331) (lf 801737502104109098) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899020807) (lf 3252619) (lf 13960183888) (lf 4899020807)) (node (lf 105564995944616) (lf 1008893184392282140) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 9298113876334496874550) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 130851414065166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704425491) (lf 927831144039825438) (lf 5704425491) (lf 5704425491)) (node (lf 12819341467) (lf 1135030259721961500) (lf 12819341467) (lf 12819341467)) (node (lf 1728667) (lf 9372081028500401651824) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 1098968479770247204) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 1135012670153392192) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 9298167906335885885470) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 1826872) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 91270471270436) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999399) (lf 7600833261072361553944) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513093) (lf 9150666019036560490540) (lf 15906513093) (lf 15906513093)) (node (lf 7449960491) (lf 738678309214519308) (lf 7449960491) (lf 7449960491)) (node (lf 3522881) (lf 129753781469226) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 134153036497012) (lf 1335431)) (node (lf 1044931881915941000) (lf 9150404799263056248856) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465358) (lf 136352327729216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 96766418944012) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885787659) (lf 3473791) (lf 134156391448686) (lf 2885787659)) (node (lf 7852040213) (lf 12885426204) (lf 7852040213) (lf 7852040213)) (node (lf 974919) (lf 8265096213702441074752) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 90169885884436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 12214255651) (lf 3691175955) (lf 3691175955)) (node (lf 12953559213) (lf 7600833264370896437278) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 1062972117538930708) (lf 1040479) (lf 1040479)) (node (lf 16980599027) (lf 11812470840) (lf 16980599027) (lf 16980599027))) (node (node (lf 123705863954585) (lf 1144037461594194016) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 8264961092519480180776) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 7674512142180183867400) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 1062939679261130788) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 936846584397103154) (lf 4630683653)) (node (lf 97318390292645) (lf 9298059816646293913624) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 8781587004781436207116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11610988683) (lf 1135014318682636312) (lf 11610988683) (lf 11610988683)) (node (lf 1107989974220161190) (lf 1144014369366392860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 9371873840927309676616) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 9002812830075578630164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573011789929414664) (lf 16644333688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117023) (lf 7822239229252087496734) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709957996704) (lf 1728672) (lf 123709957996704) (lf 123709957996704)) (node (lf 139105067245757) (lf 12617777208) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 954846689523630104) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 9298275998224501112872) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 738665109437841416) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 96768163774502) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 15570108472) (lf 9597689991)) (node (lf 130303739076749) (lf 9372026936926361485336) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 9298023804341949300790) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 93468018163726) (lf 1974385) (lf 1974385))) (node (node (lf 149534520999944) (lf 131954482479132) (lf 149534520999944) (lf 149534520999944)) (node (lf 4362543129) (lf 954876376337989660) (lf 4362543129) (lf 4362543129)) (node (lf 1007643) (lf 9150593983432754987092) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 130851816718356) (lf 8523800691) (lf 8523800691))) (node (node (lf 1946378251) (lf 1144014371850010678) (lf 1946378251) (lf 1946378251)) (node (lf 106115557105825) (lf 9150485867354883948574) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990851) (lf 14161510576) (lf 1990851) (lf 1990851)) (node (lf 140204578889967) (lf 13959954512) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127005875314855) (lf 9371657641756916432920) (lf 127005875314855) (lf 127005875314855)) (node (lf 1925323) (lf 9150404810258172526636) (lf 1925323) (lf 1925323)) (node (lf 136905372803241) (lf 12617580552) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522869) (lf 1062946280492073002) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4899282953) (lf 3449251) (lf 1071986466303623276) (lf 4899282953)) (node (lf 131954281685160) (lf 1144001175226662940) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632852) (lf 9371954895824997842998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 765699907515662356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704458261) (lf 954870333990141982) (lf 5704458261) (lf 5704458261)) (node (lf 16845873331) (lf 1144046255204073500) (lf 16845873331) (lf 16845873331)) (node (lf 9224371956932425629850) (lf 74772361183240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164280) (lf 801732003874881574) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 954873085252239432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940565910645915652) (lf 9372026940224896368670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 15571083368) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 93469494558756) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 9297933715856727310360) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513037) (lf 9372062976718496792620) (lf 15906513037) (lf 15906513037)) (node (lf 15906726059) (lf 103364831576076) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 103366039830578) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1044949474571255888) (lf 1597579)) (node (lf 10994736873683535806474) (lf 7600923333064909127704) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967751) (lf 123158724870216) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 1044931879969292300) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 107215269134371) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 15033171996) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 9371900858127027437632) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 8707628896098669903892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671562903) (lf 12885426211) (lf 10671562903) (lf 10671562903)) (node (lf 138551351550124) (lf 9371720695450234617886) (lf 138551351550124) (lf 138551351550124)) (node (lf 2089183) (lf 122606553661476) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 129754184548460) (lf 17114816747) (lf 17114816747))) (node (node (lf 123156108132504) (lf 1144046257687216240) (lf 123156108132504) (lf 123156108132504)) (node (lf 1646665) (lf 8855301938875533361192) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 765699906710355976) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 936852087592583204) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3228003) (lf 12617924658) (lf 11074084997)) (node (lf 103915460059301) (lf 9150512885654113337368) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192783) (lf 136354475212896) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 134149814779916) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301854223) (lf 1335324) (lf 5301854223) (lf 5301854223)) (node (lf 9076653868811560468630) (lf 1008911876090232860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 9371900862525073948744) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028053) (lf 1062930883168108564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520954929301) (lf 16913031292) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551833759) (lf 9371765731446508404766) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 116009483042852) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 129753110380600) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 1143997876691763224) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455598217) (lf 109962706092076) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 747672308692598792) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 103365233541158) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3342703) (lf 12752224318) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 756691601501437980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 8265042165009354391606) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 1044913185855307790) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 774708756708950046) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 1144027563506122780) (lf 8120639513) (lf 8120639513)) (node (lf 1810635) (lf 9298276022413756923988) (lf 1810635) (lf 1810635)) (node (lf 17114800375) (lf 96768030408740) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269907) (lf 927847081589604387) (lf 1269907) (lf 1269907)) (node (lf 106115489988768) (lf 9298086841542593069086) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315726437) (lf 134154580000884) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443547838) (lf 15839002732) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1035920284480454790) (lf 8264898033328603856920) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772246155) (lf 9298059827641410191404) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063144) (lf 130851011411976) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277113) (lf 103365501976618) (lf 3277113) (lf 3277113)))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 127556100358206) (lf 110511187370119)) (node (lf 16308953267) (lf 900812289282998300) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 7822320312737077985344) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 103364831641620) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108257235077) (lf 1134996726899245086) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819259547) (lf 92369580261406) (lf 12819259547) (lf 12819259547)) (node (lf 6510321693) (lf 1004392886252634124) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554793) (lf 1062940782262845478) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014166282395) (lf 1144024264971190307) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 9150359772062875484200) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 16376389748) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 1044931881579905060) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611341) (lf 113261912113206) (lf 15906611341) (lf 15906611341)) (node (lf 16846250155) (lf 10738565132) (lf 16846250155) (lf 16846250155)) (node (lf 3408201) (lf 12617908280) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p39484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe54258408f811e002404852398a161d0a8e8c5cb23a1456e2c9857322b548de2488528a46b169c383523381ea476623191d8a46315d4366522f8c7a19042ad52298a2e48a2916c8911059478628b91e0a4571b4438352298a5220b444891e18f52223c8f051fd8a2e47f28f1c50523c5481e28d9206a44f20dc3d28166a3cf12e423191e6a44b42ac911c349244320d490fc8370fd9484627d9210a43b1754383521b905a4866448888e82cb033c0b252178e36485628886210e89484e28b86db064a1d3a908c0f723d5483e07d91eca41b145c36d83290e9d482e19c812b2161478e19391e2a3df47bc3d25209897e14a2903c5070a6948163a79203911e2244900c7e5069147fe193851923fb13f48db91e9110a123c443882f0a5147ee36d832523d147e628d91c2a3ef0e441e5480f901e1cba8fac887110947ce444881708ed47c640d91ef906e222c397481790ee205a8f6c50323d7118c25984770b7a42aa8f4c5170e1a46dc3a78885110e224a8f3c4770272479640a88870f25478e28b870d236e221444387ab112647860b9849b0e9d477e39086df23bb147c198875ea3b7205444387aaa3b311dc40b88770f42059a8ebc195023e05228eac5930eb9474e3978529101f203c44251d18dbe147c2df855b0e3e18f43ae51cf824605228e6c4670d8217ec2ad51cb8d321cba8e4c6b70d7a156a8e3c8370f61471686c81668f3f221c3cf51c38a1614d28e0c6f9237f20d441b887aa37b0c8c31491bb86921ea444887e4a373048c37582b8a36f1c3439751b582a618a48d9c16723631ea48d7c8910f3946b608f90b0a3570f7c27b41bb807206ea8d4c50d06f2120a8d3c2e5098a04ea8d2c09f222516862d185a10961468e2fe864ca3431c848cfc6eb0ebd21be0d885a310dd46762aa854900b6077a8cdc87b0f3320dc3cc5199813e02ea8cbc58108fe1b3a8cac5730bbd464e2ba85dea32315dc87685e2a2eb0a8c2c89174a2ab16648aa518f8b3e1932205c59f0bfa102c0f1518d81ea27a28c5c4af0295462633b85730b32080c2ef51878b021b1a8c2c5f104c5460e2f7821ea30316641018856a2ff017c258517d8b26193210fc099043d45ee1a08647019545e62838484a2ef1b8c2ed8704a2eb06a40f381cea2e70294115437786c60dda8b8c7cb0f6945be05d800901891fe641587f8a2db1f043da43eb87d60ffc27b516b8e760c7a8b4c0e722cf010c080516587f613da8b1c3950049458604b80b4a2bf15d42f0515d809611fc084515b8cd21782437c06703c121264378848a2b317c4317515782c2057c012515580c2078a8a9c5110e8545464488870a29f1f3c3b5910aa29b154432647678ece001a8a5c061045615240f147698ed2001a8a4c1890189451e43788528adb0d8c2b6847106ed42760d7909c87f30fe41f384f6a28b04ec3bac7750f351d2629e884f10fe20ea3a0c74109c21d228a1c0630961450603384b0a27f164c2f0513d8b26177a89dc1af008a094c0e151118bda06b4888485780c2077a3b8c77110ad1f0643f87c0a223025c8888220a27306bc026858503911f16427860e8ed71dac3e248438a7a1dc4421513786ce018c215859d073908762f6821c8beb17cc2fa84f6a26b156c01281d90ab600943769133825a0af2898c39b004944be0d785830d22072c0068282a25b1a44363512b8f861f3644087cca23f07ec0d79129038e14fc2a0911ea253002400581df0a9208aa893c5f7045544965de826d16f9448e3e5877ca2430d94026858507091f2e43f87caa23f077c205c0130455101620584df080944761ec84068f0320ac3c0511b90de1fda88cc1af009a16140e3511790a61ee643787b8907f1dac41f853ca22b0294889c5fd04554446307910f8f9621fc427510d8e72093c317510b835a01540e851098f0a033644887a88197032c00980cca20f1a443655103a206424a882c0530b1a07425bfcb7f0b5e2f72881d0950cb2425a880c215041e15e42ee50ff815213da87ec6910aea1b1287dc6d30df643e61a6880390ea21dc3f445e790ce200a2f2c5e70a7e179287bc51b21eb119c25850f38a3614d2878c51b089e0f5421750d38a3a434a877c09f047602ea876c3b5096143ae2fe864ea1d31d6c32845ff8bfe08aa873c5fb0c95439618990e38e4a1c8c2ad50e1a176064c86fc15b004917ee2fd85f909ed43761ed84f70bf210d22dec82f0b77221c40a45398b7a14e42dd50db82ca205c43b87a0a1b31e7c407c887105d1dce3b9880ea1a3146c22990d109be14c286bc3391805125624d84950e9d435628e839107aa113421750d3872210ca868c3910a36114c21750cf8e421d82866c51b08b2142429850cb8e361d1a864c3d50801194e6de8dc503de3722328c6530a921942863c13b218b1ea44488790a1871d3c860c7b1106e226285fc4b10dda156a186c60109ed0c2e18684f5061542f62c585ef0c7542ee0928159032542e632380c8a16f15d42ee50b585b20d22859c6170c4e156a314c51902a642b230cc6190c52156a858c15d031942be26282d30df142b619190a6a0e3197432d9070a157144c25984fb0a5142a685482d7058a3152854ca270582285a853c11902e54296289844b097e14b2851c4bf0a49428604e80a109ed427e2aa8541213b01240e5509b81ce0a0a84cc1a90375) (ReplayFast.packedGroup 6 0x122623384888907119c241448788ce121a217c51d085d14de28d8536873b0d9c1ce422b836608aa218c51d086110b628e842c8867147421944358a3a10d23b2c51f0ec91d7628f875c8ec3147c3b04283836a0a0a84dc1b521354da6091814c832314840c8418b8a42062a858c52121610636290818c831f14840c7475f8a3e1d7a3b1c51f0ec54b2619c92c8a6cf1c5496c52b3866a4aca8c0c1b12301447e11b911ea177148485d5365823a051a9b1c37d080549de381870925ba1b7493b41938a42064a9b0c39309614d7e0b884d50829428e08a84bf0a2604ec93190a2a6bb0f542035145a28a20e29adc5d50e014d6601d8086a67313f438686d326710dfe23386c306fd475637491d4a6af1c548cf53558a3a0e442585353852a0a5c7c75351877612c29a7c33902560ae26afc4711abd47ce35991f2a69b146c28484590a654b6e28982cf25b5451e30787f7a28e1fda9a3c6b3268d218e0a9925c9003218c40051f388c614148f9481b9036222a93cc51b24f14d2e2bc85e0a693048c0a551f38e5e03ec8f952098a264822957c4c50a0a4aba9a3c505261d4d1608f92888a53144c2945339897a4ce215bc2b70e5d4d0e09d919b0df54d061ea8509089e100299fc19724154cf628d819723594cee369870d0a0a1aa499cc8850e5d4cde43986f4a66b14640888172a3c306bc8f0515181d64922404d15110114cce3f2834a8e331c6438b855aa66321dc400532d8c3a4cb23cac79510ee1fa41a4532fa63a0d123cdc79b075a1fc440347a78fe21e9a996c6130ab54a76285929c911f224428b888f0e9d4cae8df86faa6531e849308134a3b3140c25a91d8a45348a42489327891e430a992c6e30e0d437e0ac90dea6471b5437d519f8a420cfc8cf447588c611d2990c0f325da0d3a29ac51b033a14d298fc0f523cd4c763cf87e697b716b42d88bdaa63716bc815531987120ec2431c87710c54c5e9558beca62b4aac5dd531385920d32988c7070b2e12c2987c0fb23b14c3636f8702a61703ec0b35309851e059a3b6c00710561db2934c4ff02a61464934530786160584889c1b322254c160888138a6071b0c2ad448588ce1212980c16125ff0f6427b52fd81d6059a853c5190652429a955c51f25554bee0fc8dba903720dc40d478f8fe21e3a97cc13524c21e2297bc89110114bd65de8b7d05aa09bc80552f3807602ea978c50b224f146c0cb8534827b06cc8934135827a124409a521f8e02487c8e852ef89ae13240b352ed82724bae93087e8a5af119c96b52e988c612dc07d86ad0a0611da923c467248d46a623391a8a5cf011c05d52e58fde0d3a971c513251a488485a486590ce2192970c4af0e054b7e28886210e7d4b7637085bf0e014b6e08a92648903144439f437f86fe120296cc51f0dbe1d7a88ac6eb222a493296bc6bf09094a4625c92908ca73eec0fc8652a5ab14443a24835906a20dc3f6834ea5a703d40b3525b8a32496a442c6f9056f0adc44252d18a0a03cc93a923d02714456390833b02ba445496450c38a2e430a95dc4c525754b3e262850508c603d43538477259b4a9c37c52058a2e4812965c70d258d4abe23180f5255d4b26290812b02ba064a963c6a923a54b162d583b0a5870f5427b52c189e6102295fc6bb0ab54af625e90ab0d5a4702945c51309fa1c34945472b8a021caa95dc13923361be295cc0fb0a061ab48ec51a1865a146c8d042b7910e21ca15ac2b5095e0ada95bc7a5106e222a395c70d0da6118c25b86a70e554ad6354872ea4ff49fc37a50c3a18605ca959c6eb252f147c94b52b189c2138c18752af8d4e11da956c5ab0cc9482e290920aa5570cec8d052a98a0a13143539232902b108c065472b88ee205440d8887106e21cc449888b0dea1d3432c872aa54f16ec43952a58da647a28e9c513097a13f48e947d991221f62951c8730df1207e448881f09394a8637286e90ab54a7e26b920ca53b146c22f85308fdf1fc43f7529b912e2036433880ca53303d435391e6a52f1c543af529580ea04ea949c4ab07914a4607a8138a4bb1464194925ca51f1aa437c528d897a13fc294528b8e9e486c2945115a22a0c42944c521067a42c2943c4c10b561bea292c4bb088a1492942c46b09ed4a0e2cc85e0a5034284012527f892e0ec293ec6e30e0549ee386920ca4f3142422e8530a4ef172c937855aa4af0c6492b527581e6059a939c499026d49c603a8136a4df184c38c873ea3c315e40e251af82ce46bc8f0526b8a4249aa92ec70d24ba429a936c4bb088e149a935c32f216112162878484a46f22444479212a41313fc90447a98fca1fb444888370f5220d491b8172a2f3119c8bc5269a412044441c81730f671fc43d952679e6e3d2c1498ee48fb721dc3ed526589fe12fc904813924c720c4930c8770f29497e37086dd0ab54976860920ca4b746ec0b952598e1a480a92bc71b0e85495624e87911122207a929c7e50fda224441b87a9106a05cc2658528a4070c949019212a447145c27f9222a45b48b43d452518846193a927c71f0e3a156a90fc46b0e3a1a5a3d8c7b1243e0d2a926c51f0e420cf43b2524b88ce1434242524988ce1212923c379090149162b9862ea487119c2405241906e20d2911c4bf244614a291fc167247b1e7c3c9523b82a604448d98172a18b431409c40918252)) (q (ReplayFast.packedGroup 6 0x1f6e3ee87db238e4a7e44a929ea8f701140e554798da61be2a3bc5c90ba6156aa3ac57b28e717c42ad5471904e1fe41b9546f8e420c3aa36c5db0e0d51ae05f817097cf071c00481de93e351ac4f884bf17cd51ae25c84b313e5428e03990a2a8d31fec3df501da03a11c475854678c92191c2ad545f8eba1d7c318832128be1062853c153214d51960a98172a8c70e74258546181f63b2aa2fc8110f6605d2a0ed41d02e151762ba90b728b7152c363545987b21022a2bc321216151569208528a8a71a3c36354518242022a93bc50f0d7e49daa27c09b0175513616386f8a8970e442165449a166511e38c873ea88b01f40908146a88720bc9c8c79f23ea4e42a20c2911f5150fe0a98166a87b4904295543b80fa04840a55439a86650de2578148a86b13cc20354338bae1c1aa18c5d70e114e769ce8476a7eb01840f150c987124fd23e2c451219114f629e87c4a85f1b7c383542d8e2a50ae36f875c8d2f09fc34b5429895a052aa13c6db272950962e8855aa4ff4cc441d927ea84712bc0a65421901a20caa0fc11f0299507624c8414a83718d4a0cc419082e126426a8170a82f486497b870d0c6a1d3424b8418a82b016c108541386d61a6492153d58a1e188422d91a906f24f52a08c11505a64a42a07c379251950362c9864ea59b4b3423b476f8a2e045436d876f11321d32a05c41325361d32a04d26d042d501e08880bf026e501693093a2a80712bc0c65401871202fc9ff93a2a3cb479423b53ffa6620ec2939d33107590ece1d983b108e249ca9fec50101ee1acc23b53fb893204ea9fcc4f108114fde05e8192a7b71b4c9ed53f5817e44329f9c33d27d94fc604493ef802a04029f6c7210ebd4fae34c8702a7d31d7c3ae83210c6205dc20b93e7901a1eba9f2c71909ed4f8e386874ca7c30b7c09c93df89361be29eed3d907914f6e31a874ca7b312ac38353d7808200ec20252e781364b9a9eac401080a0f649e9c04301754f4697486ad25994f3e269874ca79b135c3a753cb819a486494fd29f214d4f2616f86ad01ee4aea9e3c3db0c7e10b29e2c4c505be4cea9e1c5e90abe16dc9e0c60f107a211a9dfc70d277b1b4c3a653bb861213da8cdd3ab23364c8a9dcc15d03254ede00d8100a76b4bdc20c53b3814a444a9d1c7ad10164432906c329274648329d8c4990759198e3028662a75f1b4c3a751518d324542991c2d326454eb61ec8402a7570454169813aa7530e2420a527f8d4e16ac93f53a78af618ba9d2c3d709ed452e096914aa74722648e38176a7434e8440950db8a0a03d486d92aea74303340b8539f88ea4e762dd882f0a514e6e05e8416a73311d42dd882f0a4d1dce3b98868a58b0e249625397824a00929cac70d0e9d4e4e0ae818aa7234bbc397538f8bb64dce9b983c8a71b2224397538b8b4e1c129c4c6310d9f0f5421646c98d9e150c36452a389721a9c280847723ce16ec24d92a2a70f135420a53858a4e16f423b5383824a03a29c0c5fb0c9d4dfe3b68826a6fb1bac3af537b898a03d495791e5a3ca04da899c1d522654de602693778b0a072a9bac79f10e94dce2558704a6bf0f8c27b53218c6a104a987c5db07994a361c883c4a1470b3c851526d807a01042415265825a494e02e84b0a4770e04921523381d6121a8f5c5070a6147360248486a297049c01251298d724732886c51526bd441616b9320a1c3140c98750dd8a264992448c51324a5221e28c923a9103140c91947a98a261ea243fc52121c121de27d91ea90eb141493a486d84664442433c51d21b9217e289926c837715c40dd485d8a0a46da42cc51325190246290809090a306cc8a5421f8356087a426c56906ed102e0d9840a908317cc886483783e2441210ec1ad04391fc60d9912882eb14640ba41cd83560732296c5130a5907460d581d0839f06ac0e7421b835a086a110c1ad0441088e0d6822286e70d8c1b9437586c60dd21b8c36306e1105628a841488ef118c23b447388c611ca295c5130a551d3e28b874e82f314640bc41718a3205c20bbc51902ed1d4628b87508e9b145c3a647558a2e1d5220dc5150835106628a84188827145420944178a2a105a3ebc7f10fad1dbe41b876e8f1b20dc3c647a5906e1e92402c8371009209644088248ed322043b447f591021fd23dbc8810f6d20f644088508f17219c3c5468b90ee1a2a410c877104120ee43b88749047221c41147d3910e1f4a26cc89109b11f8e3f1885e90571f8c42647fb8fc61fea3bcc82b0ef11f7e42e87de8a7b21fc29e476790fe1d9a414c87f10b11a2e436868a8a7b20ec29e4827908214f2412c83d0a79136641384d8904720a426c449d90461272410c82109391dbe412849c800f1dbc00353718b1a074e0d581d28a4b144c292536f823205ce28c81728a4f144c29352478a1a491a9b6c11f03191d4e28b8752a15f1b5485750ad8a3242b21bfc50f06fd475628f91d4a35b14848d651c38a3e470a2b6c0370ad945560d89154a30706b48c15173836645ca42bc1b110ad46960d991a4a20f160c883536b8b3e43aa2ffc1b30bfd433e28f90ce839706bc0e541c9835e07221c2c36507091a5e235869681d311b407441c5835e07120e3c1af038d070e0d781c283c306c40f041e38362078a299c51b0a6514c628d853083bf06c40ef41dd836207720edc1b103b5) (q (ReplayFast.packedGroup 6 0xe24a0351f1a3e211daa70ce23045e3f62a6fc7b90efd53767be8fd3045e3862a6dc23120255366071812ea9af0124a6ac5830395532625e94c8a9a704448629334a9a31b6c50b540780ea501aa67c4c90a5153363a994cba436149aa64c4b7098a29121dcc3b90961531e2cb85950961531627d8476946312cc25c84b51461335e52484bf19ad530e83e903f051a3ea2a60c57f04ae072aa5fc115027152f66378b690652338a40dc81b236d52de1948c00a94f1b4c36a8a1aa94b131441d92610df6126c09c54a3861e17fc185549d801608aaa4dc111167551f6122813ca87f132c26490c2a793089c2ad53a188ba14ca98bc6ad0d52292a8edc3a71ea54636225852aa19313fca1f4bf986460464448834893df13fc4f7885897eb02149b446618cc22f0a5f9c2c525a12fc607990dc97d71dc43074be98f9608825eac0f32935198633089e8908718843e24661977a210c546866124f2066458c81650d322f545f88be58a16495a5eac1650d32054c5f28bef24fa4c345ea925d17e52f3e371921c9087210c5de8bd3179d2f8e039813497a71c6c5e9410b8a2218842004105821600340824be188ee20743eb829a97bf01ac10b4bd9863252d25e9c31924292f463108686979f19845e349f18d324b7a421ca8d13e2210a58ec6a70df127c64f88bca93f317541e249f193e252aa421ca8d177a210c4f989f923be27d4589d0ab105e16ec974484393e2210c58992ab17f12c4e5e7931690872a344f8866110862ef24f6c59903c5210e4218be9179e2fd44f68bd890872c4c42180f50a0642ac41785bb08ee1a645e78b1d17b12f3ea5390aa963b4b6ca188b7c9627477c5f949f78a0642ac4f7c82f0f3e50fa4f6c11505a603d495190dd17d519863308bc291bf09fc36646bd80160222330cbbd17a62a3446f89e913ee066435e866116221b4c08893c88cc319844e189f524fa1a640a990e1096a43344f648198c6a38f2330c50b0a0603d425c89ef163614c4371870724fa10dc2d3869908ee2064432871b06321d1430286610c6a113c58b49f78d7a4acc0cc89f9163e27be0b2850b290d237e4f48bbd151a2f4c35e819901ea12e446f851713de2c743958b1b0dc6529438387ff0b4e14248668531162a10dc227807526322c5a4f7c11113de1b4c9e449ef82a612e435e81650d3249f49a38bf482cb04440a984b901ea140c8f284771026207406687a702ca05c2470c20304e5237e5de88df23422c7a46fcbbd022212e407a88df17ca2fe437583350ec618c48668bdf089201d42d581370f2e219433248df897203d45f18bbc8d7b27bc4f481990d7a237c58980f50a16140c08a949d24ad237e25c80f5179e03d42818329110d1af625c80f50a16140c0cc89f711be23845898b1f0d7a2c6c16986d5290e4b3235ec50b0d7927de4fb8153097203d45e780f50a0648fca0849f7822212e407a850b0a0627dc8668bdd00ea521c8f249f78222054c25c80f50a062f849b3918d06421a640b991db08ed27be0cc8bd113d6270c0a989f724ba27e486689ed13de477c4fa49ef8892146408c8463096e1a9c36a85ab0dea21c406692f7103e05c48648387017a43c44f750dba3ea1cba5e8c0f503322f4486d8b1d29462c4a86dcbcb17cb04440a990db255e4dec06793a097a306645f284b908c62f4458e8b130e1a14248668531162a113c58b863507121dba5e8c4b901ea054c0888bcf24ba429c3d690cd24c251f25e7c509219a14c45e78437089e01d4a5b8bd097cb12e407a819917c72f9458d8509219a14c45ee8437089e01d4a5b8be297cb477c58f8be18a1243342988be1086e113c03a8be5296f0e24a034bd397a62f0aa56c0f305be4372a54c0f326bf0b1486e4bd393d22f4c5e246338eda18ca688c0af29592f4e54680f513e2140c855882f0b7611dc34c879f177a52dca548bd306661484225816702a21c6c18c830f04fa144408287471a224d7c76254bb808a02ea5e9ca8d17a62f1407a8503215620bc3cf85bb25d250fc58d54b797a652a44f88a8d033e52dc4f454b9814a0092a5bcbbd178a52dc5dd82d3179152de855883124c203d418c8503105e16ec23b86990272043438d815d065e0c440c991730bee1d02428c0a510a152d61968358a31b4d9c1a9871522a52f4e5de94a9151a27c45e9819f231a42ac5e2518d8a0620bc2dd918d0d3252be07d8476a31b04ac3718333057a1c241998319259246041ac4bd38a0646344f98bd301ea0454a57949d8d325272a59c5730e11463628190ab105e16eca58918d08ed52c634c94af8a22495a421d1df17d9001e421806d000d2fa65f58bd317d203d4a5154ad800e1fec1b954a9978627a44f88a8d29522f12a55c70d23e552a65e59209294f20bc2dd93fca94b16ec9fe8b1c8c6718cc41354a385a64a8aa50c0f50a06054c8e2d1c52411527e9f38418a93b0b148f3549b858a04e2a4cc09f0455525e9e5882ca92b1144218535980b64d62a49c6770e1152461b484f6a91f09b41ac548d90721e3c06d548b89f6149aa44c645085948b691690aaa90f1a6492b50c1a1821d4a35ec7150dbe4d9c3ae8353261a1c1c3a286bd0d6e164ca39548587aa1022a41c593249d466e03a85ab233552063af8763261a1c1c38f871d28ff164c2ba855aa8fb04dc03a8bde8c0318043eec0a90455) (ReplayFast.packedGroup 6 0x4c644008666abd7115494655e98a0e120aaf3c47f070950962e39424910312e444054818b2617e42ad47338dbe5202396c72d09921ccaaf2c51d0a422c44af1c0bf178133d6aea8cf4927b24f449f855a97cf16640fd857917cd57860da81b3062551f604f947c906f06ac41b55df80b6021aab7c0452add57762bc95db808a071aaecc8352155575e6a6822f1a0157562cc81dcaba7004c11555d1846a35e2ae6d16d039935062bc820b007e071a67cc2052b9933ce6798cf91a8135b6414884499f333e40fb8d6cab9f167c0f04d5d8786022a67acd3d19ea07dc6ae4d4b9aaa34f40f38d4a90db15a443655cd8b32016c0f053438bda0882683c1112685341631a8c2e9a07167c0ee4cf183ca341468181f503e6341cadd8cf0ab9717bc5f455c98c6a2a6aae3cb23017e303a6a1c5e90c1d33f620790bc99e733cc0fc81f31a8533ce67e81f519e5571601e808aab871664ad855c19a7a35540f381f303ca562c6a595bb19e956fe02d81deab7b016c0ed55bb80b656e62cc81deab6f139c26d94f8970f147428f8b930c6a2e1aadac4bb18fd56ce28d8521034556c60ef80190ab556be3869228ab5b076415d55ab80a65662ad4c20100b6569e2cf81deab4b147429080ca83a7014c0e955a38a3a147c32855a18bde0882acfc58b0b6d567602a9598ab3701540e855998b220742acbc61b0ab556562fe9594a91712cca4555958b3e1952ac9c82b0f91564628e851f2b1f195c328558d8b3e215a8b8d1710441562eac58d549f4f0a447d3558b9aba07d469e54d982825362ac4c02d2131561e0338061085d56162fb823d22e549462b59583222f445c307466b8be2167c3359250ab0700c484c55818a2213da81bc7fb0ef53e4e1c4843908293e260cd8148998712f425d8cc29d7b1a441414e939d263af47c9828b206d3ad614882871ef13a4e7498eb505223e22749c285050e3a4aabfce891de20a447a14ed39da63eb41489054aafb143c35f9242aaf7190c1cb842caaf314341ea84510c3e0e0420053e58a224f92abbc3c10aee01041c25565897610e429340a381ca028c0125535897654d2aacc4bb0a5950860309538a60f10fc31a93070e9a123c24b85272842104a983c897113220349208413091a149a7f4ce191efa08d48094fc18ba21c127b5c2dd058e0b7c4ed4dc1858a31ca6dccdc11f2a3dac0f68db89b833f040f381f31b813f066e681e91f813e8e432883297df3e8c5f7929700461b949598283260e0c6481f4fa383660c640da830a9c1f0e7c2ee4dbd9c1e07dc0f58dbc9c1f55646da4bef86321c547078bdb8a22189c3a24b7f96fa2f6c5bf8bee9eeb00f40464e2faaca3ea2707c319252e1c543b09577254138167178f751c1e08c47024f7584663dd2717ce2f1f4608bc7f455778be217f4a8f8744aaeb002400a8102aae719a48ca557182fa028c062556f8afe071a9c2c4b327094c1e13d831925624c1aab6c78f107155ae0ca818caad30b44aab530784f60c6438a87452ad655a411e9306aad709ec18c830aaad30c641ac5567889e14c2ab2ce33045e3faaab1c19b23f155862c181c4853b1ab414e4f75846a3dd2aafc04503854c1e18c87150ec24c1c187555da1424f4a86ccffd20160a241438285206a3ac4a6b8f848faf43640b4429da5d203ec40e87d70539556e1428ef0aab307c47b25557897a16b499585289dcf3ce41428ee6a073081c0e14f8b9f9e3fe41188f789d6f006c0844eb3a142547405d4e8d9d663adc7c582951d193ade14982911d6d3ace81c8eb3052e3e1aaaace15045e3de2aa9c57f03894fd6021810882db167c9fa416382c6132c0b654d18e96529ca685551897a14a230ec50f0c3a1b0c39f554f882e55362638526aa9703ac8d455498186551e0608024aa8b1a64923554380921222aa0c049009a120aa9fc54d0aa6193aa9ec547001e156408086c7249154ee2a0864eaa73078c374859f0ec954de1908631219d50fe08c86d5097a0ca4a1f9497a92e14a25e8c45b17a154b641d92612a5954d627e8526aa671ebc40687ad0a3202fc1c488212a63133420a4139898a04e28cdc4c5233554b6262952d215d54be2698412aa5b454409c55258a0e548c348909b2a4954ae34895298af61b1aa93c5072a43490ca909248aa4b1b1c2c08482aa47492492180e72a43012c080551f89c2138c18850c18652430485352558b42078a67dc515022a1b54262838900ea539c67d925487bb0f74012551d8086011c241551b8b56424224ec80d0939530602294c0aa33026c0645517897e14a28eec72123b9545641587beaa2713c4200418f82ba063a9b7c4ad079148b6916936eaa2342bc8df9208aa1f45b40e8550d8aa21b2a945c6db251505660ac812503194e7627d939caa1751a41b9538382b24e0aa84c32f031d541e28895058c5a1d12688c0b11a21540e08a8bf0aa03045486e54ff81e63b2aa7ec0fb1d1153ee34c92baa7a312dc9e854f98c461d1295cc4b7257153de0af8282a9370454a4d539782524e5a990c3892641431607a84b902a64312a7ac4b7098228baa79c11502222992a01d0f309c6138419b940329e30cdc3af54ef81e63a229d0c509274153b607a8e88a63f140c08a931ea9d7188c3a054e988be14daa73c4c500ea4eaaa72c06b078d538ea4f8178a18b0464862936ea80f)))) (q (q (ReplayFast.packedGroup 6 0x490ab9cc6a92899204640887b302e15cde91e9304ae6b143427b5733ade22afab98d20926ea20bab97c5490c5d5cb62aa862eae57385c1198fd0a18f04448638170a3e314048f8517f80c645fab94c05700492c7625b8b1cae4f12dcb92c6a72d795c8e2d589b2a63b0d2c98e81689e730d0479c57218222046450c571fa99e4ebab8ec4c702d15c6e05f8c2ea21344240ba571987021222b8bcf631eba1bcc7a157158fde0d2ab89c22506255c46975834eae1f02cc0b4570d8c161cb2b85c06101895c263d88172ae0f12ac3ae570584560c52b81c4bd2ddd5c0612f96ffa2721012b7ec49f09ed5bee1bc83ccadef1424b7b56f9817e58b297fd15725fd5bde2278532adeb0e04b0c5273a4e620c2b79c6c909e21384a2983810af61002b78c2d91e855bbe27e85288ee719943b98418addb4b9443e56eb8fde2072b74c443089228b2b73ca33087a28f2b2cc6a905b20d243f4883b27be5964265925aa7bf12449ef56e587565b128c3c483230e4922b71d2b702d10eae2d584c110760eac24b9286adbf12dc35696deadc31c3490256df82a64382b6ec4bd059a2fe2b6dc6452da95b3616e96cca1f30c9c87c56d9987a191461556539c4a372c0678e5ca1f31b4cb29849121f14d863769360adaf49b40a556d58dd60cec3b156d3824602140a556d18d521ab466c43db87b64a82b67c4530a615b362d686f6a1f343e437c56cb864e2832b64d0e309ed5b1e2d59322ad8b1fa41a756c38722114c1e3516386ce458aa09c78501b51bf63c280d8875720ec99886fd28260eaa884d10901b15b06917875cad7f1a64b0c51f181ee47c2b5ec6d5059a1be2b5dc5730bb95ae6193832318ed5ade1938c42ad6b1ba43b256b38d864922b58c32318055abe2a385590d8d5ab6022929ea8b714fca2d56ab8a8a155c36356a98a8a15342ef46ef8a9a155c3779648ad4f15142a685dca2ab083c8aa8216ac2315341b3855306d25842b52d5bf02994b3625b92ccad47026cb4f56a182460af2b4fc05701895a766a38d1b051635aab4dc04903911f6e3ed83290551341e0398d06ad330f0c2f25697809259e2b4ac09b0189076e0ed81dd00ca16826bdc1df00ca0ae25c3cb871af55a461948c02a8ef085ca3b9690ad2748649d75691842e083c2cc90b6ad1f039c187568d8a821544363568b817e1052b44c11125770b7c36992baad0b015c043537d866a4df279fd6851e7d5a1e2a886c4ad0b3a0c0998daaacbf0844b2f8216ad071bac3b156818d225982b3fc57b0afa1222b3ec6a92ccd59ee34c9384acf315fc0e55677844a0c4294fc58303911eb63d6929eaceb0e6421a56738e2a1d12b38c51d072243d2b37c331219d470635491c0a82b505410b51c18da64702b36c1b91f5159ae1358358a82b5054044566986620d62b33c4bd0a5220c441d926127c1599605f945ea89b1b54a26566380b6022ab30c5830d8d43fe28f872121fe0c42b2fc05b03c554362a0950cacbb1ab423b565ba4da051ab2cc34924b61f9c26b91f52569595e004800b0189595622991f6a1f70c9cb29849121f54cd61939655019a486499a565585ca4802b29c6d32ca30c9c1a6925b0fca135c4475335864e4ebc26b9334ac9f033490c817509ae4ebab26c4c505ca1bea683c4c51a0d592e35486ad193959261b3846909614d9607e9364ac8f3e0c81782311fb1388e71184711bd53f5680d82331fa9591608e80e8ac87554c0e285830e7d405e0da81b105754036806901708e23a9ab20c0570076022a466c8cd119e0092480c8c51186009237bc6f7091e1bf247fc8ff12020092b1fc6eb0dca0a0aad8c1b12b61570e0d895c2a4a308d4928556989fe525a9d5c6d52ad12f5608a8bd4a41b04649064b87970e2e329c2c4fb27093e9e14a8fa699af532466b5323898a4c8a345c4c527551196232868aa3c7054c8f1561f8a3e587aaf3c5812bcd58f63869212a6b308049ac55738b2655caab3c5092acd55ae08f956aa9b30164a6c5039807e40e2a7ac4c529e94ff625c93fc837706a40dd484d80662132b1dc6930aa2152c32786950ec91cae28b872aa73312cc27d9398a4d7047c93554038332500ab1cc50b0a6158de87b91eb084244dc2ce845f0c9d4a6628292989f13048c7c45635859a46f2b19c4b723e558c631a952f0ea127de07d89f6ac5f1c341939228ac5b1ec40ba43dd886610c41cc83dcac571494222962990662194333526b832a49aab13c6e90dca493c9178760ac4b10e41c48412884b109432756238da622148db562180ba0edc1ce51f3a68e135c8f9558182ba148438d9580ac3f11a41b386df0961587635686a91315586e25384f6a3e31acc8f856198a0e490ab0bc50921e558561b285570a8a1b1c9215613828212c274ace8d1d820a1474a56118c9a10d2b07c207038d5836499960b8c6a250ab04c36506ce0f22b03c74f2c0b126c0b9560384da175c10a56018022007c05d4303860613daaffcfd10462401aafec6992bf712d487055f98e361d12afbc51f08d20d9caf6c6eb2bd957d638d84f6abe71144085c36506d2042aaf8c36506d214443108408a9130da41b394889b7b36f46e48f7f03d23eea4fcc36506ce27e2aeec2092bb957be23483670dc657b609184b0a09304ac15e503d81f6140c8da4fa5a07a41241428fa482730b9409c48018876) (q (ReplayFast.packedGroup 6 0x1b742ad91c92f99616e322942cb0b3120c366408d80b607f40464e8f9d1e0a3c7cc58578b42518ac2ac34305b242a2c29c0f3110d559697b80cd2ac94a36226928cb0a33b6482e82911f69613e0728100b09b547405c8660b01f119c23586ccb01b065c08f9392af23176c042965490470cec3994493888e5e42208c4930822208a9e7c6eb0ec9105e20c8417092e4f3a3aac441283220b4c06980e883705dc0ba84990936135426b841b25361d52bc6c82d2f19612e390875cb0931f0c3fa8372b08f00a42af9845874e0dcac21c2432cf15efebdf8c8108923282c20c50f0d7e495ac1fc323023260f60a99708b0771b7ca195839906a46328f4c48f23d160de2fb9172aeeb03d4a695315897a5dd45e597030d524b1c418870d10762f34a269314aeeb2a34bba89e9306e054c27f84bd06321c6c5f78bcd0da614a4589882f10622f0c3cf883b2efe60e416e8b7d0b4e12f454684ff306e2fbc5e68529105a4bdc0669215178e16ac2258bbf283602141bc8bc107220f22c1cd77513d22a34c1b8bef179a12f427f8529106220ec3698b131786143ca4386f8aeeb5dd45465837a4d62c441968331177650fc5e6583589fe14a2c19c525177d60c619a982f8dd64fb2c16c6a723a535ee15a854b0dce35eac15c0f5110d5ffe19397fea02f048c3719016b0530b041a257ffa4320334bff578d82ee05d4248978ca8334bdc0669418aa9f1ebcaa7880d091a1062c07c52b0a5a131cc07582789fa14aac12c327304711049f3d387105a4f9a91dc6c1247560860da81b1056a2462a62c4b329895ece0af97b28d2f1b9c34b552d85a654b21d9c4c30765607e22186649d67119c759553d804254f293fc4b524fd4f8626293e0ac5f13f4b175533887a54ca5f9c11517e5479625c91e4b03b44a4923554d8976111c05f954cb0370f5c30158198d7e491ac0bc06b0bb60f22c0ac6910d99604e35f927cb0230c9c31a96048c93147c32457fb817e30b2a1ec11928794f9e05f84412ff614b426584c7091a05d49f3968ab01f1244408580d899614aa408c0bf1022105ab7ec6452df9602e1918c06b0135c5441c5807adde12ec5ee5805840609daaa6c3892a99600e2e58704b00311049c357ff82ea05dc26b8494aab3111caac57fd85aa0d3abfdc4410a564e1c416510d888202fc25d885f071220b4aa692f722195fe62208cd297f30b045fc57f7a4b60d2426b90dba1b61f9a447c88f0fc9581606692190ea21d4c26b9604a99f160c3664891864e1f943f6889124324904a678494afeb1c34bf9c2c124055fc6359970cafdf034429557ed905a14aaa82c71b2a095faea128216afd315e484e45c58b8a1c1a931d263026d5f9e2bd86ccae335354b8c81caafcb09f415c57e38e461c94a1290e30dc21c12bf0c60b2fbf1c3439857dd8e161cbabedc699236d5f66236846b050558c63a984972c615f5e92096eeafab01ac9c75789872e10bab3ac3d52ce95dc6bc4977119055e262229788afa701ccbe950a38896428aa1ec6db218549ee27e927b089650f444c57d3859e04ea413c69f0d5e209abe8c7250c7e5bf2be7c019003e0d9c062842eaf9b172c3845387a5ee033405f817702ea12649c356fd8a3a0f5422896fd0d9d597625e965caf970b7c1638a0eae3f12f4b8f434d859a0c8c1a657c987b202aabe3c44b186952462349490af8b051410a57c3889614b2be0c44118f95efe223844b19055ef6204840507aa1182bddcf771f6208cc70357b980fa4d22bdbc4fd236d5ed623586caaf6709f4b2257b180fe052abd7c3d508615eb63168746acbb13ecb2e57ab87aa5bf421a57a98c161cc2bd3c60b20f15e96035814aa6730b7c3549338af4717641e2549587aa5252b64c4670a3a0f54228957b2d914b0e28e92c2af43110405f941da5ee033426b84d328395e7e1c18482af3b09acb34541b817e506aa7dc0eb29f55e6e1b997998fea211aa0cc0bf28315e5e17395568cc718c433147e1907e1f82bcac6a70de95e4e1ea844d289519261ea864925095e4603a80daaa9b1ebc066880d105a553420a578f8a3a55ec9424cd1996e46a466856c9aaf25b229e3c45107aa55ec28e8391278e4a1430f837b0f894a162ad90e325095e362658526af171bac19a8762aacb02fca0e554f8f5e0334406882d2a9d4a9e35692e9254e1bda749c4391d2549ce21c92732ac95dc62229770ac5716acb155789887e31f2bc3c4a302424a02bc2c2c718a55e0e1cb84b0af0318d455d577f8df61bd414a8166aefb03d423b577b815a058abbcc00f00420402bbbc7150c3a589abbac11129595dce34c9478ac4f589c3af566789f603dc3569666aee310e4647576f85be0b744ee4f0984623c22bb6d44509060e0c012576ba40a5d36ba68348aed30c9c62450b7a3aa5aec85b873eaecf0b341728a14abcf012caf35765a94a1fa2bb1c2351e3d5d86222852caebf085410785cf03955c7e438971f10f51f8e3f187c8aebb0c9c1a4575ba8aa1fb2bacc04903855d5e6d88ef103d23c0abaac32718155d4e08c832302ed4bf697e9248ae3f4864920971eaea31b4c95e574f836a06c415f574d8fce1e7c977574b8d3245e2ba4c6bb0d2d5d1e07b8ae8ae8b03dc54e5743836a06cc1855741897a5bbc41886a92e7f20eca2656cd8d525b32b9ec82f0f3e4322b9dc57d0af6) (ReplayFast.packedGroup 6 0x176c1e5594786361d0aca2c19923f1650e21e93a8b2831b7c9f9593f8a1e13dab17c1532c5d64f695b885ca88f142c29886bf2afa1c0c38486e10aee0fbca235465819a5192c9dc85b0c7564e631698b2b26f0f0c38356e3adc646dac9ac083029555b6ab6852ab2675e9406d5931817a064cc97c321069564b634c97b6b25714fc2c998ccb25304740a4592788461942a8fc5832d360c2ca8f869122726162c92c5832d35648e0da81b1056961162b19844b2430574390833d0621626e2c885ef313514ee3e087cb221614ec10f591f894a12b424f94c7041a0eec2f0591d83a2564c2da50919bbe42441d39082ad6b077468196b4b237188cc595919867a4d9ab14d18d089658a2c8bc50d06f21002c8ad7d921361a5427b5913810a0532c88c6ad05be4b32c87d24708c1643600b801d0191642e2f68097016a64268918220b20b06d40d98314af0f08340a7572f82460af40a681492d8b016cae2568b823e062ab25c5150daa0464a26887125ee207c266968a82f354cc0bc40a7814e0322af6d5ed16f21acc5b355ed8d521ab45b455e39be6033c6d054db8a3e57b2929c12124a548d691a8ede9ee308cc7b852bb8a7e5cba91acf05045e37ca863d64b195a1acc64d4bc5823a5e1a297cbc50a5e27a45e096170336065c588844f0196578c93c82751cb9341e19381530e1a48145dfc49b24b514be2978bc48f2f16b41738d068a5f2a3495d8bbd218e2f24297811517761b8c5e0843708b22efc03a82d701e604d43cb85e7246a0ec2297c52f17831424298452f88ba14ba3c4c0eb02c514be8638bc92576585c22c8bbf00ea130c2978437177a2f1c13a844f17820e24a6d878901ba02c49c596c5100e1dd416b9294ad8b2f0c1c49319075a16a42d7836b06ee5864af487f929ae1ef40dd8f84a7170e2428a84c308c603d428191e5026e1a643c88797103e179c368938b2631536e261933124c20eb409b836b01d603d42418bc2a57704c4b0b83430cc247ac95d90c7179204c4b0b83430cc247ac21b8a8d03322c440a9844f00ea130c0888bc128d65004a99922b8b4e48aa863c1312c2e536c1a1866123d6431c95dc459177d431e098961729b60d0c33091eb03322c4428390c717764aec8d08bcca18f585c03a8a8d03322c440a984c505a6431caf1845723362f1aa6dd4db179a2a3495596c4a9b72a34a6d8bbd05ca1b4cc828bc3320f11748f5590581ea140c35692cca9b72ef4172907784ea402a839c5df20e31b8c258506da0da41c4834865920d541b683690730cbe41da7becf7d29b63f4ac81d25d18816406167904cb1ff41347d481e71f8d63f633891d0b1f7144485058f9a0fa1bcc83a535386a20d547a6504b9d764d4c82558f784124782c7ac3551e6d63ce196909a97df0cc45f75677804a455cb3b54e3871210f405f94e2a617140c98558f188865062c77c6df023e14840cb90f309ba138427184b1285644dc0c558ed832e14dac75c4ff236963a633791d0b1cf061406558e5805615841d3847106ea5e642dc58e3805a074c8b69098b1c3091c81c58df8ad608d4ac1550983325422c6ec6e30571636e09182b8af531414bd458d9a39e4da4c6bc03d02116356371832d31a7048c15c98d1a4fa4c942ba88deb19f14fc2cc98cd8d9a1c12c3cc19f06b50646c3c8190b19704240a558c9863a59aa8e2c0f32389631ebad834aa8ab123ca2a58c58d322172c61c70d317163069d2855ab17f113cbd758bd8db60c94bb558bb80ce077a8e8d1d10e3a50aa9e6d85f105922463f288910f52486424793cc80ff048403f814cb1730b2c90158b7a0f23ea4c5ac2311fd562ce38d831b0e894cce1939605266562c630f855aa4e712ec1c49272b15f02dc05c8024a8e30d8ca38514fa29e087ac56c6df0ec562ae1fe8488b15339fc7a582951e6d629e1d2837290df025c9a141e190de078403284b0b14b19dc8ca58a38782625ac50cc81087a3232c4fc0130016022ac4ec0130016021a3e8c65b1a851f263e487d1313707440028220a97f0b2ca5f5899823205dac4bc5770bc54a562619294b12b458c012807f078d624e19b8beeb123015ca8c588f817e506437e588d833643caa28c14928a2053a3edc6db0fb53ae675c8291051640ea75ccec3050a3ae2c45ce8905163cd2c44cfa91d960a2c81f58879bae0e9c83358858aea1bfc3635883802a006c064588182da167c065953f0ca2193c8cf8541249d61fe31a985eb0fb1e7c417852a99eb33d40ed556daada03628e5d1cb22f161ee19e815d27da433c25793b30325086e81b8372839f086c89581ceb0f305340a48057007a028ac3bc03f30eb15e40e4565b88da119c08452bf81fe596a30ec50f0c3a4afc39f58738abe16341d4865f0b6d61c62b19849106d61be3fa87c2b0db1104c13586ba5d203ec40e98698f4e058ac33c0570112618e00580c88763124424c83b0ad8b2eec26296c524c22f52b62cbbd2a730b94b625421aa7250840948192a577618c5e48bbd03362a344f493c51796495c088869901e64aeac31cbbd24fa2a3434c81530a12618c87958658f4e22348db5863833619844f49813179647be386850523de21d298acbc517924c54588488f8e1a0c9c0a997090696126c4475861897a14b2c2fd2f72432105ac15c50130555d2e075974ab0bb14348c357cd8dc2))) (q (ReplayFast.packedGroup 6 0x57419e93b90ec20c5432298832c7d3c3600c8023025e5922785c11505961e5494a4f05896a11da780c171105a12442934ef78dbe62b4a41875e9deb1b7c8e887069de744dc0c94e758a3e340c0ed84ed2855391e0a984b92ee9391625f8bd49bf712fc08a97d29be31434b644daf8a0a614a6d4c153268d369e2a585e29b3f03dcb2e4d9daaa655843a04d9b817e5064a094d878332482a6c0c15329c5211603a938a8f9b054c08892d08eef054ca694767833a481a2dcc4c12a650dc635c922e85e317d439f42ad8ae619a4317407b85de0bc41f540278eee3bc40138e771ea500ae099802b00f502662c680988447162c2db88450f8220da04cc5b72b26442a013c7771de2026403580271e9a367c119822d04463c746fd8f3d008a53547ad82ad213a150c89d81fb06e20a24797437181ce426c08082eb28465a82156c22d008a53547ad8f3d052a3a02111cd9f046608b40d698f71be506b61168f588133009c7a68d9f046608b478680991b423604aee8da8813308b46a098e11e39009e7a6836b1b3e08cc2f68777045a009c1cf83a7074602640d68edf1bde366c02180bb289e024cc4f8e4503ca367402a858d03a21f0c10dc7cd044506b602494d7043637cc0d68f1a8437535c02498e11b02369c0d6c0bb07ea006c92181088133009c1d38f4d0eee02647398d9131c239e204cc77701323bc2070d4370e0d026601383a71e9a18140708099035a0a5478b41ad8132638414a8da281333c8cc708dae804f3d346cf82330eee009c04c8edf227637ca04cc0271e9a367c7868233045a44ec0e198e1038a00246c0853f03be3b746f84051aff62cb2013c5691b3e08cc3bb822d03ca0144013802f006e02646ce858d035a37bc73980bb289e006c722910b0f861fd41b8846f021106b604c8d9d0b1a07942b48233045a081ca6a8da31b0e36bc88586f3331102660f28569046608b476f8da129aa07f47828f231dea3c5c379858d3312442a028cd9f04661ddc11685b90b1a014476f8df31dea01140fe94d51e2e3c8c14a828928f639e478a854301ce426c156814d020101462dc858d1b3e08cc3bb822d1e2201440fd8ef91be20114a6a8f01052a0a24a3d8e751dee150c073909b26d20402028c7771b3e08cc2dc8e470b1a3674028809903ca15a40d68def04360dcc1b187f30ff61d9c3bd80df00f604c409991671ce5391e7858ef10b1a08b40fd8df11de6391a785c58d045a3b7c6f98e491dea06bc022809b00c2535478b8f23052a0a24a3d8e791e2a151407380248b7307942b48d9f04661ddc11685b91e163b7c6f98f05008a361ca6a8f172e3a3c8a785c5b91e1607942b48d9f046608b47868f3f330d3c363bb8ef08b73079478685691b3e08cc3bb910b2f3607942b4822d0b724ddc76f8df3008a535478b86f31e454dde7788f3f83f63be46f886f3008a53547804d9d9e2236740fd8d9a9e2308041038eda9e1b15a4c244f0b9dba367c1198777045a361c78282071bde3914783c03b289d3c161168edf1be6392401f944e9b0f08b46cd8d811b0e3bce022944e83a71f04425877b03a616e4169807a9dbb0e9c01798709b3f1ddc76e8d9f1e1639de026822d26ed367e78287771dba39dc1048f0d03f63bcc2c68f3f0abe07943028d9f074e3c1c0708f112e3b1bcc2dc88470fea4a0a73bc7771dba08b4bac87771dba08b4ab08e771e21550e28695429cef39dc14a8f06a50700bcc224f598af251ea79fcf3f1e093d3e01f81c29e7f1ddc76e8f31845a40e277fc013017537e601d989f017537d610192828eef08c4789421b9dc608c478340e1845a5584a6b858329aa51ec0f28027009a00fc10d971d331a63dc0fd8df51e1e3a0c7a799831eb23cfc77f81ad012e0d8c2c6805300f61ddc3e0876703a6038414f912f1e6137d61198e771e163c347838ef3074e611c09980531bd31fec3bd807a843707941168de91be637f46fc8d8131ee07ec2b48dfb1be237d41d380530266086c03d4f4988e23d4a784cf091e9164762c6991cb31b36ac1198d9eac1f00fcb07598b8aa21b32cc4d5930b71661ebcd85b8b30b082438459839eb20e9c7a74539af3214e2cc0c39f011165fe0fe814eae3b3c7c1198f048f0f02fc0a980b301b21e143c395650f3e5c72cbec0b31c5565ee3f4933124c20ec61d89294a54703d49514bf185ae2fc2cbcd119090d54b608a952cac0b0c9cb0247af81661f5c29544178f66226c3d7880d017e18d420b54698dc651b21bac57106ea01c6a3481ba800f01c40035977a4a65712aa1c04d2a8553e618e94f8b2eb069c0d1811f2771431619182cb2189165e23384b1057a1c1c2cb85d710ad65ce9cb84b0b2e31bac15e417982321b6c1948178b2df0e2421e8418a79b4f34a45596d879e3e4a90fc6df243d353e00c801f019135266a98d4f05423522cb5c1532e120d2c24d87e50fce48643cf92ef0e9d65a627f80b32ad9659e2889938b2cb03d423a59638a1e119c35f957d07f21cfacb0c32724d1657e36f93ecb2bb04440a983272185656e282967d81e659f29ddc30727755df6281977cb2b30b949ef8138a71b205c26b938cb2af03cc16b995702c61e7c3f3834eb2af0354caac34f32a74bac09a487d90fa65463f7994f85ae0d3a994c0f32652058aca6c6bb0e36426c187594b815e1d9c3f98376b293) (q (ReplayFast.packedGroup 6 0x45e38684410a4666ec295882d24321d3431c86370c6a20bc8fa83610022008c00f8019022e240444e97df10ba65a42b3860f0d3e1d2208bc4b308c61c3429199bb0a5620b490c874d0c7218dc3a792f7106214541b09213113e25741c48f93103e0f4c153811702360cac9cc927306db03acbd2432b86da0dbc3b6937f104e119209dc8a5127604ec00c88bb003e66ac49499f71176004401181030032022400f832b128e24044a480751d290cae25f84410a4666ec293883124c220b428a80110046007c00c81151c8a233446584630712650440f86db11b904ee49d88bb097e24a4220852306ca0d9ccdf99a33376149c41892610276235c60280f3022a5f4c09b9817121904ee25f8929088224ec29188bb334604eccdd85271062498441785bb105a48640d391df068667dc1b484692b0205bc47e96310656236472299bc865718d425f83610022008c00f80190e1a4f8ccfc93070db21b5c480889d12920cac1e8977d0d5e1f8247ec4bf06ca263c46e895901ea5df408a92db0d3204dcbea890e917b30144d0921312d504ee45d99a3337e0da42349581097e24a4220852306ca00440118367003e0064cdd99f70a4e040c41688312432498447680f311ae236448081151bf622f42ed83c900d604ec16588c923be237431a86db27c523b649499412a7e583474248bb8a4624a40088023003e006406399bb33ee067c08188ed337e67ec45d88f701ea23f468686df33523c32cfdc0bf1ca123b625f84410a4e20b406680110046040c291819f00320224476811128d644340a988ca91db23b445d88f71b2301d46c859f98c6a1b6c3a659bf88b627e26c8c0f51b2123f648289290aa6153432599bf11f967de1b2801100460404cfac50d090567ce07a94beb3e34864b1e59ef905e1e7ccf6c0f302c5553e0ae95089e0313fc0a98441017e553ca0c8f00b3d7007c00c99aaad530d941b383c5078e0214b5459e98d4e066c7b159e791621a9c45b59e5931e1a9c4d259db93121a9c4ce57a38d4e25f2b05d60b1341117e1b2801106ce0064bd1845f33b509661b2801106d20d9c00f850908b2100c1e283c7080202ecb54820d04b2403acf1c48f0e9d3fbe353892a9c773ec471d822f1fdd678605f8e70b3bf08c46a659dd8a1a5852cedc087078d676622d8625322d675eaf494d72c314cde39791f5266d5e8e1b2836708be5e8acead2f732dd674e06481928faf02cc3eb59bdb346255274ac0f51b313a3ecd1894c9d1b3a547468289051a3a3ab04c0850bb6582247fc3650022008c00f801911ee55f447f59bbb37623442828503337966ee27e99bab3a307b47de5601832e585a422c84512b9363e03a8d8ea247448c9a155f1ac0257c2ce7c6b323f5673693c89a0b3970b5491259bb89fe13eccdd59c9823e587ace3c45f13f1671693c90cd12f5670e2858534a3b7476c7ae59bd86ca66f2ce0c99b12b204accda59bf8c6a3a12cdec9932afa261acddc3650022008c00f8019119a55f446c59b985c20d3acdbc3650022008c08095e8a60b48fc98259b58dc66692cd9c71b292147c625c91f0b3631b8cb2459af83425bc2cd6c45d02154a2e192928ab357032496454918a420574a4859a9aa7e5b527c4c011004604247c459a78a0e58527ccc19921e53a567468e95050e0a2c7cc59a58a365922c3bc20b30ed3c267848ee4b3471b8c290812b2c91668607591ceb33f12d49a344ed89da139c2584e2990ae0af2706cb77017e334a701ce031c1a08c4714599d840a0532ccdc2351ef51f3626282df0f995cdeb9b8162b333091cab059978a1e490aa3ac11128e966562fa9244a88748240799442b327160cc0a5991846e583abcac4b50b565e52c31c1090012618acc7c057313e0322cc6d98d13b201d45c2598d80e601dc4ff5989858e4132cc3c3652af9660e260933ab22310dcc76563bac760a0a4f6c20f13da085aa54c11529514f3621f86352799073e2c681ceb15b18c4c38c0bd317d480619296312401200e13a8e24869b1b54166928710060d3285bc715216d615e0799954b0a749949368086aa5f041476153bd871210ec31a952f2779611634c873e90f701d42d58449250e21e443d85e70f320ec2c00c0f30a066442bcdc0f32ee95e360f39004aeeb1b4c16c976aae3b1b8ca1956c98dce09fc15c56a584fa6372b3dc4432cf558c690c92f70c6a110cb1856a186860672b41c15324b5445618f91149e5702f49644ee79dce3caab3dc327083718d420b80bf083545b68b69588acbb0b94951559381ea1caaa4fc3890c6a02fca4f946a904354cc41084d128d5553616b80f7260949c62619270a9c70cfcb415405817e10f41c48111280a4a52a69c5093119520eaa094d4a8eb130ca00c07528014fc636a93f12ea5504e291852ea5a7140c96953f1823254ca98fd14130ad46c6165931e82e7054c86491b102e54dde36e8702a5a3129c25093a4861b0c3418a51d1840a56ea421c51110853c162808f049dfb1a4484d4edb9dfa07d476d515382465a927adc0bf2a9a6004bc64f598dc216fc38346858dc21b7434394750d091f76290832f02ba13dc3ee831085e3143c233957d0d7e4b5c384870306ca15dc0259779094e1b8436e984f0ab61c6417847178e2e454a79fc4472cf53cbe01e93f09e470c6478bc32d06b53c46257871530f6) (ReplayFast.packedGroup 6 0x22ac4b8894511921b5416992cf240e258a34fc0c92a1105e6494811711ca119435281830d3e05743d983430de20d940088557004615147a99207020621143628e891ec611c449f81791161202e84b882721051a7e47286a508bf12bc9f94183895e04340ae87b30332060c40593ed08be22dc45488b9294e0b3419296e088bf0d94172845f02f221144ac95e92c321b54a7d417985ca13141b280110046007c00c97f5120259740bc96bf1291117e008801912aa269434f8325133a117c0448cfb12f9202e0cc815d0f660d944558971128a232436a82d32532258caf494fb2c311a96472801f00321a9419e80c927711b5e17282cd11511a964728521022e1bc4377446591ca148408b86f1023e119401b933f0ddd00de01b892e88cb1b5c47242a7901622549de403791ca00dc93582a6871f1b5408a881e854f0e3c197815d022e1bc42ab8023003e0064232961d0e360c64153438f822e1bc41c78465882e10461b2801100460404b558486871f045c452841133d60e3a208c117097a0d84855883133d620ec85788c4871f2524a8888ce86c303d49ce403791ca24942328943006e105c23281170a421bc4494801f003222141b0882d2e06216446c4361a4321b4c29186f1097a148428a81a7241634d4377810d103e0d8446c94ad116d0d861c784bd0a2a0d840088023003e006427e870d2dde4efcb1e882f106218dc480889d115247d4208926110ba469c0aa81570d361a940034885823e66ac37744178a1e66ca01bc03729221c2ccd9893f125660b408b403789f211940ae81171252105c01b893f0e1a3fbc8e9403792ea22844c789a533ca211408f8036908b25d44c789a511ba597445c482788e23b5a40cd7a312ed063ecba818e8fc320b429344658fc21c84a4884f9022e12f429492ab08ca20c441d84170022008c00f801911922364462972711991196232892b0fc31c84286949088cb1c84a4884f9022e12f4294883124c220bc2dd841725561194a0892af12a9119619e815d003e00643f0846511551f86390949109f2045c25e8529106220ec20b86d7116e5c9445446d7867a057400f801908cb047cce9441786d211a4ac041798da6221442e4117822e239449d84651252105c0bc87e112ea1b7ccaf984b0dae66941908631338e04344648d8112b91f8649d91df02f2119446e811712520044011801f00321424c4680c7117266dc05f80f30206390a0bcc4650a1205e44948417017e006408b801f018e119493c874b1252154c2a6896b0c9618d4737417988ca24a4c468531336e10dc0bc88cf1162054c0889279219a2624a4f897682f31194c46892902f202fc4518019022e007c063874b08ca24a400885530a9a49e4866864b11ae232c044863500ea36320bcc01108ca623401199b7020614c421b8019022e007c0638929017e054c3a584651276154c2a69279219a192c3f088b5115e527c25a8179021a66d445447e1817e12e407a94071c8218d4ce244178fc224ec232851b082e57bc1a181171252007c00c88190cae1b5c06380bf088622e40088019104e11644c280891b1d209e0ce8e4c90334aacce647e18fc2119493c89328fc359ec49447b38a360da4234850b2be9105e20b891c8daf24ec2a9854d0dbe193cc25417582a605d220bc93b082e250c36b88c08e9f1404ce746d786ca154c2ab854d0a8a18a43d9889b2c7a24f4abe903d1255105e49d84650aa6153436f984b24f2193a08dc443082d045e08b892f023624ecb0b874f0dae49e4ca089a08daf065c36b927911691b5e36b927911ad1b5ecd186d724f2301236bd9b70596045493c898925221e4490c963d0dae26723a7c93b2c2e065ccdb99a30236045c49485530a9a195cca0864b0e9e18d400881970046040c76b88a508e6231407a89488e9f66dcce088dd131e22e43a4c0f309721b661659711297d1b5e28599b28d3f255445b84738596480208dc93b08e61a7c36b811b115649e40088023119266dc4b1810301ea23b236bc92924f225ac22199a3128a065c45599b7119204544b190cd108a22aa34fc01f00320324aa74473822e25941978473062e59ac08b88d11276477c4cd926b116624a40088553004615344c8864b0c6a67dc4c3810301ea3b5a239c11711a224ec8ef899b065e49ac49480110aa6007c2a68915017602cc6a793b908e62644325881888e712bc086811711a222cc49d8929243a25e421e8075271667dc4c34465822e24ba1e9d85f2fd90dbe36f984a854f0c3ccd582828237047c00f8019023504ee18b966a822f24a449d85230276045c153836f07a666ec23288dd1e02582c220854d003266fc4c28f5b221a0c84086811912b21b8c15e943303bd119608b83d30032007c0638929017e11049f38d09065257bc48e43d3822e23921b7d1df03450a9e4948117054e006400f80c71ca10caecdf8984854f02fc47241179252007c00c811f022e046e0649392822f0da42349581127e672408b8942806f12cc220852b10721fbc41791f50b7620b497b8473270a1cbc396803709a61c44387856932623e4c20a838f28e1045ece4926b0882148ccdd852b105e47d441692190a42047cb2486d133460d94386874f0e9a0c8431a9975117a02f4cdf81170236484c4b1850d325a490a08dc3650022008c00f80191202252428698c52485))))) (q (q (q (ReplayFast.packedGroup 6 0x40c0d38d9092ef15342a285531266155c49789251212249c459882d2432033401b851d06d211a4af7891d0c522394ce489432c7a560449e4909925e249401b851d12ee24ac855882d107203343f788c112f257bcb04891d121218a498988e5064a67244a14979924a24bc4bb892b215623044189261105e16ec25980110046229408181a701ea245473c94bf0d3209dc8bb891c92ef24bc492893308960d94abe893f304e20e43f799f7006e1474af79609123a24244b5c2c9069d2596c97936692c724cc21b892f124a24ec4b1893f09fa2594955891d059a60e24b2c92f09fa618441791f512861c3495a49638e3624cc21b892f30c220cc432803706d20d9c00f80190a225244062844d086a249c31892ac92bb12cc8f949558a5624ba448c3271121253e0d89880913700e444d436189660d824a4c5052fbd0b4e26182d286eb00e41ba4947824665c24a2c4b932c924a62b498a6918b144446243778ae20dda156c5f10559245625c977c811b00fc04649118d1a621245ac369116922c639188b0921f584401b490d84925772480c2572add23f6286923a91db522401b48d9abe600da46bd7eb28ed1926323864891a31434bb648cfb24644d2466c3631a21232e221941a91931434b8c48c58632541245ec51d2f5522eeb7496e68fb704643ed48b982c243fa45bc32f13f922d6be78036916712ecbb048b18dce5d22457c2d92edd22ae024810086ef00e41bb48a98e9a4a6ccb748a38dc2166438348a18dc2171c383489f82a65c3a34bc7230d2d2276ab09978913715c4a8581ba8007001400195cd213122162b59098908b3e540f88f6690331434bcf47b3a03a40d23aad61708c1194e3aa86531f6e1d563aa8dc503e240123aac1ef03da37223a3c7550e8e3dec0f78f7e8eab3d947db81f51f751d1e0f5978c8daf373c0f48f9a8d8b0a947c3469f8a4213dc251818c8b731504cc542598ad656220c1cf211e3e196478e4117832a507a01bc5450a9a155c2a98183127a045c01b88c10d3e0964492962f0b724aac4a145b9924a58d448e42598306154c2ab854d0a8a24f412c869f1249096608b80370306230434f82592c6a16e436292ab108a341c8f182e533cd1b1636b88a9254625222dcc117006e2304b1a85050d3e09642dc815306ca57a4b0c80eb0d32059c8f187a110764984cac88a9255622e22dcc16f335e259212cc117006e060c460869f04b225944c99635129a57dc4cd83272cb109664948117006e060c460869f02de1bc42ab801f0a8a0064cd386c5018e09644b889630d4e678212cc7472c6a1bc4cd3927904b23014ced95f723c6268212cd279017e155c3788545334e1b14b3d844304b25a9c2dc95f733ca39c22dcc949128e1a9c2dc474788d20d9c93c899d2cf62694b1a94db12a91a7e4608183022e1a7c3a385530aae15342a2893d0eaa1bc4b558859105e1e7c1b28b13258e1c349779233131d1d5637889932c6667744c347478e8e00dc494966f0c621d523a3c69f125d1a9627f94428d3f155c0c18545022e1bc434f99a70d891a7e86683652c3200dc46081530306045c494801100461a7c0cd8f890d4a262c4a4925d131e477408494368d4b0d94b0c88c11252045c01b81830d3e3e2428a8463096e1a941c4874712aa1b5408c881f10264ba23a3c117006e060c460892933d21a7a352c4b702a64d1c4be469f86ca586434f88af103205944bb469f86ca586434f927929ea676c2d5843b0d4a22c408894008d4b1a9c45b80f505a51a7e00883652c32008c08186f10d3e49e4b5386a5116e267407a85ab1da91a9600883652c32008c08186f12d4e16e445a811101ea4dec76683a71da91a7e1b296190de249e44c496a70b7316ac84942d3887a501a0c1c11703060b4c2dc892512220c6438d86f10aae151431194f90e82143c36545b9830608b4af842d3830666b40c18037022e0b4c49783650b72237458989ef131e03ac28784828b7318842dc831b2be116e6193971f0da612f438d80110046007c00c85b90a1e0b6497192bd119916e636987470d320b6437c42d3a55624bc01b869f022d060e01b892905a616e4955892f0306253c46284431109060e08b803705a6060c49787b302a20c8c85682cd237516e62dc82d31322235c01b89290d4a25ec21e88858f0e209ecb394128d4b43344c845b98aa61534325818305a600dc08b89290b7218d44cd90cd006e05bc08b86f11252007c00c96a7130a16ac06380bf1cd516e62dc899b219a1bc4b53951b130916e6193892f21021ecc177907a83070b4c0c18037022e24a42a9854d12d625942dc89750c9618d44b586f1219a2574b53951a8b731ecc0a892ab128a1b5408c946b219a16e44ae42d385a6060c01b811712864aac492869fadba2472169c183006e045c25e892905a610fc296882d30222492169c74b12d6235c42c882d2c1a58120c1c037022e24a416984bd0d3e1104296882d019a4bdc0c1469f97de250a232c0b301b10b4e2a9854d17de192c18c871b006e1194169899b0a16558c46e8743336e22e434c8165131d11964c8850b2ac61d0ccdb88b511ae1a640b2898885a700dc0b78929003e006431a80c7017e39ba0c1c441283624ca0bcc6d332b900de01b88e5003e0064cd588e502ba007c00c869f02f224a408b88e508ca1a940c1815d0f66) (q (ReplayFast.packedGroup 6 0x603c472404fa21a4d4c338827504760944116827703ca026c8c088b50206061c062917b009e0a7c7818f13043a3d7a081c8b5085215dc88683fb0bf219c49a98277041a026c8a4814d0aa209d41268047121a43b4236846702060e142ed86cb11c943b696190ec9e1f304c776cb291866300c81e8a9e9bfb009c6fe8f0f045e3bb2886d3530ce222d413b820d221943b632890e90196147c0c490ed226e12c28a8c50d258544367ab8db101aa37fa840c50d26b91d0e2bc82090bc110a621484050b2619c4840864d0e8622d4886833104ee0794909514980be4522840c743230a10ac3388593116a1504840910d045a454413b81e5041a46ea8a8c32f04ce5a8c1e385e0a21b09d48b78272a10310a4202474388522434202442988522434125910c8853164c33885f10c9a454421491df04ed10a633888b503ca083421491f704e910a68a8820d261e164c33885f10c9a1d648c2842900220d441979081234e144404d8743018a005c8e45151916a3d5c90d832f22a2460433888b52466101448696a322de5d5c89a5233a43646142148593314a099c156916f234d486e33888b504ee09d40f28209242708348fbc22d23773d5c6d88f531de20e9444d516f81360cbc133916ea2a34d4c8a851a78a22100a8a8c67104ee08348c2842b081a164c45a9151080a17c432685372db23d5c22483c7183d4546338915104e94616338918504ea0cbc06551858b2625dc2029151916a09347a6513588962e32886c5930be219a4156864f085214449bc8402a1ff15fc12a909ca1e313fcc3e816299af466c5a84a4f99ae532425984b9149d436e16f8c3ea15f4e9c317857f2985425e2c6914ea103164c2b982ad04ce1782825d44f0012546280ec79d09225192809d53328d5401600493ee9fdf405c4a54fd39f360a1c7c64d4fb24a353a7e8c4b3268d3f060eb82bc9f7704147654fa781f603cc5104f9580164eda15fd31f057d3e262d082be9f0f0a247a14e19a18e38627bfc11526bd3d6e1b380370032191421a4f2181ee2af2760c2df01ee1ab47604e239c4649f278ece2325c13b562bb857524853b3680b89529d9312f42598cde9d2b15dc2004e71801a022a726c4ff10bd391616c904c9c8763fc5be4e418dbe4c34711c5750e0d386e35492b5111622243cc883b27c13866364907c9bf71c140a5987711c9372619082b89b8b1aa43598c6c9b23018492a4d8f8d823f026c6d0db069d3606282870b09c21e7c8fa816722a21cba6a7d1390b06616269ac04930e9344698f82bc9a1b0d2490294550fd9341e082946099f706140d149f997260ca457f49ef8e764e9a4d2c4eb09ba10224cec4eb08ce137489083bd080d11a6235846928fd264e108874716f9262e4c587b4932307f4adf498b8f964d0a4c4d7990b6d128e233846d0946632a4c3c56503d616342db497d873e023a4bdc5730cea17824bcc59308d611a42b9947292ef19b44b1c5f10c9d255610095ba9287010cb2d491d8e76247249fc46708da635a497c03d125d24f602a81cc926700ec234846d01365ca2497c145020524ae2c8959d0fc71f8c31d4927a02638641198fd2924b5cac803491d8af6603a00fc53f0a82193200cc019003e0312484c08523ed1d5e3ab8706884f147424f842709ed23b605280c491cb412c7d38e9105263b22460c64d2346461245ac18506aa068cab398e6914b1644c71421d839a44ac10e42218bde08823abc6e30dbe0d02110d5ab22560882181c3050605198e1d1889a8aaf388c70d45459c2e3dec1178fd089270574a374011806e008c2288010821719141b74011892624bc0118011021624ec4fc8447124d042e01185530aae15342a286630215004601185530aae15342a2810b004623b44a18493125e0044492803706ce0da42168631085e02f428e8757127627e44939535105a4864bff963d11ca247409599b08eaf13f425e94cb277d198e249892f004623b44a1803706d20d9c2168631097a4efc44c9241306a2302008c02311da250c01b836706d210b43188493125e004449389f9127612f446c893f2dde486c9df4011892624bc00884471ead004645a8195114a2304249892f004623b44a1803706ce0da421686310aa6155c2a68545241220b490c8011124e27e449d93bf0217042c49e4011892624bc452801100320e7c22380750112376a249d279004700dc011844f0a1214cc01b8023089e0da42848367085a43c4249851d08d2006445a9571030213dc3ab99a48927008c01b836706d2154c2a6864d089e10b2011c023121224cc4978663124e22cc4198865089624ac05e892f124e22cc41c878f0896036c249806b022e2292495c90f23be24ec1b3803706d210d43188927255a24ca484c933125e008c3318927116620cc432844b006e0da41b3801f0032031421a890f0c62477c956893a8cc724bc499844b006e0d941b386631276242405e99bb12aa20e43c780db089a5392331c92f1266112c01b836530c220e4419878f10ca242405e80d9015a1134bc986630809242686a8036804724cc4978925004624ec46084ff1256249c48488a505ca60e2495c933125e112c011893b30c220cc432803706d20d9c2d586650c62258c2164909804600dc22696a88047008c49588c112ee67da011c46f1212249c0088023003223044bb88a50112) (ReplayFast.packedGroup 6 0x13fc0a9898d1802525c92e8ec8931b2f4c60084ff0db6525ca1f90c10976336c318863519765e4c66648f391e6532247bc6850e1123ce9358b2711e613fc0a994b724521c3461c48f3a3be49ac288871b0632495ca0d8bdb0d6e185c479951118e2263c4c690b324be1c1c82685c705862eaa479c617166e23cc47b90b324be1c1c82685c705862c1aa88c319296e542e7a694a9a0be0d5480c408d811a2a7293ac31b1785023604694a90a4653eca548a03011a49d4a8254fb834e482a93acc1132c22c9a762c43f30bd36564179834811b49d450194a929f6041404694c91b29023690592c9025602346cacc3909fe59f461b408d868612fc61c96ef105e1e7c04683170cc202cccf6408d897e02f419698dd0dc60af4a858c392dde20b427f97c7186a03cca2194170d323b1461488e5089a023460e80751b29542e1a184bf2a160c5c33080b3187267bcb77550b865a0d64a4788572302542629f88df0e1154169558c3aa9f7280c93a8b27241220bc3cf815310ea30e293aca0324ea52a2a72c2e7209949d693a83330e360c640ae92c906220c64288941b2b0a0d6293ad209105e1e7c27f8b2702a649d2a65c69925b5181eb8784d72f51001e3038006a993477c61d54ad87e2099222fc2cb08bd52a6a548a9c88bf0c9425f834908be62e2a54ca0329523002944c31730f536fe05981628b532f4c523445f89925d6a1d6c45f251103c61a787eb0f161fa493080751b7e4a5409a80dd075a16a4087811301e2652a37dc6d50df55026bf298d89b7f01d4cbd834e856707ac6df42b185620acc98f476faa825022266d40b099a1dbaa53cd05189d52360cb811f028d461603a82d725f203720d2c1a51e49410e28492c2884f018c24f84f7084e029a038c07106ed40eeaf483f123d53e9e02298749e433e9c79089b09fc3375c7d481f720e93e5e7cb82d70582276a7cbcb95058a27727b9c42d0e8d278e45782d705aa278a701cf731fc2380c1178f969f1b461481d8f8d0526410a6d3c5431b4d45368a68f8aa91310b45be5185a30a3e6c146905ca8ff55547e7514d9e3e0a1c8a6547791fa1c62a39d67929aa1d02a38c71b062551be2718312885b3e142168cf92016079c7de54659f0a10b66e581f320150d9e1b38369085a00daa30c5fd0ca95156a4e81c6a8370c64afc46838d06164c34354118d5a2ba2753cea71ffd3fde0798a029d4f3a9c1438ff6a29b3a648a68e8a9ddf0a54777540788ce64faa00c00f004204229fdcf5923925f3438153efacb6584a9f3c0150012042276fcedf013e37ca78fd5ff1ef53b7e0138f1e9be73b7cbb18df2a7870414a7653bf87aa55ea9dbc03f1a82535438453a78a1e4de4a419996a6db143c244517d81f603cc5264deb9bd608cc7564fd3acf224927b8d48324853ae637192e1057938869b68f849c1717c4334917c9c03388470082351ee1380670082311c153a5e7c28fdb04623be24c5c0971316637a6a8d5e51a1133fe9d38d5119fd355675c8fd31d2d35466aa82851aa14e9e6aa8d3d050a08d46b3539da98e178a9c8c0b316f93ad675a93911d4a0a2c7fa539185220a147514eb59ef63ad4745538b8036003405d537b8d3249f29b6cfdb045e38929afd03126a708d47124eb780163ada9a3c145267700f4080514d84324532997c2971d494c4ec28930fa61e0a4c14a8e96a61f3b0c14b8f9aa60f160ca3d52bd83fe47828a6d5ff05223a641188eac9a773dec69d8e8b1a7a3ad417a84f6a14b02ccc354f3d85be03cc26297369df33d7c1ab90308ec7477c19885df227a1ba43b14eeb8b32454a4a3c335128d3b6e7758edb1df13bae8528f3d03ce3baa852c1eb03de3b8a742c07516093a0e225948d21493a067418e850cb23a020adc057019603240ad956b31393d2e2d095be9cff4af4196835104ce39fc7a5914d3152003475e4f4b9cfe63cc77e85432d36499a79bd207021139fe79b8f29050a0a241438f4b1dca649473f514db1524a7c98341cf8a964532001c003039d4c1e79b8ee5052239fa96dc71b0a225eb279dc88b0f4a058a796c4f302be45742044ee99dd23cec1428f2ca59f150c0e452bd862e0d6a4fcc9f917014ab609097b0a5471c848ea529b8a1a490a94cc62d0acf1444bde453d8ace14f20c8c195023e06449b65291858e4cea91fc7212c4d48eec419862a4674bbc398521ba48e46a434c80eb1e35484e0a5814f1faf047c0d141398a0a48fc09c4f818e420c52710cf811fae08bc71042b78a021c3417286d30d4e0adc58e51f7a63e0aea8ddc5ab089219928d3d32f2e1d3f767138f8d045e3f7237dc2cd2dda1bea8c2c28505123ed28bdc22b0c02058427b516f94f60b8c5594f739c0608cc11a8f729ef345bc7bc8ffb050a3e0a7bcc29305123de28b7d0091ef60a347fa51498a1e5aca886c6df26b543b625085fb24bd43a6a1287089e3714149c843ad89864cc493093fb0759124e19e84929b43015c21185f89a8719646a1475b8ad200cc1b947598cb24f0a2fcc0a5019110a678d8da101a639220c4cc27064e2c920c3c56503ee4262081c09703d208bc110404f916a164c338804f0846649c874864f0196147c0c381891a6e0ee42fd850908c1013e3388593085215dc9a9910d121a026c023827522920944126804f0c9e193428e842b0eb21d6c96a84b12cb6))) (q (ReplayFast.packedGroup 6 0x3cc70d4c29986a05e661b817918e22dac6668ccf19ba2c9c0cb8c3b18020b3490096f718513376638817916d633346678b2719af065c9a24ccfac6a3002666c17916d631c4665933f164d332e9558c3b064e59ec6148153266662b4b164b5188b20f1a46bcbbd017a119243ec33d031d05e661a8a03186e21f46388b6b02f2235c5178c3b064a5e6a517c15d0a16146c19e9297219e128437495672701235ec1f8b2690fb280c43e8c3684b7096c11388d690fb31c40bc8b6b145e30040ae871b05ca142c28d93572592109c5a886d310f63074079887d2992615cb2687e50fce01ac2d392190f3e595497793db18512d4626282e510fa4414c2b849b00d601d4b268cbf0b4e11641e54a2f980231c49558c3b266a2c9a478c6511dad05e661b8a03186a30e463882e502f2106c5b58cbb069e1fa441d926111e23004c6193230d16169c0358a2f23360574284851b0e420cf4a489905183a11641e683cb06fa12b41ca842710fd28be8668a2e82f330dc61c841b2a0a304461a8a030e1a1b4c20d82e502f22c9c90581a710f6433460e42a788920a9c9988cb891eb109c25848f18836067447888f5269a2d44078c44901e132ee0b7819d2de132e62628075258931c620d8c1089db0cfc09586eb08b2467ca7184f51de613b224bc49727fd31be04289ec98c704840a64191abde064262ec2272b852d9e61d8b6718512da618b8f4c96cf18d461a4b6585b62f8a570c7090dba1b32524c0bd33a928ee05f8389087a517a509c5050d524cda20dcb6b2c2e2dac93c841a8b53141444f86a930c9106e5b5819b08360c64866808d149228ec2d48a1315c529260828ae129fe55ba51dcb6b0336106c8668bef147626dc5748acb2ace01d42248ad7148f18d46cd4a3b96d6142420d996706321c6c3a2834303361984059853107ee38ca517cc71233632fa20dcb6b033614240468a2f083626dc5708ae315ce2b948ef90cd2ace14c45748acb15ae10dc3868635017e51d491588a888372dac0cc819b0836291c5b290cd1427559c65c8ccb01e60b4a20dcb6b03322c9c5178b6b02a628ec5098199033614245258b672ace14c467194bd199e10dc20d4a1383362da45248a1323be218c5264b6982a614240888b67219a559c29884371876218c62e949f18c52d9e08891df06621c843af90cd0da232ecab384c32026333251dcb6b0336280c0a98509022228ec86695670a62307466b8c289477468461d4a2f96d6066c5b48a2f136e2b8c557919b219a2b2a517cb6b0332066c5178b6519be3372517cb6b03362da43788199011a28bc8668b66945f1bc40cd90cd29ea31bc5e095670f9a10dc51d8a13145e0e24354964a98df31bc66e4b69953a2dac8d086f10332066c5b48c3903361f345014cdf8f9a291a66bc437293d32f619983588e671ccc36f8e41002e153c0d8800f035e1c1c2f08089041d31be5258cdf197a466c6374b67aade2cdc66b8b66ab9b1414bd492b72e1d2dae0468c3296d329b44e68b6b16d24f145b3556f948a06644e64ae195c206645365221a4425c0a8e8c7050296474415e5555888214aa66dc2bb19b600540ef554f89fe4632a9fc0b3263954d60429212aa6760248c651f7b1a247daa8dd8970d0d544603a9272a96f1b4cbcb52e38c7217a429e408d811a2a7293ac52302de4324583c1a33341263e31c853c918b0cd4caf408d811a2314583898e97871854c58498f931e2f0c93a8c1109fe30d49718c36a4eb263c5e186e324ea2c9cc68934ea4eb1b8c80b81230a221c6c59380110a4205749648339017a0af4be3842725b665a425892751aad4b6e38d827504ee0c6c96d81d70622089c8e44bc3978652daa64c2d9069d52de6088c3710b220e416c92e4a37f1a649144bc38a462f0c95586e3024613fc5938c3b18724b2419c934f057a09fc03098cf03be175c382869911be16048db888b24825564c368c1d2bd630a25e1c6e30246485c5e18f591c5350cc96483391c51336e7ac94331755263e66d898e98db46fcb5e498f931e13fc6088c6d1d9230d2636c4ff180a31b4971c2d930714ace1189030a4530c6c96d498fa452263c6005229982248a4cb38f11164d48a661d8c3719c24b8a788cf1127e543062558dfb88b60214ca44cdb99b630446fd8c3b18025fd461c4dfbb2822c9a66dcdfb19b53b26160983899b7336c6084dfb91b2659c2888dfb28661c6c593815d25a24fec0da800f004206bc0848d549bf71c6c310851104de4bd4b218b271ac23e148189581046218047ed4ce1864a300266dc4ff186a60e41608c00960f23145834bdb80924d224c6c79f23ea2632583cb072556304427f8c3b11220c9c1a54bc38dc60c6c90e9433034609bc9b491cf1a42348ccbb4bab83be56fc00498ca960f3044484d83f180123ce0d18f4c8f5f112c3d748c5811a49ac5938153118a23cc27f8909160e2eac18b8c3710b220bc3cf816901662f0a5d5d2ab0d92338467186a920f92c1e48492b3187524264848c390e1a4b1c61b490982a613fc5e98c35089614ac416882f1062033497b879f1076232c61b8c29097a1b4cbbf85a70b5616b460e8b89089a2422462c8c511e526360b391b701d61a646fd48c582460cb437182bd31ba4c94c688bd3118a23845ec48f391e626344798c0118762fbc4c7cc392e8230da4c6d26b164e) (q (ReplayFast.packedGroup 6 0x1acca558ef31b1a123c25a889305aa1d345998b010c6a57728f4d33d064247a2aeed79116691e5609b8eeb034a1e5477991f30fce5ff45c951f3a67e1b8c77991f30fce12d41a5946d031154c625885a131751e560d28eeb026e1e5459894bfb07e302a3cad33d301a047c0cb8321017a05341a5806b0fd61e2cc8880da826f069409b8795141611bc07a8105271b0b5c76152f9a5f233723cad5310f2a281c945c70d23e11e563ca91f31de6123c25a889313fe4f8c31886352f2628023cac6e30a0603d425c93eb10351d262818748826f04dc3ca8a0aa46f0c94a09834b2a7e48b63f284d7246d1e5609b81a5189e302419287949e770b840399954910336fca094137826e1c34bfa91f113f51db60598f3b2f5104de0d2813718151d26440938d122904de3a48a0c82271dd43d3816702c6055c0aa80b10eda044c03681369de703eca5f4eeb88de0d0caee8ef30dc64c9493e85750246237c9a782bb03463baa779c1a51de6311c91681a51de6310494585032a654a2e1928c08a45b069477981a5189d3bce77997f512ba300a779c95d1de631da862c2c120992946192928b02a643149168a508eaf630c431875719ad57761a181a7252d570e9bd8c04ab2f15dc2f0515f8e06457c38351e98a061acc8f494aaaadf0c944fd412d825a452c8ab9712aa9b054c985540982461b8ca04481b903611daa98ca0d2a0b12e48f954ed81f65002a44c4b933e54a2e192879513a942e64ea82e116191d3e07d928b280242e407d94010e9e31d2a00c2c131791d3e3a78c02a517310c4ae8c4ea4671b8cc694cd7939e275c4ea928b138d1e5607a84b90f291ca63868a5324661ca48d841a5834a4aac66b903d180d335e0d2940119ae5222a75c31b29d5522607d94ed034a52248558877105e1a643cf816329ff02cca7ed229179153d618d8274a9db069461f895d189552fe3598f1a82eb02f40ba54bd8c56565a66bccd71659527ec1f8b2c8c53301c3148b2ca913069461f54638a7e173cb2f545f80ea10f46ed5401a556069407d985508de54ba9ffc50927b7113c9ae53cf863618029b3d0bb05054126375833f20910eb60d383aca3ef0cf48674fa7a7e60cf425793b888d30cf40ae8314834b069493c84689d270b541608b009463054c51d4469834a11a451848ef87ca0fd427b48eb84ba3e9c13044698e4250ac31e864532be0c8436f851f08de1c0c34c84691c8223aa234d21d0e0e1c0c01b8123202e4fec23491f691d71c84a1586df0e0e19bc90e86450c8218f4caf983b0a3e4fcc9b381b5035e23e4a0088eb1d2623ba9b3c7070cde19c433485cb243a1c0c01b834327f611a49b381a31e9a0bb49b5970101724fd4a28536b802a0474a315367863e07149b39489234a3fa29b3c25d1efa52229a2c8e30ab528c60d2927914614a8e0d38f429463069495192ab08de04141a1816f034253b407d903d1cfa0b544ed86df243a28c40a99431266f1a6487052a3a55665047e8c46f020a0d0c0d08f5b138e03ec1608e7c9eb703d416b8e7c90d70da47ad480f901e5bba3abc4b30972273a0d2c1a50eae21ac9518c0524fa1a647e8995f06423902951d03d1fa33f44595486b90d61d5a80ec3b9263d39060a9901c90d71b7c390875d0c62657c1908e410e0e169c9519639086e21aa951c6df0e421d7436f846f261a1c1c36692a3266d4076985901d21c121ae332971510d54cde2a895670c9d4b162a592c4a37343345ac4eebb33a3baa88ac43717813f4636f851f023e63bcc76912709ba12c41dc93d88eaf06943ab83433282068c2379115266e30126abd24f28551d5e6ab84b3034a0d0c281852910662194ca081a308963f449b3942d0c6219942d387569fa3140c2378fd1239e636407391b9064254ca85cc95d1811355e0d2834308de355c0d190b9222b63648e780e7067646e285ccf0f1aaf4ffc19f936706861c849e786df023e0af48dc901708de063c88a827d1aae6014ad487052426237c8ae923b27ea15ec21184049aaf0cfc8dc827f04fa4d1436f811f057a4f6c8999367202e67246ab82f3217247449a496d311be664c89b857b04be24cca6d50b99d6e051408490b9037a5faa6abd9211aae4dac21594daa7ff047c1a187210dbe057419e9919249a063ca10945f09263e0418f8239047e4ffc63a80fb23e61acc25a8f1b18be1f9cbfe8b970bb608429ffd3ff1881517e28f97d9096210acc41963aa7ff366c07d82c112c94f6e19f811f0b3e56340ef819300ce13bca6d5337a07a2caa856c699241d3f4625985030a5220b406692b702a642b47e88c08a56f25745974f0f868611bc7874f0ba56e1cb2779c0fb05821acc4b2c34f1e361f9a0d2c1a5068665040ce9616834b06942818a05096614a441c87ef12ca12cc8f98a0a834b4aac0d2994101ea12e490494a11e1506969559941068606947799335b2ce09d2779cef316514c8ec158c74887310e451952c58aa2193a919c0f50972140ca5f87930f3e47d4919529788de0414a7e522bb07e2852900c9c513ee2812785c83124c252fc5904ef3a18a31d4b58982a9c37054c07a84b90a06059c3d092612a99366e3598c4099c760fc4fd479585961e54a5f4cdf985249e45b54cdd80ea10f406d438f8a2a1314a73843d07121e4497b9531071d333e16b9856999b0c947854c718a0a) (ReplayFast.packedGroup 6 0x316c48992790dc62d4c1938a053056391c1708bae96a70d0c0d0846f16de273c58480f50e920b8473e86992aea4d6c5a98f7500f2368a489c1a50046044c229891318b534ee43189fa98b749e462d8d3b2942283269dc95d16f5316e2818bb116e2294c170815301ea12e49824baba4f22dc25ccd62f32c2282a229c453215620bc3cf954d02264ada496d62f32c22862229c1a50046114cb8e892c94a30c9c594492d8046044c489d27908ae1d5c59c932314291d5e0d2875714a1115e19283271671114e93c8c42868b12cc2818527270a4e64417869906d61e7c2294113834a008c0898457125a0d144898b99215620e43f7834b064a5ff45c04b99a5e214844a5898f32ce316a4c7c2c105aa2e5a4a5c3251805244ea188699241e50cc496815d0e364bc4489894b129a263a489c2c112260c6c1348ffe922750cc250815d0e364bc4290851111b21884ac092d122f60f64be6800f035e244c05d8e02925b3d6408f892c868b05749788c43068a2eac69d99cb173134ee16092251885316e1a192f504de02cc6a990011ffe385c176807b22763c7a5d5d2f102ba0d1438d811f08de0d0c19093b9320a2eac4ac8b9927f6485c28899672fa20f5cb2192f504de48ec0dc8d3a97571c6c0ae8321320a3d64978834503ba0d0c00893fb07ae659cac0826f2fb235221a2cc430e3650cca1884a109561a645d5834501f60b049c28447088214446fd92c318b50d1634c83450fce16ec07d94c497571c6c1909905286600444c7d3fb0a224b42496c6e31c511d3e18d826e88af044c011846f0e9e047c0cb912709c6062cc76845729d248eca469439331d1d3e089892d0e9d24c60419546925b11bc19c92328e9f06943a743d1887a4ea4cb783d1131d1ca6192931d245a0d2a357c0110049044e01192790225114e288862108a64b7a2b3c81d015a61a2229c4f12ef61022089c0230226114c50280fb0e36159a229c02302261c6c07a84530acf27c48f64453868653ec08980230e364b7c34c91b1180504de1e784308227008c0d2813702260d0ca7d8c088227044c4ae8a048227114c281834301ea12e43a486af1b365bbc416882f10724bdc3cf85bb23ea059c0b18945129213541b1836b034e482c0894453989e54144ae8a52826f0694a76813714ba33ac0c6c2d72a0504de4ae8a530e5247c2089c605015a195c48b81130166101442a845108b6183c5ff8bfd0c6e5892011c1a5026e008cb1c8453031a383491b8b2a88ef0574371812b2592109c68c84b088a704dc01181a5031a114c2b3850308de0d0c07d91d924fa1a6423b932502461b8c15c82bd04fa228cc028bab1d620814496445388a658e2496c2b9057a09f4c0293f50212595cb2944538a062cc40a9903d01f6302c0b3927d0f3a1a6406690e1092212d4a358c2708a630c22b3d6a123f1063609b8023034a0634a7692f108de041407d8d190a16146c38d815d0ace1b8c09588f591ea4b222b3c46f020a0d0c4fd80f51d6253d4765418da5e211bc08280fb25e22834285851b06861c6c0ae818d18161b8c09592c9084e12c499a8d0e831b1c6c28591b123d21a64ca34023831a04dc0d2850308de312461e8931004612cc855882f0f3e16ec07d94ed10ee11d44fb8163180a1a641b58b2b015a1b8c095920b06724b2434b856723a21c1415e923b0b32144485994848acf0d0c0d3418da1ba06340d28567026e24b485690170dc642ac41c87ef105e16ec3cf84b30046140c07d97fd10ee058c23a89f715fe1a64056836b22ee1c1434b85c70a2242ccbde50ada9da27dc590492da67a2ca22b3cc4313ee2cc20c6c15d21ba04dc0d2818d125a435c85686e3269e09f4964811f06720af4237870523a2169c2cc93f50212215c02591770a0658a43028566a1af04dc86e81a502ba063449695f701f60c6ca658876925b53b4496802302ba1c6c08f85210686435c601818f0dc60af428892db084e3584258418d823e140c62180fb096642ac43b882f10721a643cf85bb0fde1e3c0b184752ffa02b41b58b93089664c40c680b3326605145e6938f253157de281953306860c84192818f177602f42259968abe71b8cc6d52018dc6048c8e850dda1ba480486e95f3215657d6ca88838abe7386c59455f1aa620aea86ec1a521ba57c4a76834329f627eaaf8c1a521ba53b4a24850329130b5cc1c5449868653ec60150dd941a0d0c86e94fb181506368c6882f0f3e54cc0b3832102a20632990c5112891437607a82cb022a4374621523d8b3a439a706cb7702a640f49858c050f3a49f4066869921c2124425a8171198a114c7065237864e40f4ae18e40a3d303d4a44923d110111de190834b0fca1f9c90c879f0b764bbccf18476a3b358e49789967086e140ca09923723d203ec440879d0f461e7c97b92190f161f9c23297fd017a2c0499084d509a60f3c8ec84ab0da21d343188635086a2cd28ecc70328da1a648ec8b32a64310dcab38459166a4c8459951e982a60c9c8f455dd888611948f9c63530be1e12775cb71207a31da3cac32732d504de3ca81371dd6069462791f3165e4cf619380fb32d547ce627933f29da30228f4d53f28253bce22786ce8f2b04dc77581a50f2a31248f4888f16551e5609b8eeb034a140c3ca870d111e47a477986b323e6363416a8afe9de75fd4447870d0a06)))) (q (q (ReplayFast.packedGroup 6 0x1d46674007b282001c61d8913832e481a003d941141a244c93c9941000e0b5cc2b8075219a3322003c521328205740038507336e433407982d711fa119c0ae85211e760d3ccaa87e700ea3c6c6308981174e1a640958339132a2dba3cdc339132a3442003d0cd01e60b2c003869912c9001e47e81150596141ccdb846722f25864a90977906d6005406f80e30d3e12c44ca8387073a16240038cc500ea130c94a99570f35001e1658505069e1b643f387e909861e7c8fa8f1b24c225fc4c1887525de1cc435886a1026a055c00348f585ae03cc4ff41298a0a47ea053c0230252029a466c6bf25bd12560ae852111e904a635a8b6a814f0574053852100460d0c5b58467133e125408f89a102523b3460486e306724b24cd882b90962018c4664129934204a480b891882532684286801111fa047c233815d0a421a7c09484b106722ed496441298a1a23f4233815d0a42265434f84b1070e04a45fe924707262502094c50d0a42111c72688390fde2ffcc988128976b0af421385a121c526860ae97f5064a13fc23394012fe660a4075870b0fda490442f852b0882143496191a9196912561a181a72416268460489a10686069c90580a70046267c38689fb241220b490c8bf1021a515c24a49a18046029c4cf89a108be282a4d0d7f5014d267e5b589a1176a3a3c5da8fef023e119c0ae8521133e300a5dad7f518812686a248c41318628124cdd5f5241124c6339906e814f008c48986b5014d23d637188f48beb02cc9148bec814f008c48980a70bea24c24c2d4c70c2517d6ca085f5134202f408f846702ba14844c286e3067266c4ba7899a930b119c4ac8c7b12ae23f428689950d3e31a42588441130926869648c0a933f1b8c19c899ba69e0af413f896b8b42184a4a0c6b90c2517d61a181a7241617d2498c9133282119c0ae85210686266c4cb8c770dc604ac9058339259212c40d38063269e233615e827d0b4254c493e86c121c6109c23e9535029624c498f461388ce23f4286832ba1c66302053c023014e244c466896b023e65040ae85210c2602f44a08437088e11041958c311be226042ea940e9283143447e8467189e00444a08df10d3e30c42588985870e04a2309c9130a1a23f408f84ff328205741a1818f27260c84c1487ed2482217c29584370882184c1ea90d52fa226044c2978e8c27334465b81450c2525ae14f85f5b28217d2094c4ff0a5620b4094882e8d3f1b8492f90e3274904a697b8a530829029e0118913014e04a462184ff023e119c0ae852111fa143462d80bd0d3e3b244d0899f13291a7e28684ff02ba14847648cef19a661b4416882f10724bdc52987ef1f2625ac662869f1769316e1a1818f064254cc6244a5388ce13541e78d8109ed266687690e70b3a12c24cad2c30e4a438c92f97828d3f0de404285db27b904a6094869f031a295a34fc4ff1d9104a64ca899919ca33ac52982c1069e03c43f3921b1981029e233815d0a420d0c36f887d067a1c8492699050d3e0d0c43e81a7067a42c4094815d0e42641436f924d33ee029a34fc11f339212c4324c59d226e1434c0e40a791fa143434f8649014d2f8e19082bc9757138c0a892fc97330b2c6014b6f8dc6119c8bb8d1096a7119c37184b128d24c441ce4b0d81e60b5c4a589ffae9a48141a4849b091e4bb24fbc3250596630c9118cd89227650461d490581fa5912466d94118851d5e9bc91cc8d6b14840ae871b32c5184e2ea96fa8beb17d40798a0c8beb302c50682cb2a010db635f930c834b12ec4ff411383aa54c2036c5f50c5d008e089933d0226008c03694ed165a0694011933f180d01b60118a09126a01b2087c36d01ad01b616b84b901f6140c1a79857220a1f9c03a806d021e1e7c2dd8163122a251435a88cc834b0694855882f0f3e008c07d895d23da058c625869929fd115e192832716750d1611382250ab6009437695ac85c30c9c59641a5804630fa089c023034a3132011c02324f20d140d2802302260b8422b89f708de0d0c78786e328661d5a22bc46f0686115c0f286130eaf1d5c13e81a331b11d5e7ac81230dc6336a309c4571e1e42ac41c87ef2ff9115e22b86e324fa50cc34c920f1611115e22b94ed1601115e1a1943328621a640d1943701d647b422b8b3905823ce22e5c86318050d1617081130046069493c83448acf0bb417982b8868b159c371927d243a1a641a281530b9612cc99b927c8b9757ec6604345868a2dc22b3ceeb068a40f460543458b961c6c481890527f603ec3098511068a4b7c1eb84370d32101c2b394c48b9711bc3ab86e30246244c28d971d264a49f4c6885cb0576603ca9849139662244c4fb8cea92272cc44ae86b32d6e39023abcb3124f21d5c4ae8eea8eaf40f463d445396de630c59c42e18046044c0d284530e360b843ab89f1064e39023abc34333861c6c4f8846f020a0d0c0d08f5b241e273a170c71b12261b8c90e82e102a6386c51c95fd25bd0b863ab846f0686275c58780f505c249e408281a11cf9244e4898bab0a463f423abc5d728621a6499287571227386c81e8a1a8eaf275c8d88b3e88a7008c08981a508a6316c48987571732271437190ab1062498407a83610d324d6c4ae90b916b22c3403c81348eaf42ac41892610a461d5c49689c7160203d41708be292270694011811308a6) (q (ReplayFast.packedGroup 6 0x2cbc98686990e42657c19083711e3603acaf491eb0a0e119c28d83e109ee0bbc86243718fce60a2138c007014e03c40c4c3430ecd03c60538007004603c461a8ccb164d03c6003802312122c9a053c007014e03c423b86bf24fa4b5c075818904e20db443598eb12ae0632138d2d701d61afca18836d1d26063448198bd11cd0636abe836524ed062696b80eb0d7e50c41b6898f03125ae4229957d06ca1afc96e850f24de265c31094770c390626abe836511f249da078c0a7000e008c0c48b6b25ae03ac1b685f501e20634bb4891a831b4b5c07586bf0dc61c14864891b0f3e0c9c3f3882f2ffa22cc0c69819174d06362ed8c2681e32cac07883430a1e1afc37187051daa048c27f957d08ce06349d383710eca1784a638aff04e257023b2c3430782068c9b4437191621c6c28786bf0dc61c142d39017024655f41b285db0b8e50948598b25219612ec22288b3318e20cc1908865057219941798631303503c607892d72ef255f41b2804b1f2a452c35f850f2a4613fc1b680eb0dc60dc4864879f105e14a424896cb02e50dc66e4926881e32cac96b97792afa0d940258f9522961afc287952306da4b5c07586e306e20ae419080f113890dc64eb82d706e117d65b58b2906da4b5c07587950d7e4b5c07596b706961f9c3cf85f502c5063635f92288313001c05380230312063442f876490d70c9c48d485fa5ae03ac42f8c0521921e7c417954e90bf13fc96b80eb23691d963b28b2125ae03aca00476586da2cc21b8c34f0fda4904459981916b506361b692d701d60dc40c6445382a62efcbb5437186da32d4b5c92d701d665aa0c6cb3928022dc20c4c08d1dd9029e00380230686068c053818d06e24aac0c48453133e473c07584ff068649d43cf882f0a5212440b98327189d114e95584ff0dc60d0c0d1962f08a6048c8e7927501d61e7c3f3882f2dde61b442f849102e60c841a787652e5e59c416a8ba88ecb2fd46134453ac5e266c5064189800e2cbc0038023014e06341b892ab08ce13fc37183430346114c09181890eca1c3457f82d51a523434a988be28ecb2c3c16a8f428313114c8e780eb09fe49f45fa86991e3620bc44996ef10be123c5ad81892729114e93e8699187229421b8c08d031b2ca49558c41140649f2053c0070046029c1b8818d08a660fc5cc962f1815114e27f815332be0c843d4834a86e306344d08371111e32d21b8d83b131e30020c6cb29011a13fc0c6845311d22cf44738b3f06e220b441792f70f3e47d48db86992496491c94d8bab01d62e241b58df102ce058c2238b3509aa4ea4067927286e3217cc368b3306e22cd2229c4ff031a114c5bd8325280260a407587ed2352490442f8b5888a713fc0c697f516610dc62ea83792bd50636c1d836f32be18f4320832110d62fc2053c023000e029c1a181a3031a0dc422984ff307e3014baa953288a71c8436f84ff307e3014a99918d3072112c190882f10661d943cf88650c62432433280eb0b4e05240a78705023a3af414882871dc23ca4c708f1486e3001c0c6983f180506365908b2909fe0b04c1c8b2a814f2914053837112fe13fc0a988f532be063419092690f5260a4453418d8a3e1b7c1b7930d1e1a06321b8c0a7148a0dc427f88e308a6271c59e8b3f28861a644fb48e388a630ec22f97f513a9114e28f86df06de4c347868c610d72238c917437188a623e447d86df06de4c340c6cc6106e1029e05389cd166e06345b14a45948a307427f983f180a60e416b8ce2983b25fc522cb2909fe29146029489138d291627f818d1d9227424fbc9f70e96114c27f8a453186482447488e7105e1e7c5d59247253637c4599836b2a222cd2522c74b08a6491c60e49f7939a27dc59b40a7811a31ac0538a44996b60fc63b4c69806e1474cd84c618d82600a62dc11105ae496a61cd7b71116490461c4a5189fe275ca218b7a925b2dc407982d714a227fa47acc5b11ea60fc49648f591ea60fc50d4c5bad7226846d7922a9877275c0c68b3e987348244e24c1d939212ec66b4453939e114c5b84c01a37a300a5f8ce9306921fb4920852909762c9488686b90d824d125dad83f18092e66c1f8c0897132d6cbfa8b3296df552c78d4b6781fe2062526c30b29ee0c42525c50d303652f4a414a038d32478c62149a1b07e31d24cfc8f51415260e2868981a4965484a9180e331b925fe50296b102a604445cc925a923743240b9879f09223652158c2b1057523d60888bf088ef008c5b540a7859646f2003c023014e001c35a871b25e223d4082850b0a423fdc23b48f5ac724bc4ca0891b1406338447a491bb2ce504c0598437149a03cc8c28459197d001e0118007014d2466233985281e30b5c4ff40079232141c8938919000e03c4cdb850708ce148448d8a0b01e6302436d832505965daa078d27901e12596c4190ba81e3001c48c99b70a0e119c29080f1123625fa078c919336e141c233852101e2246e371812b06725d3c4b24917b31a375a078c0073186301448b891b05ae43340788bfc92ff5fd44fd4965892a6374a9186c121c6168415e49419e361e4a48cc007123230e499f97f51801246693c891914960414079938c9233001cca0891908b22504bfa97931802280c0e7801f0d9a45dc0798f3b171125060828a033282655c5b3865101e63b4248ccc1d1406) (ReplayFast.packedGroup 6 0x4ce3cf91f502ce5d2c3964023800e008c61b80f10a0e146c003813302560b8499f815d25920f4c5048c45189a14c48669567324e308cc338c2d00ea18d46ef42e1800e03c409982e1189624dc49d8507064a4e846268197141205749648df1310614f48fa885d0d32548229ec7e7329d04ce00382e11896141449b893b01e20d0c59681530a7a311431b96d50c6218e461697fb088663c43f287850f3a0d3c06d816701d604cc5048123326518e639084672dee0674a6d8b67067d18de0038c4b111e313229ed90701e10f4e3758721084e43da19fd0430732455a192c12b0dd60cfc8cf94e309ea1c7cb1b8192860314143cf91f50f12472a170c007004630dc18080f1000e0d0c1708325189a06748e1432585c2001c9ab8c4c85c30c0400383251412001c1708b2d02a6316a192c00706020c94504812b000e03c4285851b05ae27fcc2b832100d601d49dc871b02ba308c213837916a10c960798a088603001c19280f125e249e400380f105c20d2c3f28c45165a60440a993332c5a62b461642ff8c4209c622d88e3322d03c600382ff04e20c041e980f10a7a18dc17084ff11220d2a31bc007189a5b6c616453d800e3c04c1286312daa313222bc51d0dda5e0a1e9c007165a0bfe42f850d05fe05742338271000e0f4c96183d52af21144be8871b0e4655eccee89370ab50f4e0038c2c85ff03c427f845706024b2405e82ff0246217c1388657081a110401b990d0a5665a41e9882f0c6e18e48fa8007127224d4964815d0a42119c286853d18961c6c458958129fa109c1eb86c3217d14f64a4853d236d18a6a8e954104bd115e1808007064b4aac6264301800e0c04192885f0eba301c0038457307e5004c1480eb0fda49048d48e4d16ad0c960038325180d14f6350853c864b0c043a582ff10be1484003811f0dde057423382710db60c9407884ff0c52143c38d82c1280260a4bf980eb0fca1fb426b914924921f6490c92410d761d4c29585290c6210dc24884bb055209ec145953f10d6188c18d95e10626089c2ad94c70d0208dc7c74629800e18a4bfa89a31be118a627f8325000e60a4bfa87ed19aa4904aaa43018602229c0038628914f1d74180c8a70601238e1ec91a906f2116c07e9894914f217c13888a711670574390833d320a105cbbb48a7800e0d0c43e885f05fe09c40ae833d0e425084c82811f0a42119c1a1850d33ba5bf421384f712ca12c41eb83d92c7e4a84064849308d23b5402b831f047208fc3299155171d21ae8d48bdc90bf001c0118c368f532d741c48b5687b7135443a4271800e31141ed827101e20c0400384ff05c20d2c4488b2c84e30f6c17f885f01e20c0496480bd000e008c614811f04e2112c3d44271a59202f419c800701fe03f4c91893b0896553ccb4882d1792659caa4827090bf0f6c078830109fe001c60383252a65208e6748c7316da218c67347a9aa9e20e43c7993287b70f6c00392ab0eba18a627f862902a6602c3d49829180d1d760038b6d307e31ca1edc33d0e420574c8282ff023e4ee428f8023000e30a4233875d0a1e105c27b842729b612c437287652c7e426c4b2914907b51d963908469279e124a3aec007004630a49f986e530ba18769f986e50e424aac84d8469092661ec11c823f076f3e1480582851ff90bfe1db861d01e2001c17f8b2d32c23132314c007165918760038a0901e20edc9559209105a033400386288beb1b0c86543b7800e0d0c0d3920b21523d0a180c00718990bfe0038a0884e3312c616843f282d06260038c0682530de420240f1800e30fa053c6df18c21ae40784007814e49e400340f18dbe1c84b604007814e001c0788129031209c417f86990d7e0c048f18c470d7e1a648f1832702a64cccb16863130e23412180c6bf076e313c28d86c10d721a64371812308ce0d0c18095f12a620af4175827720310c0628384670bea0d2c3f38f1b01d64d24b69926d060117d628d95ef202e048c3718321057a44cc0eb84778a36114a17fc1290dc603c40538271024643dc28384670a3645e4b0c870501fe3b541da94c705fe178220fd2ab1891096ea8e926d2a82096a0c4c189083e49f21dbc51b2bde405c41141898dc6062409190f70a36141c233927d0d321b0423b80eb2bd2052c9369265076e022c28d956716a50c06371851b0246052c93295ef202e5ecc8ab8025132a0f6498f84f705760c0415e44778a0a146caf7901702461b8c28384671e361f9c23b885d11161e940b3815106960c844ca90cd1a2111de9558b3088a7184c5b3915685ff57bc80b81230dc61a5c30991572266075417f82ba883f1afc5974371a1c60c342ad4129814e03c4003802302522ed4c1f8371083e114cb3d879501d64b5cab38c6688a7256463d8957288d107e1b68c0886e360fc1b8888f297d0ebe8ab861286e3054c36f995f0e421d748f583212df260f408690f7083e2ffa094cb2b164204a447f8b2f0d7e511c0da81af1f1904a61b884530d3204a416085050a0e0d3c6c687e50fce1fa426b84d325ee1e7c8fa8f1b266205a439680eb015a1814af491a906d60ebc5ad44538a0a141c28d91792c3203ac1b5940106f20b045c4834f0fca1f9c3f492f70f3e47d49988bab02c64bbc52980ad0e6218141d7c3af27b62d821d7c44907124ea420980cf0cb20eba1b8cb2106da))) (q (ReplayFast.packedGroup 6 0x3102087c023021e03c41a181a32de10d1e0d18f4282f35bc4011410f8fde05e41d68803068e047c96480bd004653243f387eb0f3e1e2c0874347804603c416c894b068e1f9490c93af09ae13248d3480382f2008c16c8803125214ba401c34f0fce47d4078802318821aa442e41798fde05e2087c0b3021e058a30ed00308e240220bcc61d02f20d0c401802305b208b483b4803845a0d0c40148818a1a3aca401c72102ba3c4419e831f30f60c420bcc1790fdf200c41c87ef2992008a0bcc17925561872394c64512ca3af230ec0f1188505e601182d901e2300c0788729069e1fa441d87e700461b540bc8c3d250e307c01186d501e24f44619861d235105e6078802317da33949438cc101e23394003802327a205e4440996719d5220601186a916dd1ca601194c900460b640788c0301e2008c36a8c430e52310445993d118651ca607880230daa1fa441d8b1d18661fa441d87e701e2008c354973916de130460f43ad875a22043948803105e1e7c27f894891031ca401180f1120627cc4e780b302a60c9c98e834b09922202394c0f10686069c9058729100620e43f7956f06951ca601180f10686069c48189f30166482cbb38a152406132439443ad9236200c417879f09fe0eb44a4c9492e1e054c4e24949920627a21d6c0f106860eb450649458c6a3b12481c903004603c41a1816f335d240e481831b1c8a008a48dc0f11409240e0788343034e008c481920b1389240e4fd8a052e82282a444c45d2c7118e62d5863891035a4c3f2486ba65a1cfa152c503054a008a40dc4b70d4e206a37cd6d3263d18de3058f0b0ddd0a9607a82e50549107e5e18400854b479c24d92cc853b5bb437c40f1854a001c078886b19bd03c601182d9054a001c078865702f20d3cb7592e881e3008c16c82a5000e0a7407884b70a0603ec35692e925722f8440e881702a2135c13d87ef0f4e222495a8881083e1c6c18d830f0642240a20fc6c9083e49e45ba441f832e6034b7b923b1d0d0a7601182d9054a001c0828cdf096e140c07d86ad25d20a7495c986b17c2207440b84d702ae02cc13d87a711124ad4440841f0c5a06dc75d8ebf0ad6184442787cb26863a6c11c8eb4883f06dc08286c91d190a961528637083d18e631a866510c24bdc90c93bc854b4334011891b25560a9416c8639184d246e20f8023054a60fc16c8639219a2ff220fc2a50046246c16c8639219a2c92152c2a524f2246c31b8b2a854b49e4152841f18090a96152927932ce008c166834320ed24ee9e4831092530c6c8264639889218e248dc02305b2141c29882a508ce5604cb383e532fa504a484c1e931c50f761b383dc920742d401148ff8686278a47dc55f1a8523e6118898a91eb1b8c711489daeb22272474c65d19f9239e0f8987288d31c842344187805a061a453c4af1e39227e2818944911f00bc494486badbe008a42fc41b1579200e42c8022800f1bc400347958c8218f432280370ab51e26a16863d0c82616c01b91c88b2f1b8c2cb422383e2088a3aec4a917891d662c587588ea710f4a3a46ef8a0a227a35dd5e31c910a961529206884b141c28d84672a46548434b96f502be049c19d4371898228da192c40f12550afe283851b2bd245e415f838128b65a34192433b86e21bb47c4432582c20f6494242bf8a0e146c2339179230e2064373869122960afa152d907054a065c212833b064a33bc5ba8637864e008c16c9775216a5a0c07587e9092245e441d9772864b0cec21282a5032e2cac1928c488677008c212833b180a58d41528197165510968f58459054a065c21286370d7647ac21b815300461bbc193879506965c2407587e9092245e441d869905b251e2377c02319920b6431c46bba3d610dc01182d90c7246e231bc023084a47ac21b86bb2ace433416c83250a0e146c31c8637196d1aee86682a5032e1094011850523d610dc16c86a90c7236343868b5a8c73008c28396e4884b0a940cb84250676008c597963518110cee01182a50de20cea212c72100461bc415299a70a0e146c2338b67084a46a41bc924708b203f40a283c72d5e0e5497f9162884b008c37882a50676065c35d842501d645e434c86388d770b64011463980460d3c3f4883b0dee16ac5fe963516491096011834f0fce1aa478d433b8e42669c283851b08ce5b5419d86eb29b6048c2ce974f31b609fc8c380ff057a019c8ab84f70bf61092152c2a50c72311c31c80232ace282c1728651294e416a31cc6bb0046433409c8a570c7228ca35dd0cd23d610dc09c85050a0e008c16c86a9299236343f4870d075628e231cc2d9330517769bc99d6854b0d0c01186f1033a0cf4390815d0a36141c23384f725860f5c4b2952128b6193c8fb418985ca16b4bb299b88273008c17286a918e203cc26b8f1b027221cc9ef40238046217a078d2791851008e01180f10e36141c28d834324f2659ca098eb30166200a011c63901e2141c89380071896001c07880230c72062415280070bba001c92c8c4c854b05741a18721067a50848549525092611a418f823920023edc1528ff48c73001ca4f81888c6f02fc2828153069e1f943f39565283a1e7c5298d8d0d322eaa2eec2cb1411062601181888a7b3b542ee43d3aa3a40ec9c58100864b14140a9832723c61c3434c917901d646ba170c0fd2f65) (q (ReplayFast.packedGroup 6 0x54c69d8a5914325c8419482c70f5a4f2c3ed90c310761e742648167261203aca2691a906e10f6e04882a5141a0ac6a09819b16d10a961ed81b7101a03c40ab927902ea054c003831d182105e60038c99054a05e20bac51b2bde405c23b83210562141409186e302a6001c3a8898d0c62246c3d58175317d206e0a9816f000e046c0ce96f7143d20361ed81b701e2055c282800724f2203461480fb2956206c25a90cd190920360a980072ace2034648811b194d2036283829889370bbc17a82b88533141414c86a906422174496888b01d6489a158c5090dc6048c28d846708ee23f417782eb219a2654158433f867e12c21edc1b7021f001c0878c18863b1acc0bcd93d2615046e08d863528d6232c24d880d112e4f8a087c153000e49745fd409182f2024408783db165205e4048810f07b614bc098831d0eca2504c098333063a41341ac82db05be099c5d64941863a04c44ac831d01e604c449d8941020a3aea4a0c50f063a03cc197815d1d96653492b493b85be370228bc1310a2d0f6ea09831d026203cc1ed941312766514596493b863a0b7c826410f82f2024408787d291e304c4ce1476f80ea01cc5cd410f800e2ef43b7831b021e04c44788105026203cc1ed8ebb05be1fba478c131000e23c45de491b982a18d460748f1b36e04ac285851b0e3605744588339259257844a448958d7e04123b7c0f302620c6c1ed904d0c6704c416f90a887b70bc47dd40b1a1c624ea048c17901620f6c620863302f202c41ed8b290a5e310c38691f10836148418b832f02ba5d0c048812b0dc6668c37383018f260af2048c317112a0cbc0ae813b2e861c348f8841b08ce14840988fff058a224c4a68c0511fa143434f830118be02448d485db06f23e543b7928d12ca0092180c94d01e60c0463292c3132a5f8c0868699128249c244ac267209a224e16d82c5172d1e6e9d892708f27119c4b5463382f202c41ed8c41131e30fa28bc91b08350f6e1ed8517219a49e45ba8b7b01e604c45ac80752ace25a45af451787b618cc28b46b1862e52d2319d2790c662c648669567162a0c0458b4633a19a03cc0988317132e01d40398b0504ce41341ac82c5065a2c8228bc517163d163e18b87648a2f03cc09890cd16b601d418b899687b7066409883db2786106a268c6d330010f6e0cc9206816305e44c287d30162043a0aac4c30db60552058c007177a02c426881b7193a118c25c851718ae1b8c095896f12e204c408280f30a12163c22783d52dee0f6c9aa90d508da03040618025309a4d8a1edc44f000e49e465485090dc604ac4b789710a3604c464380750892365c689926507b5163e93c80071952324c31a88f08a2f145c0798007022a1b6c5ea87910f26486440f879f070e4bbc3a686311de649e464986351951134626881b687b702241ed862b27ad0c061c4830089a31c348f884cd800e3042058c0b102af001c60c40b18162001c5de812b026266dc233851b11fa055c9b08459248e46a435c9779297a156c1eb991687b7146c0ae89948603112407986350602126c93887910f264bdc3cf83db08250c06386940b0e9a13549ba889282af1b8c0958131336e0ce4ba7879a82ab18d41c484cc816306dc93c896711fa04c4cdb850708ce03cc28d800702ba433405890430e4a1c8c0aa81570c261934bbc8ed682af5bdc1ea844f02ba146c2a78397132a06042174155889e146c31886cf124212b44ca40b182ba1c34283851b000e02c46288c7d0db667e431a8443112622545299261281612345ea40b18e1a145c07980070986262c629895f12c2045436d8bd517e61e443c984d102aa055c90c881f1e360c043a6858f071a1a8435880b10c65262e03a813112d318d43288ed71e5e377a4b3d2790e1a145c079800712d2259c60281150db6433464184c324e22fcc3c8898b09a2486440f8c8f0e9a0e1c22793888f3723f4371812b0a0e119c28d815d0f3526164c28178932f3b2c7978dd6930b26144cb46e78dce09fc9a74997800e32c4657898f8d5203cc78d88730f264f824c5c5050f221e4c90c91f51e361d3439886a125c526160038c17278a30624bfc31d12b361043b24957889218e24a5c007182925262138311061e43dc11395230dda4c0a0bcc1790a5d24b6091918724921b9c34882b892534ae452c49038d6621720c8c333324614840c8480384ce35d4a9847ef800e305a3a8c6e30e1a1414091851b08ce11dc190875111261e7c8fa91b70d321a5c5d589850e0911de371812321ee119c28d82b9057a09fc2d0806708ed05e63f78179140a49ac59447ef82f21f4e0038c1285331aa414c47659a0e106a152c6b319310a6628292a4836f001c60d417982f20c5c0db89c503363d320dbc1991e9905e60789601021f001c59140f193fa001e0788007021e04c41a1816f034205e20c4c6ed1f8104e63009406800f1fbc003402391562322003c8032556200c078800702722ca2003c007021e0a9401141398e420cf40ae94210272147c0878023098a0b9445994070eca0d3c13d87e924c22f54087802305ca0d3c3f387d30fd203c460280f3199e0624a52829900d62e5c2d381b70425200e08780f1125a240c401491b820a03d476542a599be1ab4152490381e20d0c087813129f5200e08780f1161a310a1d6c1bf28c504e608780f10272) (ReplayFast.packedGroup 6 0x1c6c28d88810a8a0be409c41c3845a49e413a41759e9e070c024814e82d71d5c0e1412dab8254c2087c17502d6043c048822d3082106c07d831901660cfa087c12d053205d41b8816b021e024418e832d02a611dc20d92b9187d11de38d8319045a2d9c71980bb013e0274188431d81660242096c29902ea05ac087812d06325a44a854175821e310414c8153025a1c341b8847702ea043c048822d016611d492e95cd063a1a647f7846716ce143447e929b06ca18dc61e429985320dc223bc10f188202441b8810f025a145c14cc10f165249ac0b5417582ea0244096810f02d60dc423b815301660a6420d850302d21e749e5831d31aa31d218ec12d02a6200c0b54299821e31040ba88fd06e22d9c04880b302d604b4087847702a6141438684750dde4974ae686990f4e3fbc94d888d06ca180c61e4175812204b4087816b06e211dc0a980b302ea106c18e986b19cd05d6048812d021e05ac1b884770b1e339c0ba829918e916a69bc8f708b1f0244087812d0a2f16a461f4477832a2ca21b8c10f14090cfe71983db1d9505ae3e9810f825a0244087816b2ac6145a152c0b31c6505ae0b594d3054a49e4866956711760cfc1b8878714810dc60a9870d2b990cfe93c8a5502ea570c23a42a582a60a9423b841a854b47acab384370f0e29042d48a3e82d705acab1825b02d60cfcab1858f219a558c8f599452ace10dc152433faac6651493c89d082d7534c0b5841b2c2e49e40cc89d513a203ec386876c85631acc98b8a58854b274c4e48639139505ae2838f991389043e096809102d6043c1529639086e08b422c844f0562054c00381750f0e322c6298c7d2bfa49f2158c5dd05621afc0da8f8c854b043c15288891852054c003833e854b043c44480b3054a08b428d8e330e362202152c22d0bba0a9439d961907de58e2152c0b30a3608b438d88812ace142c00382a506e2058c3ce87a1019a4bdc41d88cb19221b4c8668c7d098216acc2286f486e3381c1488e2a854b02ccab38007054a323c05f843d06e21e8c3c580d886e302fc05981532e1e131cab286fc82eb054c9e583710f3a1324b87410f8e9a49e43a8810f02a6001c0ba8c1882f3039c9fa41758e1a57340bc410f82ae49e40ba810e8ea3001c514881b14491d36116831f000e38640788bc1045a0c7c2ee8b671f5202cc71983f7017641e404f98b488eb64f4377416b825a024400380f10ea205ac8fc9639032e10dc5a280b30a0603ec0b187a10f46205c3c5886524f22d2406e8459089e2d045a184b50c6a11d41d3981e82d71d44003816b169a2d1438694ab1206123c25a8883168248643a6863124f22d2431a9793168505ae93c81972dee05aa3a8c00712262c8a0b5c22d063e02cc003980d2096246c3288e30825b0244096816b188518de7ac8dff1a7202ec87190a08c0708b40e58f590c063ea46ba8e33209a220414997dc8c0708b41ab90e31c4a358c440427196ce09c20b5c1b729a605aa1edd38b27e905ae0db83db02d6297412dc31912b105ae0db80b302a6141412d841b22fa1acc0b587a1102e3c148668a3884b708b4283825b0d325864a9193791f190f6e0db83db0a2f145c2c7c3190ec9145e285822d063202cc1e98e3287b7296c52e86a904b61b248be81051db1096ec83863714ad04b60db8a0d24d62cc2048c0910a5d044e44698c48123145c048811304b60f6c09681310b1e25fc620458f8a2e0244089825b07b604b46208c3f01e646fcb4445178122044c12d83db025a04c40a995051b5e21d43e6841b0f4e223442e8699187e0c844c19690825b180c09683170a2d04b60798131025a25fc18b81311d9640147ca816f018a3994ab3971a825b659c28381312a7a104462580f30b1e04c416f9689025a1a6419084251811180e09881532a0a21d420d87a70a0e223442e86992a460c5c81f828920990f6e048811304b6310c1ed9967189d0f6e07981532a0a21d420d879d0f42141c0669261022249c4a358c272d9e30c212dc09102261f4c12d83db026205bcce1815687b7001ca828c1084b704c40b78766825b04440a988870eee132499341138a5e096c1ed812d0122180c6218751065a1f6c18b966b065a048cc6e827f0dc60af4ba18153187a310408d8c2b0226200e18e841a8227147409186e308ce31a45b3845702260eba3edc32d0dc6048c15e83171ae6200c5ec460387b6096c096809118861eb4c2086028f5b054cc818c028c07106c07d858f1805096e297812d187e0f6c048825b2dbe106a12dc3db012204b43a88c3f0f5a0cb43ed98c911621c6c28783172e860b84091880d04ce0624008861921961b0c12d80b10ab613cc8ab82272f7244cc0ea807d0c06457425591010ca211341e3480d97160b7482647db8f5a310c61f829982a6310428682988f5b0c5c8268c3f058e300a3a8c12d1409163e0a9837127961e7497743db8fa604b6413812c86e30ca4a1e433fa572305a15fc007181d0ac6cc39446854b4334641412d81220a941ed82b1054a04b4a09858f1416141c28d8317057e1b8c196835904ce24648668916857f218c0a9956724f2284408d8c04825b0a944f48a0b02a611dc20d8371062e0cb428285072a7a1044233851b084a1a6442e888b0f4a059c075918723522064347868d04fe0afc096833e88ef0c744944371a9a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ab8433fa0f207447d482311fd608d4719856b1bae08b483d885520ea3f842c58659067e39941fd83f120de5ebc33e876c87f7375c3ea9066867f41d4719809f045615042ff86011ae601842fc88512e16560419c815d209a4b0c187850d07f6237c19f906720fa63e4c72485583a208b483c82311fd608d4719809f203208ac2a985490a8206cc83d8d731aea460410195d51cca1fc40ef914b2cea019c839867b20de103c54d41d1a0f641e42f4901903a241d42c5865911f6213c3e58829117621546eb89131f8e245c7f591832b4218ec7328097081a015ca8c8e32922f081c11b885b16f9244e01f82071ae635d488f8feb2306399442b9685120756f409185a090ab22ec83d88fb10aa1e04429911b109e1f049419067120620dc7e34903a03207ec88f91191fd609247198097005202d245dd07b11f621543c088530f72213c3e587c120323ea40c38dd711763fac8c18e6511e238cc4658fc703d6626a478c03122c1232e10080572a325e4cb2048bb91f6214c3dc8fa9030e375c42787c10cb217a480c88bb1f8e07acc6f959d1c66399411d8f0691773ea40c38dd7203208048ce88031c661d949284803847652620e8d07903a2200cc3b8dd6900740644868e33005222ec104911f046e3f1c40d8b7c83a341e483d90191f5207446eb87f71c6600c440188bbb2163faa458d1230169200e7d4901920f641e40e88dd70fee38cc01889551006399404a80b50efe1ee4c7f98de9007083402b80a52d3e17e4bc995c50116023c9eb867b23ae09da3fbc20d1f5215ac2f488931fd622c47e385910fee3994c7f914e8fef15ac02b964110060e7c1e0906f20ce1f4401c87f706e522c68c088751cca41bc8c1910f0fa1224e01d90ee83a33ea42b5907b112638cc0e88fc72032460444bc0cf1cc9224e2b5907b203222347f587511f8e074602981e90b2245b40e84751a30239948c187cf0f721d4412c488da03208ec54646638cc6419a444cf071cc9221e02b808a8eef0f0c3bb47c997d61f2240bc81720bd21d602d820510051f56c4392832f321f52435cfc710b707bc826482783f2413240dc1ed20991dde3378776902f0bf481f480d8aca41bc732907b0cba103c2f790bd10b621243b2858b125616dc7e3839f0402627a401c03b1ab91f6e29f81de8fab1964acf47d38afe092cb0747cd846e4eca3d1c8fb20f51e6e1d183728eef164c105934a8c6f025c04a86371fd51db62078ada8ecf1b4c14e476583ea41323a8c1f320991d3613b83551cfd1bf6833888f20dd1b0e10382090a2d18deac28e648c671b6cb284603884643aa2d9cd6d0b65163ebc08ac68a2f621c83a44d1ab922a9a23bca1d00ee2772212c425139201dc4e0442580e63a121e9c0bf15350dc6b9189ba860356a47e342f1817e2aea152d04d1f5263fc0f995a91bad0a6e2a185510c5d0a6603a84c3266249843cd41398a0a5b8a089c101309e5a3a087c22d04e90246048810f026201b40798ecb1f2a08b49e982a481af1434a8e406d81ae0c64048811301ae043c14c806d08365414620406d88ce024408780d702260a64116832d324603cc098813905b60dc437187030e0e23d434c8301084a5c7414d83570412080c7448d39056a0bc423e82f505e601b46fe429b8dc61c0c116832d32463ac4178829b07a627bc2fb8e20884b2ebc5848bb102a647ba180c6e30e061ae419699230a4204accd1815d06010dc6048810f01ae044c09c829921b6043a178cf95065a010ccfb810122965a9214cc0f302620a6420d810505e24a5a14cc22d0a3603cc09884670a0e177414c82db05be481c8f583571d623e549e983710dc61c1c47a83d30cea18bccca85f705ea3f741428f8487a708b4700837f85e643621b8c22d0bba361c1969923082249e4866842528ba3cbc34c821716162edc23a8bb886775cec036411381ae0c64089429bafd2535c38441138676024408780d7053603cc1b882c5112631dc63a870d0eda02cc602816328621e9c089437181ae04e609c8f428677043c04880d7053624ec048822d021e03cc09880b31d8638ac7ca93d2853704c414d810529de03cc178c3571d610a6e098920706ae08b428380b307a6389214cc50721e604e61ab900a81af043c04881390fa608b418f871b01e604c428580d723f20bc40828d19033a070e095849481af070c06b822d11e20c7a06bc22d063e142c38d80f30262001ca4892c90672057409580bd320a0a6c16d82df0dce2e840c480b302c61e843d188170f160a6466f889f122a0dac34c80d710d6329a06bc0b3000e1194aee80d70892324403596c319090a660ae871b0672641428594910a3608b4233940705321b0c195429ba59202f407980070536337c26880b302c61e849308817026a227c035807506d63214b61929d19225774653429b82ba1c6c19c99050256142ca48851b01e604c411684671162501c14c86990d860cec13d829b0faa0c763d28dbe8533057419c95230c020c520e1c22d063e001c65782df000e25d44b9850b0a3603cc09880b31e7a058cc358b4f0f42327c19c815d025620ec930846711624f8409a869900ea548c644837f067504e6048810f0fa608b418f850b0a361c6c0798131027247e4b1c819d02ba1ad40828d1909ee0f940598dec827303cc0988633038654bc11685dd063e) (q (ReplayFast.packedGroup 6 0x8b47f585ed229e183c732885300ae2124045839f0b6d0c06ad48fc7040e19cc1808e650d463fac3c0c5ed0466453a351c23704e50c063398423102a649c13b833702b500a606f907506023f1c80c809320f2000471988972032024c83c80df20ea00047198029000a1f347f586a30efe1dac41b4301a032024c83c80df20ea0004719800503f6563444b400581be41d404990191f5200147f081eb0601001680c809320f2037c83a80011c6600c411a98df0f6a1ef43e0878111e202d47f58005012a39943bd906f01aa375c7a695a9116a3f1c82f93710f370a8c826477b8ce6205430199270b364fca000c001104e1d966eb95a910d500060008fa9049206a47f5855f0eca375cad482071f8e446483382730cae19cc83783a3013222223b2c0011f5209243ad8fc70ef61d94837477b87e21da676e90668ecb239c42387f525064de4833475b83f6563473280d3126209ca000c1a91fd617b411883bd1bae56a47e381eb2b523f1c2c681a91fd608c42f6855f229e399402b9519084641bc32f860f109e214c3e087b9109222142da800133124dc21dec55f030e1ef43df87f90ee24a0c30790670cbe0dde1f8906e81bf41e404990190ce2164c06f8fc706c638cc1bb83bd0e861d9480c809303ca15e43ad8feb0466025c01488b0877b0ddc80c82a501250dde80c809301be3f1c1b18e330b2619c483c83771f5215e410487430eb63fac1de87659bae1ddc1e08404877b00a41de877f0d451d6e11b85fd28a91a8e04b823301690ef61cf911b0eb6035483383bd20dd0dde80c809301be3f1c1b18e330b2619c483c82350062637c3de878111e202d47f5809521d63994211908120de101406a95771bad0d8e83c890d054a24347d481a91fd608c42b585930ce20d8c732853b0f6a09640dd8dd720ce08341e0959686c724347d48671209a088c6eb820d0076015cb51808716fa09dc0ca8e7e844756243da87c10357014c7a688b520be0a8c0e641a98bfa200a06fc0930b2640643388d731aea080c68181df00ce0194839801f0dd654c2049d01920f606ac04987d31bae037c83a81a91f8e07c40e88e331dba419c10dc3ef01aa41ba0e8c58b1bae0fdc1fe906f20ce621c32e856313124a0a0d4d0190356024c3e98dd7049607ec4808e3301aa1a8c83740ef84361f0c40d95aa81bf024c0d59019049663da049c1ab20f640647d4809303a241d41118fc701be3994ac28feb045e38cc1fb83fd0b4641bc83387f90cba0e8c425898681bf3ea40e8907504463f1c0f581a9035641ec80c80552b3a1f0c3fa85a31c6618dc018859501a241bc7a683ef20ce0d8c1bb876908de037c077892f1d95168e2b283f707fa41bc83380390f35088e83d81d120ea162c7d48565012606ac80c82231fd608bc71983f707fa41bc833865d00720e8c1b987f30ff220a442588e90b6e39944658fe08447074483a8fa9044606ac83d90192b0a3994a3e86011c66165410095bf0b4610d4351906f081e1d9454046a38cf209ca2cac0cf1bad07460498fa9044606ac83d90190cee07447e385951fd608bc71983f707fa41bc833860d1bae198e10682728c1b15c401c81e900a60e94c2495988b2b40640d595851cca183471986771ae635d406780d11bae41bc7a6820d078625ec047969902861654988460da8fa06aa0e8c5730cee35cc6ba9181040616646fa8e652f2600dc0e88feb045e38cc1fb906f01a6375cc8f8cf926b2048c83941d1a312166410181b10ae619dc2fb92452b6257548e4869681273ea40d5860d20ea15940498feb03a23f1c0f586631c661a6e47894df2b05198e1fb83fd0cc641ba0e8c1ab0d36375c83d85ef044640640e883f7119600ec40680ba8d37061c3de87810ff223c4941869a81273ea43068223012606aa34dd0670d130ff471940939f5241d42b2947d027a38cc0498031016a1dfc3dc8765213118367d482230356406433b860d0d12079413941d19c6618dc0e846899fd641ec5be820d0406375c7e381032b5638cc3e183fd0f6e06ec833460da0323ea4111860d12aa0834721460d83564064ac28e651bae22342aec0cf1c65088e0d5907b203208b4128823d1c663fac31b85ef03a3642447841aba0f6406483c81d1045a088c0d58feb046240e47d441ab845a41e434482071a82583c88f911920ea15042ae85831f8e419c8b9907d06c6399402a885b035619642c585e92b3264743e1883d104a1a6c3064689a0f23ea411a88931c650cfe02a856b0bd256643e1833f20ce1f541f8865b20dd0cfe3fa859103520d8c1bb882508de1a8c344923120f9088e0e8822d20f641e480c8dd7067e1dec7f582331c66243483a855f0cb2088c41383fa8447243483a911907e207ec8378fc70752088a3bdcdd720f2406488f8fc70ef641d42af81f126f20fea3bdd019121a082488c84050cf609ca19fcdd703a208b483d90790bd23ea42b582351c660cfc7e381e90ef641d432c885187f61f561f892e720de0c94732477ba0f207441188feb046a38cc116876d813e35cc6ba904d05260a14148907d207e3b2c2ba869121360c1c18481b30c0208ac00884f70a924f9428688de8aa735d46b992e7013e41342a9906f20f2419c44783a50ff64f4c3bd802b1d95154e8b985530aa215242a086010366027c33d83f504ea0c0c195835b0176) (ReplayFast.packedGroup 6 0x102c2af81e504d2000483d85e910a106ae0d59018860319bc29d41ab9f8e00140039079006a0794104820d1f52375c82681ab1c6608d4c6f8bbd0f6a09a413187c1019e399406a906f0a7641ec8ba905f19f63d320d5c1ab0cae0c047f5823b04e90c0601a8fc7060241e41048fa90ad641341068dd703ca08c4111430184123ea41068dd720f2079473282591fd608ec3b64259846209620d5c0ad1f8e00d41068dd700a6001400381ab1cca0c040ad84ff06c655b4bdf84412f26323a180c09b041a375c1048005000e41e40f282690cf62ef4a2793d30aa6011c18041ab806a3f1c83c81e5081619ec338906f035641ea011c0452716008a3adc09f048252ea331c663201d14e61d3853925051d66124947a8e9b1c54a8346fd81662a82361c249297514ee2c9860284b314ec3da82588bbf37dc0678e4a8b13162471680cf1cc5162606a80d31bc9102e4a58aa086031f0c361875b0fc60e944479037005500d601a901885d300fc94f41c78dfe4d440e341cd845a02ea02ec05d07e500d641e8301106e00d47198fc720f200141749391045a08dc0e68feb1bae17b401f840b1cfe52a41aa904d05462e0494f8eb88817375c0028007173e2e74aa7844b107241bc3c7877701b6425c83a42e9907a0c043788837000a001c01a8e331f8e41e46b98fa9046a637c5be87b50f76098c3e087df04ee1d3473f905f209a45d4151907b05d224f42fe813105260a441428e65033e657c83e8ecb207e0604326865108ae3bf2180c837006a20f42c48e331f8e41e40029391045a08dc7f585ed039a375c205803f20ea16348a78e6500ae022c1cf875920f60c04837865f1719073611b8feb012e08b402982771cfe52a482682a3268644ac0e645899f8e20dc01a8e3320f23ea411a8b7d04c6637c3da87c10f7a1fe441e85891bae09dc3a68e7f20be41348ba82a320f624f47328da100ae0294ab880c52ad64f5cb42458996fa3ea42b58fc700a61d3482f904d22ea0a8c83d890926e224f42c490751cca177c30185770df920f601a88371c66001441e8005000e2e0a41ec26b272120de7e398ff1036375c82681ef30ee41d2205c5792d32102c2f2999120de41ec1e08feb0cb621b48334777807e1ddc1e184610116221cb3a48298f361d123fbc43508c11e6e27093f88ed7138ca1a4279823e064a01ac7f7006a08ec139421f8a22506a0adcca1000e2baa01ac7f7015a001483c8fc71fd617b401a827304923ea43a6821f017a056c5c584ff226a55b20adc1e903d6375c83a815b2c820d8cbc9421f9f8e417c124822d1cca087c3e7876b31fe1e6c49e40359f8e00140568279045a09247d498ff000e2e7c5ce84ff089655b4878853b006a1ed444247f78fee3f1c0d4907b20f2027c11d94bb01763ea4023803b0ad6419c6eb81e907f641d433d860d20dd1fde3fb8fc704924464833890d20ea41e4a5d80011dba19f46eb845b313d1fde3fb867120f22096000907487d30fa48b247f78fee09ac83c8feb1f5208c472147f7800a41e47e38feb1f5241ec0038231170607a40f58dd70fee41d2406cc130feb001c54f47f380ca41ca3f1ce9d1d2208c476347c39fbe411c1188f8e8393161402681c904d2072a3b2c7650f8641140f38fa08fab374c6c280d11b151d6e3ad90648fa71f4c83183a91ba11f4e1d183a51ba91f0e3e187648d871b0c83547cd915e23fc16d8a268f8707bc0f58f8e8f6f3d644c8477f8b1a15942da95152b051df6b20845531211d967e28f6903ea3efa3adcf9d04623f92361cfe704623e7a351c1d31cb119ae2fe940c8cc7034c72c45b7937e01d456a45a3828612c22c8c6b90e0515c62868ed48ac7152cc95440b8af244f21f9c52132e50dce955840a843700fcaef41d387a6298a049c045009a1022043c0c70126450a02cc059010d071e0459253011d06ae2f483248127017c063403980ea331a018c57100720dccbcc8986805b15ac88b8258805316443f195aa800b4064049800500521f4c125857f1bae63dc83a802d03ca07c40e38fc70012569a016d019000a00a43e98dd7005a38cc10d901901260014014824b0fa6375cc7b90750eb61da47e3402d8fa6375c1fe890d1202419c83a81fb0d86158c01792831f8e41343f987f90ff6014c2c681d28053024c80c82a51f52001404990190052375c016906f03563fac1f98e33006208bc478877f0f7242640dd856520ce41d410683c122b50fcead48fc71f5209441f98e650b6e41d42c685a330de442a2dbc66d0cc50fce1288f068357001480c958528fa39940688e32805b001404990191ae635d41f783f707e6419c719802d1fd608bc47894df037500b62f8866d047a45ec38d8721003e18ba014cfa92032001403585b71f8e00a4837866b1fd600b4719822f11e21dfc3be876b0a7606aa016c02d07fa419c2b883a506e61fcc3e080d3035739940d5904c8cd7001480c958528fa037a014c06b1f5200141f783f720ce38cc2b880291fd608bc47894df2b1100a600283f71c664064ac280288b6f01ac04980050be24064336859f12ee19341ea85b72b0e4aac0f145b7800a024c1fb866b01bf38cc014c5951cc90016049901901be41d400280290ec900160029019012641e406f9075000238cc2af80291bae56a4103803f1f8e1634180906f080a197c2c291193322))) (q (ReplayFast.packedGroup 6 0x3fac11081d183a238ca110c1f1000218dc08182211f5208b488c876881df375c0f883bd074a0004211827308c20fbc116824b073e419c44d8fa8809f40640158dd71f8e00041de95851fd6013c83d85ef044641bc1b28e330c6e03ba1b2c00112020944a278fa9008e18348334223800256147f583f71c66040c7d4824b04e5013e00085731bae55cc1568e0b1036108c1118365009e241c77b437386e616d2156c59312ed00ae7e38dd7000a00040f283bd203256147f5802b20ea0ab483d840f1c6618dc0598220881f074400042ad9bae0ef480c802b20ea00041338fc7055a0e9683780011dba419c1fe80d51c650ab6c9388150846624c95d897680570004ac28feb04ce07947e38053041241347d482ad20f656ac08187c71c661de404d93d307fa0fdc765906720de0e9401542ad855a2fbc70543bd9cca375c2da8e651bae0dce00083f70ab90d8e0fd833f8496554a19ac5f10b3e193419a816c83531f4c0d442a58be2463a12ccca7000e2bca111c5f10b26456c327842b078d087e28f8302835341a46e983a720c1056e2fb815a8027004c35e415b8e3645ea06fc5d70baa022a01ac6b70e2d00b62bd94b2800300d4000802d223e4062016d0191f52000401a802d02b6167c06f826704da0dcc8d140dfa0f200040ad81a91c6600d42cf82011bae080c83a80df2346162444b415b806a080c83a907920f619642f481e50002056c9288e3282b708ec10f40df83ca00140038269043e06ac5de402d806a000401695a92b1a06a406f402d80023ea483c907b005a0cfc0ad90750cb22e341358b7d043e06aa0adc035000241e46ba8d7323022554aea8e651bae056c1d48541100615720adc26b02b62df40d5c2351c6500b60028007067e2e0a000d019000200b432b8feb20f235d46b9803503f606ac83d95a92b1a375c1b18e6520ea09644138b7d049215720d5c1fb0cae35d46b9865906c641d2000d019005a195c83c80350356080c10090751bae196432f907b20de000471980cf1cca108c4a741ab9fd641e47d48231006a0a9419f8b7d04c6088c83d81ab1049088e0168feb20f2088c01a433f9f520cfc01a42a5805a195c13b42238462196432d907520de21d43a88dd6805b00d4111840f044641e47f585ed006a3ea4118901903ca08040168dd68447088c80c4259846600047194223806a41e47f582a5077a088c5c68d751ae641341b1907503f209646eb43638af20ea4aea42238bda09ac88c8be706c6088c83390751bae38ccc2385690466451a1ded019054a3fac7d49079046200d41de833f17190ef61358b7d067f41340f981f5067d0a9601a82a5077a103e0fd9018877b0a9483c8feb0bda001400380351f5208c45de826304ba080c1009075077a375a152c2a520310cfe83a95bb1bad0a961528035081e167cad4958d03be0774732806700ca41346eb8005000e35d46b985eb173e0cfc29d45eb9bae19cc2dac0d320dd103e1528feb000a001c2078c148a7707e483a440fa09a41ec83c85ed006a17ac7198233081e1bc43db8dd70a7641d42af858b03f24f042da453ba30219ec29d440f800a001c8268d751ae600d4207907504b2375c0fc8b82881f41ec00280070b32460433d85790bc6399483790d3081e303a2f5c24904dd0a9683c8feb0bda001400380351f5208c45de825d0bd656a46eb82a5005917ae00280071fd641e47d48231177a0974131856b0bda00d4307907b20f208c442788530f961ee48c18e65230209dc83a867d0efa061c6eb45df8d1a59822cac6631b8d1626955816c8aa7177c6d2453b8b121f521fdd3e728750ea62cc95b900ce1fca1bbc53f0a82574c0ef436383f6583c29f95be84b3096410d433f8af241ca12cc9032b7d088e36195db00261f6a0d5c203230219c46819831003e194486a913e82b7080cadc809980123bfa01ac03520310156116822a806b056c7e39079006a079413381ab20ea02647f5821f1c66088c32c865f20f641bc3bd8e6500aa3ea4103859480ab01542c681e52a1e637a111c1e504ce087c719826d0dfa2f1a10fc55f234a43bc83d804700760fea04ccfc70b1a099c13681e50132196432f907b20de41340008e3304661e047329927102a412419b905f05462eea04cc55f04ce09b40f28bc7046208cc7d48e33040e01141bb944f013239920d5c15b006a099c7e3907903ca08241068fa91bae41342b5821f1fd606ac719823531be033c3da8e650f824ecc83d88a522ea0a8440b421f8ad608c412c82231cc906ae0299079234a087c83d8553067e39920add01920f206ac83a8fc70b1a0014003803503ca0d8c71983a9040e3ea4826823531be2ef43da826904c61f040ad86590cbe41ec8378da12b3639920add8df0f7e1dc411a855f0efe056c37992510c2217ac8e943a986c638cc7e381ab20ea163483c803503ca375c1d4853b0cae196432f907b20de1db47f587811cca2054c9099268edb195c11b82748a770014003853b1fd608dc0598bbc8a7700140038233177a09a420543a986c638cc0d59075000a001c7e39079006a07947d4823531be2ef43df82630ee220ac06788e71cca41bc3bd87a286c706ac83a8005000e41e401a8363040e00ec8778fa91fd608c45de8269000241ec32c840a86ef375cc4383a906ed0d8e83a8fc706c61964000907a86c7) (q (ReplayFast.packedGroup 6 0x4143648ec0854f03d4153881d0f4e4b4c0b1815301660c5c58d42a781ea24549fe95ed05a6331a0e8c0ef022b148c03640ef935a2a8c93c808901de045454d9403087a07445388cb90bce21e4b63983114c90456044927901de14247cc811515b62b7c36982df10f5045608a8a7103a30b7ca0241158b560a9c3a98a7681df433454c4089aace0224ce180ef01e203bc0038c1701de001c93c808903a24d5c1568115181e11240038cb9100e1dd4a738bfa822b001c3558114855b03bc00390cd1819088e003996711ae4b220e8c6d901dd045603a800732ce2ef4059932881df49e404490cd022a2aec55c89b115862b04077843d197201d41538807158e1dd49ab868b1551045608a99c3011104564d6811524f20d8c86691eb03a210dc28482e52dca102a0e8c4370a122b3c5688ac905ca0d3c3f287e92a5a2aac2768ad51e5661fa08ac9ad011249e41118bc1086e43341b18a2f05ca130c08a81d10d5a1d9c3074223a19a2b4456582e5069e1fa441d92610779074657182a715d104561728adb15be1b4c43d4089aace0222077cab913622b0c55d8ac10cc6299a044c5090a6a03bc39092ab24f2022428490cd0a364fcc0ae8fa723ee128436886e909ee02f42988603079e10dc23482ad2a4a088c08a8a25144e28745148a1f2f2a20249d4411588c612e40e88c851922315428a83892752045424e41d183a2324c643838f18ad0ab655c89b115862b048cd8aa8853b11241a7887b0b56125c3f44089800e03bc86692ab01122b444dd8ab3059610aa044c0ef24f232ec86692ab000e02244dc89b3135e0dc426086fa811343349558089000e0a741568a70853b0b9495580070a1243347d391f727e61b4437485310c0611a414e95250ed10a7617284c50d4e0a72044c00715a626f403a808881df559c0778523056e024456342b7856e03bc291841501222b0a20ad0cd0a46024455c89b115760a9c56042b781de11748f582232742067486682b7158e32c46578a2b1912325428186a725524abc07a8075087a0e248f284d51026045497b8c591e56105215bc0ef08ba47ac15b86d98a46024215bc22313624a2c56240efaace49e486680ef086e0adc307c00715aa26fc57d8adf15ee32e417292e5100d0ade866800724f21d445518007219a0adc4dc89b312ae26d215bc6d305ca1314354829c81df433493c91eb000e0adc0778748856f001c3a8806b01de2b544df8afb15d22b7c57b86d92a7103be003875101de183c57240ef800e1b4c07782b705ca1da6571887b15951d4657a8af915fa2b4c4de82a715b91d2656a89bf28be2b7a38bc0bf1cbd1c4e803999b1c2d1bf607b9952892b3f4c2a240ef800e26dc16c80ee81130b940038ab5069e4bac345405d8e1a1252009c50724da119c0ae851b11fa433434f801300ba022236cc43b24fd04ce28281328d8758842d1463994ee29ac31c8a688d7b2d140038a6c8d3b0b7c34e44c7898e46da355c2df14491a761638a188c1f183c57c4689af9642a2331c5ab0ea518de3288dac8c230b7c4df460f93764a2c57d460d9236306a19dc467067517ae221956510e24f7c37b86591021178e3d588730dee4f7c2d58b4118fa054ca3545b58c0213da2c4c60b0166401c1fb8e168ae701d45ab440fadaa4b24318939a855b0ab4003834302620b940ce8cbb069e4d343f48a6926624984207456986465962156c00706860ab44dd455d8582001c08a9295219a2b5229dc15d000e237446d85090a364cfc09592c9137e02f416b834f0fce1fac2dd878b27fa2ba423388fd219a265456a8cdd15bd125619c812b000e47c454e846731ba0bdc24a4501800e5fd454a44b789861b62215c1152e224a521d5c83b0b5611241d594110ded0a96193800711aa234c57986d305b20d3c87c90fb240a4ccc3f2869d0d561c4c2c582a5107e02fcc9d440f85ca103a1dec6ad0779103e2d5807508920ec21dec0f732b10e960cb941e86ef0a0418a4373800e2a9a1b2c0d51bc50d8e0038aa2866b0c9c53142ad800e32ec4d342a5864e593a111ccdf10bd08860038a9483e3001c4d641d18d4e1d220c0c0271b5505b60038a788207001c54c40ef8a021a9c25b9622800b00146f380d51ccd001606980cf1c6d000680c8001005609da000c02b1bae0014003800101de040c83797bf01aa1a241e6410381de41d480c80011bae00ac002800707ee38cc0598bbd04963ea40c387bd0ff24a0c1f7906681df375c80c83731cca00ac00080ef20de03547a68e33034e068c0c0825101364f4c0a540ef84123ea46eb83731cca46047e380012b0a3fac1fb8e33020641ec21182ac8057375c000802b203203bc336867904da19dc135907b20de41d40b68b7d03e256141b18feb1f5208bc0e841f181a639920b6d019000203bc33b9075104e375a077d0190056375c6ba8d73000203bc0b68feb077a56348c0836320f641d47d485ef04e608b412881871c661ed431b8be882db17dc11e83770c5e14440ad40efa03200ac6eb80050002079410181fb20ea3ea41de95851fd603bc83d840f0bde38cc31b80b322e2061a077c00102da0a9419a982e809f0e7c2f1402b9bae00047e3802b203219b433c826d0cee41ec837907501a63994ac28feb04420d94719402b9f8e375c000802b2032013c83a81f101de41ec1b98e652b0a) (ReplayFast.packedGroup 6 0xb2e57d815517ed0b267898dff1de223e47af42c59d5a406c238902e856f12ccada42ad836a06cc23442a7836652e443f42a589fa203a14ec079088a16bc1d9429988ce54c212cc0112849088e008924e83e3004c3fa41d1a4420d3a0aac50502a905de28287d72e0505a61ab8f6282cf009c7af4155aa9e20bc3cf91f50c0d04ce0038bfa822b45bc16482cd150d03d6964936681db19ec38440bf9d123d247b140af86d60a62009c0bf000e004cab394d3181e433400994d30a12449cab380bf01ea1c840038531086e146c05786df32be571c17780ed02a61e1c51d9665177a1264246996727d2321c1e78da909ee119c63f40afa19a004ca698509224e49e4ab380af017e03d439081152556001c2988437190a2d2c62a81530f0e07c408c8a3b177a1e7436886e532ce404c65684b50a0a337c0b380eb30b904560038ca71692320c64786df1461043637180f982460aea07ac115017d03b614e80bf8026534c54b80ed25560434ab380bf155a046419183d30f6205da05fc0ed021a02bc28480130a6210dc93c94d3219a02fc0f887e5255603d4c97995e81eb2acc191834a817f02fc39092ab04b22b3c60286df023228ec26a93e881db004ca698a97021a004cab3927929a62a6c205967b154d02be11180af01ea0a9428480130a6210dcab3927929a6433428d800702a61c540e886f1216e659c5de80b30f0e31f495c85ab054e30a2057c0f5054a088c28480130a6210dcab39279224e534c86682ad0e424aac0a98519000e1bc40aa8c9318fa257c4b0978518a61414b1986a9098216ac2f181190daa30a437b8a130f3e04cc78d8871099e1c3c38881690c1203b407c881f015e0e2c1c6937e82ab4aac0f88871110602fc0a98007056e13042d58a3b02aa1b4462b86a90de90ade0a98007190e314428286a9058e1cbc39684d30bd50ab607a82a50446001c28480130a6210dcab3927929a643340e8cc83191e02fc0aa81d0854f3acc13a8e1e854b03d414ec0070026142489394d31645088e08a80f482ab0e24260851902321b5441093a281eb03d400994d3152d03d628480130a6210dcab39279224e433407a815514c6433416c834f0fca4aac0f88ac9069a2ab20f8d3872a6e63c20aaca71159e2b6c0aa81d1a55630120aac4c1017e4fc207ac509002614c421b956724f2449c86680f503a20b641a787e910760554369967b250e2b220e8d0cd0a12004c89392792ace14c421b80f50de20a9457b415587562b52086c0130a12449c53140f58c7229c2077caf9000e32b2044cb4d000e29d202ec07509860b9414e40138a12433404492790a62559c879801303320d5c18c835300ba10dc01b87330db2269c4df89b5136626e44de86350e1a02fca0c88a90236220c36884cb2fb61c0a02ec08900261424879835324f24334ab3803706ae1ccc08a8509011243cc009835324f24334ab3803706ae1ccc18c81990a6210dc02e80ef01ea043456f8aad14d60b14194904e821b01d408682c52015043655b8a4714c903d656d8a71180a0b14a0240ef80ba49f437186990e0e169c0778a9b00ea130c1c48753263229dc53a87fd0ffe18d497b91f5098e104a077cadb0ea629c202ecad315922b545348acf0e1a18d405f94190236483444184cb15564dec8db40138a120224879819d3282142404490f3033a14c421b956724f24334009805d03e226c450e8a1f144a28ac28a83890c6a03bc50786db32ce057435a941314423c840598463096a058c3ce92f7103e106408688b727ed03beab3805d002607c450f9279144a28ac31a90cd143a26c428490f3033a14c421b8223259229243c2405d822a2a5c0098509011243cc0ce9567219a017407a86b501de2b5455b9747096d03be0778075199a653c55782d70df903d6044801300ba1424879819d0a1214c421b9567219a1ad496480bd01ea2b7c56a85b72e8e0b5c97c40f581ea2b2456b82d7069e01d437e40f5b0fe1f94ca7405da4f2102a009c523002601b44d640138a4601b4284808921e606740ae9567006e14c421b9279219a146c07a805d158e163c5628abb1572231c38680752516055442f8aa908ce23f4009812b1332377a02ed56700ba074455b82d72e2215720e8c50115ba11cc55a405da59202f42848531086e559c866805d0a762bf202ec05d15a62b748f98cdc81eb49e455040ef95722b242398aaa8113559c0448509219a03bc07a81d1147e28d408a83192806274c0a98a590a0a1c849be8a3b333e285c372841b0232461ca3580eb2365074607a80ef0112142486681d123d6481c22e819906ae0c641a981150e424df43af87610dd21b9429e91871f2a401479780c7054e0c5c2ee82172b9e36f44c989e11ed61622153ca55146e29044ea869d0b561c5a0e8c0ef0112106c1a18509062e43cc852866081eb0ab404481d1280603bc28490cd01ea47ac903843706320d4c62585050e424df43af876129361b443728631230e03ac79782a702a6059c3ce87a1283249849388cb2854f526c5ab8b5d0ae61ea459d84c324e21454162879119ee207a07ac2ad01120744a0180ef219a106c25c80f50e4e0a9c6d48b5c81eb03bc044841b01ea0ab40e89403219a0c646638cd505a62de2156c089055a481c1ab81d101de1c8416f83170a36504c44080b31c2d0ab604483190836)))) (q (q (ReplayFast.packedGroup 6 0xa6407f99348beb096c0038c19096652aa2dec25b036d04ce12d80071836096c205825b000e04cc2b984670db602bc0ae811f2a9e20b40088c1924324f8c2ae850d11fa13222b9c0071822257460c4133800e02bc12d81330de2047c29085730dc649f49928339057a15d49198299040a228cc07814b21c6070e23e81c28b6f0bfc22d850d06f2491c1b484032de667644404597af4a49ca2c8c4472f8115ceaf7896c8857096c3f7413384b604ca20bd55b1e690d86627974118150cde7a18f3505423c0a16fc1c71db50a7632c902284b749ac05740a38022028a09dcdbf177902be00380af0276482412d84bf0b6d096e29180af29f504ee07880af827602bcc4984bf241220c49308bd504b6302409d9209105e1e7c07980af066e657c25f883124c22f5412d8dbf0e420a740ae86a532b637145eb83170c710a7619b94f10ec219144b2963f0ae5096ec1880af827648244189261097e2f54079883b015e0a7412d82df0a1e301ca4393e085bf48244189261097e2f5420d9667180d0a7619980af0632057438d830f04fe0c44ba1813b02560a7416f82270856062420b841b020a0d8434c88e5037e134e00880b088570ccc0ae80af06321c6c188813b053a0b7c113830f04fe4b24ba1812b0a4210ac20d850f082e109c37690f488574824418926101e62d9441785bb1b3e2e3a16fc3330632057438d83112592029416f4417882e143c30c85f50ab50b7e2908601027a08aca03950d0e810a76c09841b26f60d8210dc06110ae56e4a844135a862175c136965f0b06072c9db800903c6580a092c0731d0502be0578c4f015e04ec904883124c220bc3cf812501e636fc5b28bcb065e0c5cba1826b241220c493084bf17aa03cc0ae8c0900222e4409584d30312312c37382df016204d42e781bf17bd0496057813b241220bc3cf80f31b7e2f2c18b883124c212fc5ea882d09fe302462392c9017a251461780c30182049421582671979049609d92091062498425f8bd5181204ac008832f062e5d0c998882f0b766374371859104fa0af420d8105004a0d8444f869906d6239410d81bd2b722e449b9829d184902be09d80af32b61a94a828699083631341978124815f04ec904883124c220bc8fa879f105a4bdc25f84ff0b2e03cc5ea995b0d4a54146df97df02c61a8420d80ad015e195c34c815d002224e449b8935180e491c6f892c9184630b405e83d0815f181434c8523188a1434923844b184602bcbde4597865e04ec35295050d32049420d44d3865e148409584d32591164618b8467065e0574290812b0dc60af437382990b421642269c6e30b2e0af420d806109a60d822c8cd8f016115ce23492890925134e34c86088277134c197813b31261c842b985bd0b22124cc90866129e21d847d3963f0c8a00542fc4661980a5d0452a45918276134c2de8859105e1e7cc4984ff062e1644b8784d7258e282a2dec13b065e657c504457382ba134c09d8721065e657cc498657089616f42b9863989261834307c46722a118364b2963a8ae70c5c2b9859102aa282a2c8cbcb2e8227aa269d2ab0277164409d832f09a60c640ae871b061e0c44290860d1412216441785bb25d2106c28794070c0253e4503460daa9e20bc41885bb10762824974841b0a1e12f44fd944d0d32548a2c8ca0d065e057426983190e360c4409d85211412216441785bb25d2106c28794070c0253e450384d302ba04ec96480bd1412216441785bb25d2106c287871b08ce13fc961859089a704ec269860d14ba286cba08a5a89a704ec0ae92c9017a183452e8a5b12ba216496386a9083620b441784d30e163c6c23392f701d614348d492c31472650c521460d941604ec9658a088277096c505895d08361834503813b0c1e283209dc32f0275183e4ae841b065e27a4386815d016667dc092869910ba0a9444584bb24821e94c138163088203ac8d488ad1be228b2092c50d024a0084a90460daa9e20bc8fa8155141a0cbc42e869913d20c5cba1812588ce057428688fd33ee548409284c912c91826a1895b90e11181e09583330a421b8cb8e85eb85320af22f1c4bd10b21a64b9f88308873178c21f84388bc728f42228a2c8b7b106c2f185bd291516de41892610b6d179e25e92908bc713fc291841b149e0ac4a5745b797aa2fea2c8ca01141210fc4a284bd0fc1163ec7c904c8b133d6427686128ae727d40aa8a588abb195c306453b83d61dfa25bc1e50f990ac623782b086d30da425b4535802641d217fc8d905fd146625087068a2b004c8264503b0aa1a22280c41b0d79086e0fe821a89db1b742c844cf8a92292a1a2c1b30689132628e8994898f128434f44c5845a4362001c1eb0005130e2718f2c89731bfc34244b796ce238a17fcb6705fd12d6236936a893b00f49f7430d8e4a0c3224cc4a721d9125e149932e891b1b849884427894a109a0f4c1e9114911ce009901888c72284a2d445d8a0a5c3a08ac007022910ae62594b717210d2e1518fc6864f0c9c1a544198816306c60893cd181d0b5e19382d6882b023ccc68db0882729dc0038b4e877b001c54643b39b8636ec0f38dce87573e149a98ef8871f4d7c7c2438d84da0d721c5ce13046a3dda1c4cb47000e29ba1b8c4e325810d36009880c86970d2c16bc7e51122033490c84cb0992581a169c1a71e49) (q (ReplayFast.packedGroup 6 0x166c1880588c733ebc82b81f31bb901665b486392f3a066ca01851f0daa1b7c98687071cea657c1aa900b1ac210b4ce88dcb007e01640e346d5952a1ccc36a8aa28e672a8c55089ad0f2e298a31cd79d23be18e4551468593760b743424731864227944ed89e7284e22648e390a7065e2702397c2d114111ca6047998d0bca3732392ca0d10c6271238bcc4306522ca22e5cc771672172c63a471598062ca40a9925d18851c4609d87090e0661dca11470f953e2a5493d8aa08c7318e454a470b953e2a54a1f8aa68dfb15c43b14639953e18e455046fb9cc239540f38e528deb12b40a646db8da61b6a374c03701211b6e25e85ad26565f0a355c6ab18091af60d781b30c4a0972355c6d30f2d1a9eb688c3e8c93106c32492a68d4326b407b8eca8d3f03ec048469d9bc237642388d988d170fbca564689a5424fb2342c4fd137612f48e095508cc72a9427e8a951542428c4d6466196521eb4621463597622c245cb8a8310c62eba294cb2d0a52312a207d5bd19e90d8642c8831107613fc25e840f0c6a1b4c1b04635897a4a3a089c03d0225183631a860c8c9316b461e4639a75613fc27e8aa48c6b44e4c92929f0906003475e92b08c1b44e49218487256203fc967909a88cb0c5c07d846508ce00dc29185f5003218341ad86190a1a1824496461984fe048cba185970dc61b0427482bd114602c200cc019121d183607d831708ca148c1ad860d0a1a03ea306d2490c13051401545f58246147c3759531128d16f613f85970dc6136c27384e90e0a0af41888ed518b909fe13f8d7a88cb119418b85bc8bd70a0ca6145bd8662148c01b987888cb054c2328523006e067c18b8f168b6f08dca8f4465ae6211922cbc6e30bd515ce0a99731141914a6603886318990b2e1658cec8a4f46a451c44d5ae8659da088c4bf02224514a8b44cd897e0444931951688cb34ec506413982a613fc38697b702720a94441888b0922033492097ef02e1117625d82a488ab12fc152442b85a2413a20cc0151ce103ee14c841b01f652c443b43cf865a2f643718123264a0af41e788e08533106c07d829909fe257443b86ad0d32312c20d84b323be49f4207cc09292e313a1a5d04d069652a20dbc455036d0f3e19686e317b2048c99288f53192099c15e85992b7217849f392ac855b0cb41ae42998836257409941b7a43a175447b413bb24a0ba40a74133806e2cba057c2931ce500de15f80370e42057430781b6806f02bc0db813b006e096c29084ff0a46001c15f82ad116621f405e8299088214ac41692f7079e04cc2db840e826706dc15f872102ba119c2908132881f103c7c98c512e82321a1e7c4ff05321104295882d25ee096c29182bf10fa02f40db813b0e42001c156815d015e119c01b85210a1a16dc27b996d190906de09d83cf036e1c549ab815d1e220cf48fb94eb06361ca418741b7806e06dc12d8007195e2c4c64f43cf84b615ca09dc13b057e1c840ae860f057e070e9f986e923ee4aac19e815d21d618347c0413b806e096c0038c2902762c4c653413b800e096c2258037185212cc27f8527105e16ec2cb4133879e5cd201bc1b704b602bc0038133328225d44b980370e3649dc64f80fb03864b7c79f8c8882670574057811f04b6148429184190266587c36f887d055a493432490f4826710640db825b000e25cc65581330d7e4b5c075954f105e1e7c914813a88330afc12d99190ae50afe0db85bc856f183c1cc90de83871754cb38bd1038609ba0dbc0af02ba0adc0db82bf08ba1c6c17f93d50636578215fc2b7036e117412d815d0a421c6ca03874b000e46a4923860f07ae0f64cb394d70ca2246c5de822b1f663fc411788811c7906de15b808d0bea06dc86a8511336612cc0ae825b000e24849e38c15089611920dbc08d215620bc2dd825b000e165c12d8007181e0234855882f0bea14443cf82b70e9613fc15f8bfb0db606dc60a991b177a03ec6df42bf84b6001c9648bcf017a106215bc2bf056e119c3a5825b000e0f54ac0842a856f001c12d82bf015e117428899b30e360574961849f08da133427f82b7023e119445e92c9277218c419094cd0db62fea232c4ff0a5220e43c7825b017a659c0038465177913361ea85110a4610dc22397bf085e256c42186212a92011c9ae42bf82ba096c003859108ba1c6c29084d5280e0f3c28780af099a13fc2958831107620bc3cf882d25ee047c4668299181a305c25d8f93017a0afc96480eb17f636fca2691bf1779135612d80071822133426a845c8b2f4ba460b44d58c421c6c12d80070b22120434c80fb27091336291846104b6001c2c8874b0ca2246c846445d8e96096c003842b924200da15fc48306d6165a0dbc4b30a464f3431a843f017a5334190818e806f096c0db825b000e306401b92cb0855070e860946c806f096c0038c1b026600dc0e182bf02ba0f460088df0857f096c26641c384b6182201bc13304b602bc00386091822070c60c800709fe096c60880370cae02bc291870d05321104295891f12462fec416882f25ee48643cf91f5284e1cc439783210c0a1a840c780bd057e09c460642bf9f260f4426a845c8533096c15f41c388ce00dc08f85210dc60ce463082bd0532168498f927d21c6070cb69460988de15ca2fcc11f0a424b24371833905c2030c06082bd004a) (ReplayFast.packedGroup 6 0x5c74c188bcf026e119427e82a50e1a26fc53b8a8b15aa0b6c03c811088cb12fc25d89b2834b5b1415d41398dc601cc381869900b204e40d284390d4a270a0d2c32d0dc61c0c02c971d2ac23d6409181918dc60af45be859710ae579467841398dc601cc3818699306204dc09c85730d4a275a09ccbcf0e1a5edc4459241241206941524137865a1b8c38180592e3a55847ac81232be60af42cb81df1aea351c04c82f32bad01ce462813704b6064409c89b915ee12fc3868072827304dc12d805902722a3222ac52102ba1e4a09cc1370322096c93e86992e1a222c9208124826f231402c84550272141421c813708c910e60a9973113d104de46284550a0a054c09c832d2e6204dc266970c826f054c27e85131106222c06692410f4a60d4292982721921244245848f086e03ac0b88439017a04dc2934139918a115402c850502722f1c19684750d32480407590c90f3e20bc92398350976308223ac6e308ea13bc417879f0ddd04e6196805902aa04e434c920101d613f4864879f248e20bcc19413982aa016409c8bcc8a0b231422a8b2b00b2055458844ef824660d4c1384bb198a59c4bfc44d981fe5b5a266c699130511960a99731065a231452b850d13021a6423a4137a4321c349f184d90c6204da21cd1a90871115655084650c162a9c27e97df1116490422a446580b22a3222ac44b304d103e386845487a75c341d9d7b715ed0d2e25f84fd099a044414a82a4824f5484a91812705710cbe7b995bd28c90c5e207874685cf44e4aa0929f24850b3e4d7803714290166cb3805884d73f0c6e181f31edd099e2a585c70dc2633210dc65f202106de9bb8282832b2b8438340b1a1c6455c012830f050202c20b7c07d18c503a607e80e880b30c5c02c8267203104c6855882f0b764ff44d6411baab2609c2258ace80b301645c8811b026209ac3584131823604c429181b730620242098c13100b20652098c1b7023601641968b8b08ca2bfa08dc059172205bc02c8b690262004c0cd81992cd60c8453c811b0e62086c6d78b00843705bc02c8b690262066453c811b043505be02c8b9100b22e040988b6900b206dc0b7819904372bfc4318b9282df04c40b7805923be2e045c68b8f233643345c2413180b205bc0988b69033e06560db825b171505be02c8b6902de066c4ec416f80b22da40db819500b205bc57f4195832a096c4ef416f8a0a01640b78153043618d44fc95af1725086e02c91df17162e04ba08b8e836f016453c412988b604a20c9c7090ca60ba43a3411b862e5e7202cc31700b101ce37193eb054901660db807300b2148c8d0809080e72da40db81990336016403991df032609ac10d9901180a30246058b2102a6046cab38bfe8327146c8058d6103b667440c98dca80e72da40db8199033601641a5826b065e086c03982cf180a302c1d98c0705ce16b4ac98dcf20ae106cb4c91ea865f2da402c81b7069609ac0cc819b07a60b3c6038c0523ba1b443cb8b20859f066c1678073065d0f4e4fd872f1412281c2d690cd0e510d2eb34834a876731e43558b3c8697066c0cc821b0696301c173900a86970b3c805421b94161c944fd41b7836e0f4c1a58521066604ac2cb86e3057a637410d92c8869701641e98b6904b60ecc0398c03059e373cade834a88571b842e243d3836e01641e9842b118a0242215c3d3036e016462091df0e290f4e0db8b69033e016407d83d302460cb42de8c690c310f4e5b48059033e03ec80c826b06aa1834c7f95bd000106de02c81b707a6096c61f43d380b206dc5b494e50767096c0ca8a04836f06dc1d9809100b106de0db8b6907a609ac0cf89472f1656a400043b396d2067c0db805901f60d841e9826b07662cb4196846518950ece42c8831107610ac1d98b772d9a2dea215c32d09fe119462786d305ba555c62343d3a96a06da1d9d2cb165d0d8623385f4836f06dc02c8b6907660d541b088230b961c5c2154361876609ac0db80590a520f4c59082dd06c10f4e27f93ab05a20d8459543b3836e0164330805916d2067c07d84671ac6402c0ed8fbd1ee667440f78dcb205605140a1857923524e720dbc3310e425ad40db91dd0dca293411b98fe836f0cc439096b52f3a2da40cf8059036e0a6461f829905ba19220dbd79d0662183437e874680b306dc1e980588753079c6dd405996d201641d4819b06aa402c16d89ac87532da402c819b0a3606dc27786e324fa0d6438388f5301e0ea415a86910d9a16dc2838919135a01cc1d944ef833626b4551807303360b9c197cdcf032743340474125b04e5bbc22584bf137101665b481b700b2067c19783332cd62a7c0cf83330a4204ac33186e3057a26b45508125017a064c27795308cc7198c4de8aef15ea2be417386da8cc72a7c27e89ad154252dc5514059836e01641e9c32d2cd501665b48059036e06541978123003252d41aa83d30dc64c9493e88f5057a37d4adc8009002a4ab430c810887a72a7c55284fd15422a8c36982dd2aad0cbe02c8aa6836f01640db8b690332066c54a8aa7135a2a9416794f30e1a298c9e5920d0f2202f41e9929521a22a620dbcb69036e2a7c331819f065e59aa0dbcb69032a016436a870b04d61af4b35832114c62a5454f8aa700224f2cc11882d153606dcaac8a988e172a9c531870f15491b56551870b14c5))) (q (ReplayFast.packedGroup 6 0xc39398d480e7000c20d8727053242ac41791f530621accbf883b280a3148cc3c400380a20164546800300e660c4028811b065a016409c992302465b24393985d03ce035a08dc05904b649ac08d40d781d605543cf882f2e06601a028c05124d6035c02c832d00e605aa06bc0d700a24b2412d8003306249ac039815d0a42119c02c86e70a1a049c0b18e05289e0264a8c83830f89058e05286010bfe13da06bc051241649ac12d983100e60d5c37380d7024f13f439386052a52058c923888b08ca5f5a028c32d00e60164028812702d71c9c0924163afbe1cb43548afa824f05ac02c805126f20cb4093800304da01cc39381230b525b2426d84e12cc222043ab84872cf2072c0a285cf0d0e19fc40a965280a3148c0b18051065a049cc91800304da01cc233872700b2048cb64818902d6523c0bb82b901325a542868b6733ba61748ab81451be2085c0e985cf1a120caa028c52300a2058e0cf816a80a30164245816b065a049c09181892d92648c001826d00e6119c3938059291e05dc15c80ad01325a542868b6733ba61748ab80eb028a37c40b182170f3e173c417832b10b2014468441778e4e09c20b5c32d024e0e34001412984663f6a093d83100e6049c0948523033e05ac0bb82db1e8504a62868127065a000c03987270a4624b40948145059601cc393850d125a0514173983128ca2a1c9658a8a82531c9c088412780e6000c19699230e4e148c2868127033e048c49696c9028a079c09482cb86ae00aa0f3d9dd03cd04a6286832d125a03ac09196c916ce0b9c02c812904e20ae405680bb21e20f6421b86832a361002138c1232d926774c918bc30dda06466b1819082532d9c09481759fd246647be4129b3ba048cc91846717861bb422b82bd1ab24c7a093c50d00e6000c196872700b2044409484af113a049cb46827f230e54a47ca93d3045637f2094c72700e6000c088832d00b25b240ba91a9248e3e54a9493d3025105d6001872700e61054088c50d065a648c2338059024605d495f99dd2d9204440f3c2712a52491a088c32d02465b249b4814932460164b979663313e129c37682b527a62f0c6fe8309060e16d2001c00304b6016454680030256079c19996c9324606240398727059649ac02c811124d610440ae852108ce0164286832b230e15041c08f9527a61e6c3ee42cb8006482c1ab8727000649ac039833332460164088848b01ad079e393800300e60cccc91926b00b22274088827301af4b2419980590572035ca2741778d0a26fa0b5ca8b13524ce45434139827220bc3cf815501e627a20aad0c925de4b1c58d4139a41221644fa4125a6f216a427084e3024a121c7ca88ab213e039cb824125ad1a5a04a6a949d06290446286841105364aeca94973b2a4654842ad90e302be17dc18a407f80b209ca001d831000601cc02c807f0222046e5488a93267226aa088c05908722c6c9658b1e80ff01cc2918003033e13f403f8125105e47d47a18aa315425f84308407f80e6148c001819f00b20cb47a6807f02363d0c1ae81111de24de40fd98e131ee4dbc1a5411b8a46067c02c889d1de23d0c088c29305220b2a03fc523033e01640888f4305260a541448ef11d123cd407388aa8007016424580030a4601fc0428bf502360d5c000411b800601fc04281230e4e0cb4b648073027101fe02c807f00062df408d827328ca05148d4411b80b209cc156400380b2122c03f832d0a4601cc393811b000605541ab8001028a048cb64985c82ab01fc0398727023611d4001c32d053e4da4156835b1de208341008f5d056a3c0c2b282f300063c4a08dc12308ce01642f2889d16fa2dfc7d790571aee18e40f38f4b1f9901fe03987270a46046c02c807f010a0004245812317ea0d4cb648357010a04e610b85d30d8e491a03fc059113a01cc091815502360cb4b6482e1324601fc393805904e6048c19696c905c261749a3946514f101fe02c814900fe05d407f8727248e5aaca94802502ce027c11a411bb062016424580730e4e148c0b5811b02721a6423a835700020514472413980b24da47a182ad207204e208dc155023620bc55091f52e1905ae0aa805906c21a640bb872700e61244291805902d6048c19696c905c20f4c1ab985d268e00021e9c05907a637e4a32449189fa2a145438a7f0c1658aa1e9c32d06b2048c02c82b91c42159c17c850d094e0cea1b0c11b105e47d41e9415580e605541b096d3306203ac02c954505973c6c417885905960c76bdb831d11150d86c18805906c2122e28685a886c30164039815502221c9c1b0847506ae3ea4149904c88eb0cb4091818905c25b24286985d0a7a4d1c10b436182723d0a0aac0730e4e0d8419682e102465b2402c81550d32516c36396612a5215d42c0811104e60ab415c809930ba077c9a3834ba5260af20aac05902d6491c0aa41aba0f206ac7d442b987560d6211acef11ebe08d46ff415580b204440aa817683230ae42b382f7110238820aac5230d524c3c9a3800106ae51940aa8bb282ef3d0c0ba813985263bc2088c11109ae1c340bb82ca82230a940aa8cc280f35a04a948e0080e701cc303807330625c745e78059027204445308a93151e2df43868191135601e41a541918246016403981110dc61c0cb8e95611eb20cb40c8411182721b8c03987030d32) (q (ReplayFast.packedGroup 6 0x1cc0108059001e007405d81af0362084402c811b0ab215540d9800f0a8e06d4700947f092a18bc14282a10512175c3638f6c80f701cc02c811b00f609c4483407b80e6008413180590236241c0d981af036206e41618d4b1e3e151469f807a80e701cc01081af036209d47b9890a84eb0cb4c104073b0420cb40d780210362084402c811b0aaa151c13a85d70c5e01ca14cc5d7042109d64a985590a8e1b1c4a886a9206901ce4a98c050c1640c2010c01104c6016408d85590aaa06bc010800f003a151c0da8351119e09d44a980730c5e3014305904120b20a147d84073802215540108351001e00742a38559119e0d5c02c811b035e09b448581b9017601cc461427584c60d5c0d881b5066d09c60d781b1036a06e41618f910d8a3d9a131d743035e06d47d4903f20320a14c7a42618a7e54ea12dc4e12a2508ae00881b32971079e02c811b03ce0d5c11a41e780b20eac08d41d986ae37f20eac22b02ed06968c587068323249c130811a82ef098c702811a82db0c8cbfb416b897a31b4b81416385ae5d7209bd88b1de1046e2978a8d006e2c445468007177a000c5dd8a8d02a6001c5de811b01f661045e591df24ba2f3208dca8d02362a34a098007262a2ef208dc0370a5d03a60d993c8804b04dc074802502364e9c13781d7010a1724109411b82360094074846702464d8427382e1026e058c27483930dda15342a5853f063605ac15595b72b4616942e4827682c71bb42a6812303120af40ec826f0636135209bc12301d200942a78059065a062417f827281d305dc0b680e902c6143c09b82e7004a1bb42a7854d0236048c233871b05c2064417e82770c4656dc13184b1214244c20c8c71b0dda153426a839b096256dc13b4177804a058c09b826e82db058c09b874f004903a60b18137004a1bb42a6854b0a7e046c091846705761684274826f01d205ae18d834528e1058e09b80250dda152c08d812302d60d540b19369034a51420b5c0032ac6143c09b82e708ce048c376811b057a16842cc966319e62e2a0b1c35531e6514209bc0250dda152c09181d703120aec09b835531e6473a09bc1370a1e64e209bc1370dda048c0eb82bb05d6062209bc02504ea170c376812303ae0aec0c482fd03ca04dc310816309ce48520b1c46709621674287848304ea4e9c33e83f11c0a0ef48924137804a09d40eb93a70b86084c0a28f4c82672c0c0038a5e804b0094091850f08ce04cc2d0859f03ae1664173958b026e058a0b4c16d1705058e6b781559afe0a4c6a341378e7619fc5c34133804a048c098c6ed024f0af417582ba804b1bb408d812308ce00949d38127057a0aec6ac94c70962264c1cd82fd0a9e1534287846729ba3df41fe924309061cd407e9280824f35d42d040258c5a143c01284e70e89009608d846702461bb4258839b0c5a153c2a6812704ca097404f82e10049049e28782e7024e048c23386ed09620e6c2a7854d05c262ba093c12308ce168437682bb031218b417e8260824b049480f90270cb640a2092c1250cbe19748164125853a408208dc50f02461362088c2d505b22a1a06bc2d9154502beaeb8d4680a3351cae88d00803302bc73e4003b0620cb400183190032523c06b8a79063201646ce966d1519006608880190006046c028871b06320cb402c852102ba4b24373831122e6561430085410e82501c365405186320cb4028411b8032000c18c80d73082106c08286a08033000c18c80590032044481c8bdb28e50066935811b00060c6406b8019024a2a8c093841b0d5a21dca20904c824f0cb409196c903120c64ba1850f2166506a092d841079d046e02c827302232f64001c0d700062a9206bc11b17a600dc29180d7033e046c001811104da3d0c5c882db1415044601b85230261035e08d80fb08ce00dc196800300b2048cc9196c901ae2f2c18c871b0a1e1d145ec86790cda0d9c99686ed08ae0af40658d510b41035e07d80590a46035c18c93a7024e3c8a06bc0d7065a048cb6480fb02363c5c09b985d0a46182206bc32d02465b2407d811b00b2035c088812502664de4b30929a826709b406b832d00b2143409181892d92648c17084672c2a24b426c8145042e5d7c2e781d521c6156c8ab802507be358c27b412584da0ab2088c0fb0006035c08d8059113a04441ab850d01f60cb4496814528ca2e42088c0d70221046e1968125006e148c08d9878824b01640018319179600dc291811b033e03ec092813282730a4c7b1412586320cb402c813931ee4c9409241399a723d0c18c80591de255fc14282931f2a3cd40b493d305ea11f419d8234826700dc291811b0263067c156411b81f6046c287832d02465b24c91803702620624a0d8019216504c602c8319065a09cc1ac4127805641347d4814505223b2a08dc05900062f2c0998c4702a613fc3d740d7865a048c37182bd00b2035c1ab9325257a064206bc12308ce473c9b480ff264a49f469c8205038d01ce0598dee80071c9c039926b0006106c14c813080e71c9c001829900b22a34001841b0e4e0a640988073023660c4001841b0e4e0a6406b86c90d6621dc07596d3215620bc8fa882d09665edc1528a7715aa5e842238adf08a2423a08dd8310006106c3938299215620bc8fa80d70d921acc08d816920f9046e35997b715f62a2c16e900881af) (ReplayFast.packedGroup 6 0x42ba353c22d20951a8611691e08d1308b4c1b4685845a45aa331d9670235198611698f68cbb08b4ab04653845a51ea324d8b30235180611686008c7308b44644635845a5352317c22d294518b611696788c5708b4b4b4625845a3502311c22d2225186e116944e8c3308b4a6b4613845a4f52308c22d22e5183611691188c1708b43f84609845a44ba303c61b023517fe116909e84af095c08d424b8496046a0dec1bd0235072e11681ca848f091c08d425384a6046a18dc31b02350906120811a8493092408d424d849a046a128c25102350916122811a817302e408d42438486046a11fc23f023508de11b811a847b08f408d423b8476046a113c227023508e611c811a816f02dc08d41c5845a0712137c22d04dd09ce116827284d309a408d45f98c4a046a132c2650235097e12f811a8beb18ac08d41bf837e046a0e0c1c1023517ce116862e863f08b418f4225844a046a2f8c62d02350ca60488aa082e74f4c4a18eb70a1a42820b8c11902a605cc86483290f3a1e7c066882f28d605c47268cd3017a435466245e183960a0c01f934883cf02bc0f3445d8a1a49248d4869908ba2d522e5c55b0e0911562fe84568023004422a40e9802203a2058c01101610ade00882b68b8b00442fc45c3802262ba2dec0112a9116ee0088688854f00441534589802216221f9c01107e516de0088d5688a70044229432b80220caa20fc011083d0ebe00883ae814f004405344c78022131a2dac0110c25132600884c88ae700445e1456580224fea2adc01124bd156600890e88933004424c4557802248fa25cc0110971155600893208a9b004477b454580223bd229ec011272d14be008921e8a530044c7e452780221d72292c01131d1144e00897e28a0b004494244ef8022234226dc01122951366008948089af00449f244d58022455a267c01128cd13360088718897f00448e44497802244a224ac0112541124600888ce891700448714489802221fa23ac01121c9119600890b288af00442ad438b9c765eec118838a88730bb4175914c882b151cb9644118c7210440fa81f71b9d104697d8f9a85b7508c0a7814d0e060b5608e915c8587426c989425585860b7462a41d591ca530c16d804302ee0c1c2548415322a0754283825483ab530c47282db0086002c84d85510822075402c8265087209a416a904c8873239416d803d0001105626f88e505b6012c921825584aa041216dc8e52986039c208810085ab3e5c16182d505b6283a208c25511c90f6e1cf85e084ab04fc933424faee23204646843b194104c61278467026202bc18f82551aaa0bd417b99f507f235bc6a382911a350f3e85d92c91d79006600c83cf05223bba1e7cf41052e3b8a00cc0191d0d093e09880af063e09549898d5502ab15ecc0a413182aa04c4057831f04aa093c1e7802d03290f4e43b8a82879f1b241b341558022055409880af063e007438386dd0dc252f218bc1e5062d0ea645788ff17410556057831f04aa093c0aa952906cd0556057831f04aa093c1d480af063e186c12a862b0a1a00747c682f502aa0f9c921415580221c8c2a5928502aa35ba1dec1a307563d0a1d9c3b314fa0b0c55443b385aa0b0453d43a98d220eda098c13107521a44057831f04aa093c1db43ab8346105a1d4c1310a9602bc18f8255049e1a5c1d48f8d0d261c0cb5d924727ce31bc08243a98a964ddc8ca4131815e0c7c12a813121363e3400880af063e0074a5e8255049e118c2168168871b004c52f8a7d15162a248ff8a8286c335bc6a382851ad504c600880af063e00740098361297a1664098813f025606820aac15509ee35f41498d4486ff3eb4149908e86cf3e14805829320690d860578361063d04e67a181391de10d861278f248697004c35342758a8a09d47bc82950526426c745433b9ab6357c687421981f601b2057c011015e016414d811b003a086448e857b13de5f9c2f885f30bee14342678e2107fa61646b185f300b2557210cc33b04320d2c7c6931305ea0bdc17989431a9a0faa1a5c33b015e016408d8e21068b0bcc7c642198676016408d80af043238841fe83ff068a4a6c02c83da868b016408d82191c4262ac19b433b815e01649bc90ff33ea0cde3d9841a815f016414d8357015e5f9c19b937921fe02fc20d433780b20a6c05797e706a2004c7c6931301d6426c0019831083604140488af124662bac577872b15d90b867da822f1c7d02be02c850d05c202bcb3f99f50c5e4de42fb8332815f0b842868059023643fc19b973b067618bc2fb80ae866f43fc17082f906670d5c02c825d02350bfe71c8faf045e3fb2173d09b1f190b861fe805905360b84a94929a85c30ff4286846706ae01640168483108234e4286955c85af129c381415982b20bac9c1426b84d61b5c0f683a8859738042a2873b04ea125c14a8e8a853b0a3c7a0423384663f6414e84711d3108ce119855685730ae47e782871d310ae66f58233050e38520afc04909c6057c2d48108854b24947fc828705490aae02c811b04660dfc7ed42a59bd63a7a0ecc0590236076470042a1802648e214ecfd51c2109d6a708f8284e3009c7aa4263b0b2122212ecf131de208bc6ff40bb9de23cd41468f6280f720d4be1401d803a001c45f401d803a2482039c67902ed008612e8f7d02350076131831900f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5d045fd413b82a613fc8e2412d871a001c5d18b03172a218c5d240ab80da048c07c86e3024e14bc9b491cf015600f4b2d81bd2a6103e6c9282e9029502ae17b82eb04fa1a4437181230936049c2b3805900da00749b491cf0276636402d803d08fa24fc36086af01f213940b2812d049a5694055416580b601b40ef40f989ee16841ef845680db14bc16480f900da060c99280f39d7a3bf4c94406d86da1a64009805905e203cc1c48a2302ca325c35f8ca51b5e0c84caf806c81e701644fe82f100b214bc34c80f30532225474442f180b2299c07c8ac100262afc4d882c90a5e1a641a1801d1eba3d7c908865f0cb2217c7ab8f610d721afc360881504ce133c1788e5085331a9407992092e7a0222133c01313622afc563840f158908b6009800701de0e244d38413081e29d207cc0f90a5e0b24129823f0cae0d0c7ae8f5f1bfe3c4c2af9110831b122c074831481f303e4164852f045a09a416483430d0e116c0c6422d84d2085c108805b0686007499d813705e6170c12f418d84d20b2407c800d282903e6297818d023a052407380f9082d06f668f8d29050a349a07cc18d0a5e04740a480fd01ca039c0a69913307609a416483430b0607f407c81bd299e099c3468d23096906f600e873d2866126433f40f98686007407c85650c7e19fa07cc059299e1a3c346822d01f20d020c6c52f02de00742e1852f02de09a41648343003a063410b825f01060894357418d8a5e06f40c686e302464da40fe8126831b3af4297816f003a1abc02c8183031a089426a983b04d20b241a183ad06820a6418a809b0916097c37080cb072e190c2d2997f22ba1e6a0c6c01d031a3adca1c429984d20eb40b7801d301e1354112831509ce13c40558253053204dc10b814124a9060e164852f068601642b482470b0606f42f1816f01c2179c0c1836f0005179e00e831b09aa1c1c0ca847d0931178e2f18e7906da2a5c07989fc8bc70074082984f08fa50bc00188a1030634e424b45698a5e105a164c5d70bb6171c2b487430a5e08e412681e506860b222b6c343003a04147ca900505e6039c23e86290d5d105e20b8f428ad314bc792453b8a763c84744453b8026001c0778a6f134e4844280452f80b214b600981a2843b0fec296405380a6087208cc01d031a3d6408c452d84ce078a26bc31702d104b609182bd031204b40b444cb80262bbc57897f515610b3e00982cf2fea26fa25dc6e9152d0db6003836c88bf3eac22f907e891f05140d34471892a612a22fcfc90a7638d21a1c5f9068510fe0688d828877034c22f436586ca396a1b9c013034604da1b6c0ef14c50d2652f80ef14f90d0e18d8130811b00cc02c856d08e21fec3c180b5000e023464b428d9ad6351c1468d7e864f1a44c2c432389160c52154c013161203bc5ce427b8896110c646424f849e001c21d42219a3a342c1458d248223001c08841f18da2441a077c1f101de4aac0038327154d058e9f395b881df03bc110411987f6078a077c2c1023203bc0b18372823303bc1608119000e004c3198af082db03f435740ef86da001c009827b01de2bb42b4831b15dd03be1b6831b2dba09ec16081190646001c1a180ef09fa2fe4912816d09762b9434c924715a109ee0f88323058204641a487ed24821f943ec925b099610fc00e8bf906460464160848f055209ec26b8007231a2a8221fc32302320b041a487e50fb22fe424782a904f612ec3f6924124b6132c295922506da0c6c0669753017a001c00e8ae7159605b434c852f154210fc86a8ad686db0b041918007068607c429685e3063e0db49128a9c8bc70b040f881630a5a0c8c0038343063e2fe491284bb15d2606456a452d83e25b741b144d7814e14ba242ce770811117e72d80cf1c39117618686d68877117456c843b15991176222843f15910b163338fa30a5908ce11982c4831714f40c543778a920f5c26b431d8ab643d216bcaa708be2a5215fcafd156a117c4de422d847e0dda0b8ce271bda0a3c71f415f9d623ff4147903480072a842058329057e057c0018b7701f60164059822d16ea0c6438d8170845b1c3422e400382be102c19480fb0006301402c822d05ae33bc377879f105e46a4aac8cc485af054c27f805927961e74b87422d88160ca40018c0502be03ec28792d7045a55a46618379090508b6205832901f64b5c0018c0519da178c242415f82be102c19480fb00b20c6438d80b302e335d438b8e3282bf102c1948003180a03ac7bf801d057e03ec02c817116ee2dd411685e70d322dcc4e880fd0e0613b416b82830dc23e340af85b482e3102c194800302e23012116c329057e01645bb831d16e905ce11681728bc308b42f04415845a45620afc22d02bd046e116841481d303a408d45a9845a16a20bac22d02e902c6058811a875b0eb408d45c38b86046a345c68b0235016602c811a826b08b409a472b845a4aea394c22d25e5008e1168022813308b404c415b845a056a393c74d02350a6e116829a8e4b08b484e4723845a557a38cc22d27a51c5e11688808bbb08b42ee44d389a6046a314c629023504f6116813c8e2b23ac08d470faa0e046a385c22d2ab91bf611697e88ddb08b498346db845a52ea36bc22d22f51b561168f068da708b49db46d1845a4e9a362c22d27151af611689ee8d63230408d46ab845a) (q (ReplayFast.packedGroup 6 0x3ba227fceb70e32093213dc52d000e09ea066c31f0a6e08cc27f80cd05e63a5a29bc0cd09890aae1198345046613fc06696471e3e0a4c7c2423389fe033403c8e77063e150c2b1841b0466033427f831f0a8614dc2b180790dfa1c24155423384660bcc2a6861d1d4915362a68295050e3fea2a6ceaf05123a8a155c0fb055642522a1c31f1cee033403c801d0e46194c2a085430ab215341a5d29b01f7106c1a586b30d5a03ec57c45638a1a16a22a6c0cd00f240d229bc0cd1c4913fe057831e899b4a6c0844441814a026c23b4425a06240cc32d902483070bb41798182881f1c3c2f8879a8737459c81d4067803a1ae4360831d0736115a032c06700ca41c40ed4403835e06cc01043d1895e1ca438c814a87533d6422b4387899a11943a2433b875203bc2124331804a1b2a195ce391c0e07ac70442b98572088a180c52f0bd50bc675e98888573001c5448a7b2fea2a2a138c5f71c5d09562c58441088e16cc31d4181813e1c644724115822a09545d082c71729009e13880270302034c727422386562e72110c01d00260f442c898a083f3009c6fe8d2f0e2d05467d98ff1045e38f206cc1ef03f236ca066c357063d021e284805900261c8419884ff00260cc439091dd0dd61b945264069a3be559c03486df24f2021c13b801d044250ac13092c50c624b64190801332824aac38388a104120bc44b18177015a44540e98a6301b21e14066988f31322ab2034c6df24f2021c13b801d044250ac13092c50446043c009851f000e65040ce946d0e0e228425a820905e2258c0bb80690242170a034c013003a021c93c8277044250acca0819d1142258c36f870704124b1413082f102ee02b4c0295c725564b6445a86310642087c986814b1dfa010c23a840f057205442988069086e0e1c06c91090f0a4ed45a142238a6e51b43aa42218dbe1c7438f82590e0d087e1068706810f142404341ffb0ee1c1a043c221002614c419d80870042099428f995f07ca0c0a043c6df0e0e4c342c1833b21e614c411091df003a49e436f80130a3e15340ff85c70b6e088c10f81912142559c1f284f702fe021c18080070d450c06ae38e5c843f19ac20e821e83ff4c342c1801d0a6208840ff92790dbe004c6a7865d0e2a152c2db915f0cd60c04868433b844207fc986942f0aea603a0ffc01303fd0886ab387210dbe1c1c93c942b23aa258a0ffc50b2ce507ee02b86ae826b3d6409a8058820f1bb4124408186ae069a022c0452272011424f80810412081c1e5845b08b2000473b82468103041c02281af1ae639dc12983430102267410a408189d611b426e83bf0102170c2034107808a041c73b8058820f01140fe804d0946127c0ff81fd079611640fd81a71a410116233846d093e100c22c85630aca011437687230ca615e41e48f31010a041c19d841b034e08822b2c56309d6127c26e84090c5a00fc1e486611ac1158e27584dd0ac610241a18d728ac7094c6b9440389d6127c26e840108060f1c1e2862504ad088611094c10ac5088668e8d2b12860c7c1108d0b05e60a5c0138d310e7634b22b1c75b004e34b229dcd451a8e13da29ccf9b1f6a1bcc7d7452f91ca039ca6143eb8af6514c1f543a791da10d2017c3a7250600bc6f4452d8896110c56c44858c02134c24245139c5e016227fd0cf0ebe188c25088b889e7004c28595f889e31804181407380e64062273c03b0086053a269c13d0016610a193c57b07fa0c9a268c67b0cea0992267c09f00a9131e00e851286ef15041bb44b7845e1a6a24dc01d0b950cd619a8a96875b09a41d642c185b20b020ecc1d902ed12663008058891f1a141a1431383620c4a178c1b305e111de700825e836b06d4348845688bb5d0c2694455894e131a21fc59b0ac510ee268800284cb3fa41324413891646ac22b440f89c251ba1efc01311ca530c08280e72a4d0ea63b78476872f015c115436586ca376c21f8d88866b001c19a8aa686cb10ec1b24341814a18ba195c03714f90c4e04d80610d5d0ae626a831280f3186431a865d1cee00fc03c82b9072e1bc40f28ead0682195c2eb832a872f0a941cb94cf0aa2664c03c900b050e0ea435e8ff88753197415c85d7054a0e5c2c18194872f39dc30c99f486573aac6c985391d510a9603c86ed0c321cec1d4832b0c020a92195c3a909e6139427582b90d6e1cf432e8583035e18241cb81d706550ea615c873d0e6e1cec03c900b0dda197430c83a90c120e5c37181ff0e0d0ea615283a905f213dc6b382871a2d0ea66b282871a290ae631a86190572206436442b980f21bb430c873b03e20f7c1524079a0161bb430c860506da0ae41d4831f03e2181480586190dda0db415c80790cba18240ff82af0e0d0ea61b685830c0a402c30c86ed057239dc18c83a887bf18d400580550da2543203cc60520161bb430c82b90d220e5c0f88078872f186434885830c6a003430485e10cba00fc10a8e770d321bfc093812b072e0ea6cfa9814872f0c64368852d0a750b0600382c115650e36561803719450db617984c486831cec14d99f52fcd0bc62c98454859312dc1d442998026123a0c1c2f908b905963e895cb109d054e0b2801300b2054c0c1803705324b2cb8186a9131e3164515882f160e3c6a14cc059182d060e56192cb158d054e955815282cb0a7c0a9c059182e) (ReplayFast.packedGroup 6 0x68c99284a10dba1b7c0018d5502ba0bdc14182eb217625941a680bd0896036c3c58833258613e42954117800a045c1ab80e1af0e038208bc05900c6001403c831900b204c4066843906b9018eb8e8135000a50cc36e84a72e3a50e4450801d0026068c031831b02ba045c1d6855a822f00742da85b880c72284a1984a1094e001400994390346018cb8e85d7063e0a9408c821080c70074134831f02ba0ddc25f400580c606340c2800504da0c7c1344005831a061403188a1003a045c99293d90e0e3bf425784a1094e1b7c102831f048e093403686e902ba087410981e31b2200541fd806722ba11f424b83c910ce001210ec145082d081608b87070dba129c257818d264a3bf40c2813100c6228400e805906ae0d440b7814d3226114c04195e71d6e16e426a83d100aa1e6c18a4117831a061409880631142007400985db041a1744af3848b040a01648ef835706a2045c0b79369029a1bd407984a902e6130c20297bd062a118426f91a3074d08160c68185003a22842e8848b0dfe018c101869901d60c7c036823902ba047c13d812700061ba477e834d062a112c9c28321040a2b9c8fe8ae8840b018c0c68185063e004c12685db2bce04c423e97bc831b018c93e87030e121b7410482e6830b018c35f873d0e7613fc79680630e7a1afc39b84ff0e76228400e84bf07ae1024af3804b28da596cb0d40639142007403184a1094e06140c6821d0dfe1afc25f82170092081210ec18500c61b74450801d0e1217442aa418d830a018c36e86e321362284041818d094e128400e86bf097e081608480e506ed061603186dd0dc6426c25384a1114200740c28145010601f426a818d0dfe597ca67858308fa104c14e418d8e12082c7c6418580c61b74371909b1142004ca11820528621c2415585d100b23e3412981a3003a05740c681852ca5081603194230dba12bc00e86ff2f8a085ca678619002201b2031c8a1286651b438187072bce17441a4980f026208741028369027e033403685210962594c031840486d3081438385d10e0605bc9b4941f00da1c944f64367863e01b210ec21d040b051438181410e0e081409380f303fe0eda10ec7070ba2007445083490e0650cc1b384570d724fd408e814d019a094c036820f0dce08721b3c0430e0e174400e88a10692122c38194330aa216e423e8527029a0334129806d0022083a1a4d46d0e06579ca1988a1003a55f439e84bf0e761cdc1a493f51286010c29380e506ce053418c95b306ed0d9e0a292c307ae1d5420043498e061cec39e946d2bce50cc00997bc864715d426c421b8436403a16bd16733e907b60f68f64859f027c9d642a9a5363ada14ec16f02d90a2601f862c850f0a741448e87050e3cca144c289052a39ea09dc4d5064504ce18f823e81df0aa41a4813301de04ec4ee42bf89961ba454b82bf05ae0b3a06ccdb903ea0362189d5d915390bbe96483390dc6057408f852108ce43d42cb84270b8a11f437c424f849e2b0a157cf21000e0aba14ecf27053a39f215ec2bd00a90b269218178857b1b4475b42af81de269c07b8500853f047c07c427b863624449f940a982c2428427b80a90715088e23397b4831f0d846bc8d4705e6677a095c31b00a504560098111044502266098037152d014e1b48089022a3e34073812b02f2042401e83431f1a0bcc12f82eb00b2004c16486e9031e4604135827b05820a7c0298f7705263fca029c2af1b763ec40298f6e855f0a4c84a88f91c7d09ee82e8f9b1fc638ac2b784b68257004c02c8089022a3e3417582f306d20d0c237812b2136152c16486e9031e0b047cd90591fc609ec12691811c5621bc3e788f922360794135884d3146414213dcf8d06860074216825f088245a40b68a7900fa4552095c089022a3e341b4812b055e1a5c7c682eb01ce016400e80130592482c07a86e9268e069c13580ff0b7a0d9c0b4826900061944c87843b04f64232095c6971f1a0bac179836901ce0d0c02c80130592482c07a812b034e0af407f91810626097a164c1a302710456009805901120da42ba9197301e1b24a2d8911225a1b1c1c48115269e0ef20b6c0ff02d904561b0846f00b2004c08a8da703ca0dd40f0cf9b00e2414208ac36900b2004c1cf85d9022a0784177826b085a0eec24e82c8871302242ba912d06d21b24237891128b6465ca2e9193073e0794177805900260e249a783aa871301641bac2c10dd20eaa177cf9b06ea4142044c369003a147c39092ab23aa0dcc0448f8d0aea465c364968d12225174363847d0b7611c49f992c505de59c41c8850529b210741e3408986d21c841b992ab00b2007400983890aea603cb4689110aae11c49f982ef0cde02241dcc1a1082d0e261b487211f1a0dce07382eb2c7e1d7a1b4c36926250b2602c826905924a8a1b4c57506863554896873d0c91018e03183b908420e720b5c16b22710b1e6f98edf0e31093e009885f07122b1a110c521058d0226390851f0d921a6400e83730a5a022423e84f706d20882002c0030026093c230843b000a376a163c013034634cc68f82931a510b061608ac3058e2aa21c4d751157d05ae2ed91208113004c00380ef14e60e24044816b14c9150e0a98ac4851f091c1478ea5048e1532147c2470a9a091c8048247051e3fd229bcae5000e326a296c0130346))) (q (ReplayFast.packedGroup 6 0x152c346839d09620c2c196812e81df228425f40df810e00e402c8653082a4ffc32840bd8d3e10ea03fc2710be500d601a819b07bd00d601a850900fe0fdc298407f88e601fc284941a80ff016428483550072004c28d85b90d9a6054c07868f0dae0c2a01ac0390026142401a86c904465434afc87350a120164009851b0dae144a01ac5090336041401c8013006a01fc2e3988900720074348981508ca13ca03fd27900fe11ca01ac01d032a1c1c01a86e1070d02ce2dc8054815717dc2f9403980b202ac2ee80390166066c08240b380b202ac2ee80390092004c79b835f01c63cc40a68104807300e4043852324f20ca405980130156160c2bf87410af2016473b85dd0a8214fc9a094d30c96440c20d82b101ee3a0201cc0590156177420d819b010e148c93c83290166004c2c1857f0e8215e473b85410a7e40347989341219a192c881869d05621acc3568038816702ac2c185790e1102ae055857b29a60f7a055c54100b2004c05584cf316d02ae02c8093802606aa047ca7d05a22aa2040c47f08f6548c05d4063800a020437180630e050206009808080c76664002806300fe482c00983b91de23d0cabf80ef04fa07cc99d8db080c7001490580630dc61c1c0498575333248742df808f0156016419d8db081570074245831f065a09fc22b86cd03f20bcc2b38229056a182c26d40938cee04c2031c3190e9d00160028063012602f437193250246037c05580b3024e0c7c2cc835722a502ce05980bd01be0014031812301f24c9437180930d220074055812705e60c7c2cc82ad019a15cc23b80992b71037e03180bd012602cc00986bf06320bac0d19408817b02cc03180051d7a003494f80ff00c602cc75e811d001a005477e8093002602f4079814b0346037c0668058817b018c00280b31d7a003494f811d05e63bf4348801d017a01640a48707019a1b141ab86e10ae611da05ec0630166024c00981a301e5024e086926b000a650408b80bd0766024a08bc11f00c61484059810d2fb23af424680150d220074229410d821a047c29080b300c60074371932531a215d423394c709160bbc093410d800a0c64031873b0d7e02cc14f811f002603fc3719325024e0ce418d83cf02c60bcc137844124261ca416540ff86321cec75e831b05e609bc3628476817b650437440b3817a018c00281170166016418c865d01fe16e40868d5506ae3adca11871900aa1c1c33b8dfc821b02f47ac800501660c6407f98d503ba018c02c865d022e046434c810d1aa903fe03180050166016432e8117017a3d6400e86b90d82115c245857301fe052c090812c81ff119c02c801d01fe11f40a0835706a20534254812109aa0c320a0c1410452060c38c8cfe828311dc7c58f1f0e160a1469e412d803a02f47ac8117029612a403186b908a5043607580590026106c10c83d303723dec0f68db4816702f47ac8063000a02cc18f810d03ba215c96480aa821b02cc03180050026045c909992502320434096413580260ef2096c013026a0ef2059c063000a004c08b9213324a02f47ac86bf0e760c6c9f38eb704de077c38c8e250e26043405983b2822f018c00282e9023202f47ac81172b7e04346aa8145025a49ac1a8814113f23b9a0a0c063000a0ba405e8f592b7e35540a28edb00c600141748d55007a596c0a28141037a071a096c063000a0ba405e8f592b7e355401e965b028a05040b481bd05bd045e031800505d204b418c831b1d6a051408b412d800a018c1748d55017a018c00e812d243a116c25c412d807a596c0a28141017a3d6400295bf021a018c17481190d32007420c989f0116042402b86c108fa4e4c24581bd038e064c09680590e32060c91a4119817a018c002801d00261b7c3c4942f0a521514292864523be4fcc0d180cb0e2204dc08c8428817b02f40c2800500b20c640669423029a12a438388a70dea053c031865d015e007400982db031a139c30d81cd02e60284347848b0646096c21587f6831b0c640f3418580c6001400980bd2426649413b83b6826b09ac15c40bd817a0c6c05e805900c6001417480131aaa051408c83bd241609dc19782b8823300f40a08063000a147c36f87070aea603c0e340bd800a02f413784c4822f3ad418f873b058d02f60028319019a018c174813700c6001418c80af017a0ba4070c319019a02bc11a40bd80c6001400e803b0d8a026439484d5011602849fa86c108fa645c22a993680c7018c02c80050e121a8438186dd24fa0b0c02c87090d423e32031c0bd00c63e3205ed27d017a018c98940bda6ee426a031c06324fa00143849875001a06da049c6e9069a0c4c54b406380c60c7c00287091a6a0a3a041c3d70125018e002927d0e061c2497086dd00c634d417340638632052cc3b8e8d05e60a0c18d801b07a209bc13a4005800a018c38492e10296082c9894063800a50ec450801d0026018c08b80bd01c202140418119068601b4290813502ba65043748003030a355417b869105e60bac07a84771266110447786af1da65eccbdf844b0995061600e987703fe160c36e85b5032904d608b80bd01c20c6c08cc31f0da61cec39b838f031e3584c7d872881c302f4002814b2692047c08e806d1d7a01e46aa40bd822e001400980e1017a3f5c0a540bd800a038408b8063002601ac106821f31c2) (q (ReplayFast.packedGroup 6 0x1c6c05098fb0a2205cc29d82911a31023601f80350076023418f80630e760882046c03f00760232049c03f006a00ec00c8d6f1fc63e6c118905900c60236247931280c70c7c39c8172807f00d4a6098e104a61bb401d84c5063e0bdc2404035806a00fcc708e24807f00d47158e0705220a146f68e2701ce4d1c6ff403b806a006400e805900763404715803f1c0e076414982851c7e3f7439d82f52a5605542c480ae807f00ec02c98e1007e020201dc0590076018c37698e10da639dc81a86db055218e418c80fa80c7018c043c01900b2014c1ab816680c70ffc1fe806300e34c4c1648f8c80c70fdc02c801d0af61cec057861500c602341b081730e3213d4b7985891d6d014e00c80531fb501b601d809b03f500d60368059006a01c46aa8299082d01c6036831b00da016400980710126069c0028691053261743644071812601b402c8087006a004c04b957f007a039c8ae8109068e11bc7ae8f531de207d403840978126482c75e8efd02b1024e0368059006a4c4c14c813880db00d405680191c420ccc036408daa5602ecc0a406380c6355405d952a80db00d400c80ad0716123c0568035003238841c5808d0cda054433c8657010e0bfc009949300da08bc17085ef0a723eb42b08255187d023601a8019015a0e2c046848f00da4c4c11782991de10236056803501c1021e01a80ad0032021c710838b041a19dc1378319015d021e01a80ad003201641a1825f041a021c3388276810f00640568343006a097c106808d00ae021c02083c10115021e00c80ad068600d412f80930cf6021a049c019015a0d0c01a825f041a016413b408d803202b41a1803504be083402c82770cf6023404980191cae394c7348e6f012e15ac0b24093803202b41a1803504be016410682770cf603447ab82991da502361a18e6d01a2422a036c0191eee3fcc1498fe2806b024c04b8035227200fc94f80ad31c2020402c801301520a64805806d090e40d40468eb0815363847924093803200fc01a929f1fe66384056808100b23c4c14c8ea1052a402a043c343015a101201ad8e100323f6cc7080ad03fa079401f8081068661dc01a902b1f7a40c42c685ed0abe1f22040c62d00a100d632b81fd31c23ef4c3b902b0b1a07940098059068640c401a87810cbe3974812842308c20214169406da10a0a547674053a5663e12028c019206204a471240398e7624741f5401980320c6c00c823f05e6355400c805900a200e400994fb00320bb402c806d047e014c04086c908fe00e4233846f0472140c18b81e080a300e400c805905e608fc00983b880730bcc176803900a2007400c8059010201b4364822502da021c11f8134810f4b2403082b480a30064179823f1aa900e600c805901020bb403686c908ce516c11f823900a6597c26b4035807240aa00cc019006a1a1404040358032134c01a82f306323a3405e80ae806b006431582fb05f204f417983191d6e02bc05e809280330bcc00c80871f19006605982ed006a18d42c1800b0c460154867855100321b1c365873d0b5100d605982ed06da037c39e806d006a200ca86951d21dd00d617680b301be01b439e860105f60be41798051280e543402a8eb72d3a00d405440df863e02ce18c836d06ae0bcc20b836d020e121431a850d001602ca05ec31905e60db41ab826d0cba037c02a80f1000a1b2423382fb017903c67ca813681bf0c642a0980f0b720db4136865d06ae0bec17980bd837a04dc23e81828177007427683a8812714342339243051a0fe2043c08100b239dc18c82f305da021c1ae823302be1bf433f82a90c45021e04082f306ae0a1c04080591cee17fc1548054810701640d6870881030d1411f80810bfe0af418f4081868a08fc18f8081015a0d1411f8511090902061a282fb05e6020424094c102e10206099834480ff17f42dd406db2be0062031cd55302a4c4a024c4a50b3a125a01cd0310cb240ca01acd691a8a0a2c68c4019802600e400c80350d6a001c00281a724160afa01cc4bb003100d601a8005020a004c00281a71d1100d600280190dd226b437497448033001400981a1003204141578e88803300d400c8013000a068401c831f00923bc40318e89052e08b41334049848e3c9200cc013000a068400c804925ae3a2418f806d1ec60a547a14019802600140d0807f25ae0d9c00c407f802600140d08ef103ca11bc040403588de004c00281a1006a01fc0f280491de202060408f532afa0c7c0384049802600140d088ab0092039c79a80830c6a01b2041cf871ec501fe01a80631a6a64943844063802600140d08039063e01fc1dc80051dfa018c2b6407f802600140d081388073001435f850f2afa548c89c80ba806b004c00281a129de00140784009ac2e066c004850724f200e4b1c808307de120c7ca803500b21774009813d1c5d00e602c80090bba00e4009803500fe020e00480590bba024c01ac00903360164362839a8013066c0cc8039010e016420d8105006a39dc0e592792cae002404180df101662fc05e408397ca002601c8059006a020c00990190cc2194c73b80f30a1620a439a800881e706543644083807201640e5800b027a0154284808280130a8401c8059006a071432980131cee142c4148617219a072c00680090336066400e851b2ace03bc11186cb220e) (ReplayFast.packedGroup 6 0xaa012c1a900b2009407d802d0056144403d80cd09e100b601280d9005a03ec05581a900b202fc17e8080805b009407d80ab0352016405f85f705fa061a012c0ab0352016405f802d004a037ca958019035201642fb8309060e03d498981ab04da19dc02a934702ee002c1548b8f2cb633cc1fc40f5804a0064ac2802d01be54ac1aa81a900b20a6c07a819f037a4c4a06fc02500320d540d48059020e17dc0c380818bee01646aa8f8d0cf201540408eb6804b00b40d486270c2e00ac2889257004a1264111811b01be358c181411b8e361444015805906aa049c27486d6804b1444012925681df01ec0ad4025805a189c30b81b5035200ac02c861105fa1a4436580f5033e0094141801b027902ae01f947d01de02ac08340ef801200b40d4947d005654ac041812f052603c2055c355003100b60e381a900320734136805901de00b405581a503120ff4384811b03a21b1416b85b8834b00640d281cc8237071c0e6801901de046c0d2c20d015d062605f805882370164136872b023600b424580ab0352146438384a7017e0ffc38590a10e520692077c1cd03521c6c0c48617005614440d980ef24ad074601685f2839b073402c82730031073600c81c7005a185433b801d0ab61c1a0e5c1b3017d071e0d481c7004601620e3c0af03520164394809f0075071604980f70cb202a20d4c009035106f60a280ae8353016400c8f31015d001600281a8836f001410d4073800a01ca0d6c005080506ae002852e83430014178419b800a0c020ccc005081d064e002876483230014268418f800a16520c6c0050681062600292d4830f00143554185800a145a0c1c00503a905d60028174816300140584113800a044a0c0c0050d1505de002858e82e700142a94171800a1c9a0b3c00508b905960028ea682c700143584161800a06420afc00509250566002992082ab00148364153800a09920a8c0052e85052600295e0828300147d2413b800a11d209cc0051e8904de0028744826b00147314133800a35c2098c005202904be0028fa8825b00140bb412b800a3b92010c005004104a60028310824f00141874123800a404208cc0051f71045e0028e2c822b00146e94111800a3bea086c0051e31041e002830a81ff00147ff40fb800a0d6a07cc0051c6503de002907481e700147e340f1800a41f2070c0051cc9037e002835881b300141af40d787aa5e22015c005003200ac33198b70c42043a015c0050012198c288871b1c5e03340158d7321421ca2066c0051ae902fe0028e2e817b14fc2a583308177001482f40b3b036115a000c005000102be002802a8153001483d409d800a089c04b8492813719ccc934099873e579a04bc5750369024e0029078811b00144794087834e00fa041c0052099020623f847d059d01ee0028d7280f300148374071800a5e9a031c0051e8d014e0028da480a300140c08022807f00147a6403b800a62da01cc0051e1100d60028dd6804700140d54019800a4062009c0d91b72004c1598db6802707dc42240058032008c01c800500b20d5c710808100a201e473b862b2a860cda002c0390046006400981a7034656cc00280350dd200ec18f815d0e36014c031803f049d018e01c80130346069c0028053071a00ec18f871b02ba00d4374811f0046006416082dd06721b9c08a83150312001400c801d00c5014e01d831f0e3600e400981a302ba00d437481a7023e00140118019003a014c160811106721b9c0c4831500c71444232838b03e21cfa029c053006a00ec1a6831f0072004c0d186e9034e00140118019069e57643f6853724821b44aac838b15a21cec9234053806a00ec1a6831f0072004c0d186e905b212f41a795d900f61fb400192412ab2014c574861315a9014e1a6803500760b641a787e9107612f403d8003063e1c6c4f89478807f1b44a03838b0e760f9cccb403b8636004c40680390026068c01a86e9034e00142a180d70072004c0d180350dd2069c0028aa30072004c0d180350dd2069c0028aa503a2054a01ac0390026068c39081a7023e00d400c846906e6052a01cc023006a00646ff8f131b62033c7288f250072097477883431ebe21bc3e787b931be061cbab91811eb900e67928247004600e400c831f1e4a059c73b86610e7618ac384936d017e5c5c29b40398032016418c8f2502ce097419f826d015d008e01c803f0076008c01a814f012634e400c806302cd00fe12986ed29820c7c38d8480807700ec12680390026068c0118005006a04aca328217022a402a01dc0392b660c7c38d81730072008c01a8013242500e601180050032007402c809900720d5c1a98319019a00ec029808d07fe0ff430f804300e244b4a2d813a8077016400286ed1cee0d2c81a403980b2008c01a80390dda39dc36d82a9029d00e602c86c50046001401a803f0e324fd4050809d0a1a4da40a684a9322a3e3401c8086804700ec02c86c522ce00fc01d80590d8a459c1ab8319011a1bb4011808301f640d2046c053262635541ff8326807f016400c8167298255fa01dc0190026069c01d957f04a653040b3403b8026069c7ca8719012500d6046803b006a00fc14c8093849a3c9201fc03f011a00d4126900a807f00fc01a808d049a3e1401a808d049a0a44758408d807e00d401d8093011a0c7c394818f02c2)))) (q (q (ReplayFast.packedGroup 6 0x98a013c53f0d06051c3ac81770a92200c2a5801d021e143420084e507b2019c01480a103a2009a033c0430a7e1d6410d82690156019c2338f8d28b61b8409b819280cf010c2a58549003a039c84d9169099a1abc05e84db00cd043e2a5853f04361b34087814682ef051c341854b0a7e086c0e4817702f61b34087417ba4f24efc0fb8141828201e20bbc1c9277e49e410d817703ee050476941778392152c29f81718d9a4c4a0a3c67d0d0610140e4812d00f6152c2a4853f043604f411282fd028e516c0cd931304fa012c248413d8a9614fc6aa813d1f19051e378859f0d0610140e4812d00f6195c11282fd08be001c2ce859b0a9614fc00e8795043610fc233838307e6069a0a0c43d038d04860bc815282274d94277410b800619440a040e3a88a051c08e817a812303cc0bc4059800e016201bc0ef0b5603da003c265012200dc003806902e20672048c0370a46038c07780690121038e133803724f21bc408580e322f257a4a2d85811c1e044a071c03724f200ac08585ab01c615c429a40e381c6044e01b92790056072c08540e38216119c01b85090a361bc413287212602099c93c801d0406383ca63945b01c6548409f829c8217119c01b85090a361bc413287212602099c00e825504a65a34085912d092a057c089812102d9044e01b850902ee08c2085c03704a607dc0bf850904620994390857102160514089833d02ed099e0b882658db200da0cec19d0355097e0db811484bb12b40a181bc84b716f40db425583ee5862129c1f72bd1075632b817882b7068c38241218242075201bc007006e056a127c02b044310dc22482210886045211fc177285206f20e8d89107aa55ec03d841e838f111c0b4412383a206f2050c0a107ee08fc0c381230075028611f8bc1015e09340158029030e071c39486d5010a01e401d80a1088e10f4336843102d1093632b80d8848f112403c423f912600a211cc20d02f108d6222807e83e307c401541ef83de00aa119c17f0a6108c60bf8532836f0f540db422f8f3220141d8405b80b6022a116d279005508ae2fc802a8453160410241d583aa12c2111c269005508860da8432843b06d40de41b7836a10ba0d0c4a52479002e0d9800a813b02740ac419983424c4a041c4b3010502f605e945a806f00dc0db415789ba055a012c0250331071e10381c6843700943314219804a17c2045c39f011508461cf8460840b0e7c1c24203873e179206fc3c501bd07f61e380de83f7113406f41f9877e037a0fbc37901bd07d61be80de83e70ed406f41f18bb2037a0f7c5d501bd07b62e480de83d3170406f41e786f6037a0f1c5cd01bd07862e980de83bf0f0406f41d98786037a0eac39501bd07461c980de8363007422b417582ea001c4da4011836200420e6d5a3270106de291808c8347176c06f406580ca077a0b8c02502e105fe22c80de812706dc04941178d02045a001c1a3000505ee0b0822b0d7500e602d8192804b00e401482890049055e2758045080103ee0bd817d02fe122201cc51101f5009e0c38039040e009a092cf310051048e10380288233055c55240ff81fe04640914117824a00aa041c4fb273d00a600c81170052001405d80d8805300640c3820303ca03640148082822b2a6c003812681a704540698134834710ec00381a2839716ac29a411780f6072a069c0d3019e045a0e5c0d9003106161e480de82d305a40038ad8825f433406f40f388b6037a05dc45b030a037a029d1db00a500a601a80f30ce202a433d80790cae19dc04985e9064a038406a803f01f222d448680bb025e0a8c2b5802903d2103435341c7830e092208cc1ef023100161e68004837b0f2c06f41b9849610120dac39101bd06ae36480f0813f0b8c166809e835301a407740b180ae01040584005800a037a004c0090581023e004808e82af00240ab41a780120cd20d2c0092e65068e004855c833f002467d419d8012431a0c4c0090345061e004826e82f3002413b4177801206720bac009143d05a60048c8c82b70024609401b84164c4c2eb820b21fa3552005c5f700aa1a24005801b07b9043e0bc8f8c81fb03f4286816d0b864472066c269082202aa03dc07b24f20574046407b9cee0334087807a819b033430a857d02b6043c73b81690396156ca194169819a043c1f78e770c4202fc18496f31f19033673b810f004501ee066807a82b718340ad80aa80f7008c03d83f882b706e4097413d88fe1b3209bc1b103b6136ca98410f9cee043a093c009181d046e0bb80ee821f0ff4023817507fa011c877803a808b119c022912082170f3406f41079eba3d5c1d18f52810b021406f40ef86c603ba082d34d01bd040e1ea944b01bd03ee38d813681eb004c05540ef8012305a06fc1030012303206cc009021d02be00481a6815700240b4408980120222053c1b502750236004808c812f02ac00e86df00d2147c085836f0c8218f490e942f0e06175c2928669012e029c05781051aaa44e4b568404815f1c0c04b84b5015e35549fa8152815f002469a81ff2425021e00480868157007436f85290e0d027e0048a7b000e2e52040c121228101fe004880c80b3002454b402da3ee0cf403f81588057002420540258a220334015400983520164012803b001200940d480590046027c39480ae804b0024012402b81de) (q (ReplayFast.packedGroup 6 0x5740c68040813717e404d40bd804e06e204dc405004e054a041c0570115012e0818168808f3eb47e581eb211101160f4802a8073038406780f8802b011400a808700fe011c0c4811f03f2052c1b58038808f01fc0fc836b029e00e6075808303ee02f200ac045004e005401c8047040a03242bb80cd0001011e0138181008e005402280010322033201cc015008a00fc0578189023e00e4025814a80730fbc0648015007e011401383f107da0f841c0812d08ce02bc0c4811f007201062908303277100e60d980af08ce062408f8521014a05f427b82272776141439089050b42531c04d86af018609a407a4015807e01140c480af004e01040a283ef003a4c4c114847907e2119c09683e1002a0e5c02b93830612028a00ac041004e011401f80af028a4c4c1f083ef07e204b411484790192062400a8467003a010408f852102f201f41818488802b009c02080c904d219ec055803901150036006801532526602061c211018659d2064c027030102d671c8e6b019e3772022c0450459026605280570191024e190810f009a46b2022c059004e0fbc1f8812d07c20fb40224067a9be02d2026c1970246032c0704045889e195c28a851b05b203bc03486510006042c09993ba804f44e40138045009a11cc103803500ea035a026c04d02fe0112026cbc1008b021c013c105004e019c04980d3008a024c0b8814d05aa053a022d13907da1614026821b008a038c04c847f03460652071c189023e06bca1d814b01f60214264821081a7024c89c802707c20fb41f883ef020a16140268045035e09a40798161040a0264a1d80d30312028c08f80fb06120c1448282a681a7024c01380f3013244e413483f107de01340b880e28147062429080fb09ed024e89c8067004e0fc41f78585012609a42eb8161044e126a049c067020a1c24c3b800080cf086c08c80ef0d5203c4033821b01ca1b22033c21b004e0f841f683f1020a16140269139008a06bc1348f25023203bc35481890a42028c03380928147148407d809389ee514c81a406780fa3c940c4817d2ca5009e051821b004e019c08c4027814644e401380850346056c25581bc804f44e404980270146161402681af040a143492580fd00fa05bc069855102ee092408485d72f8a01840c74109848e00aa069c58509da06c2049c0a3020a161410d9139035e095c2fc86070126034c2ad870281a700ac08c80ef0d5208d484740938232021406980ef0d52024a069c55b02b5028e2c2804d043644e402281af01a6095c12581090d9208140b583fb299e02140de868f06ca1294a1480a307f1042606986070bf2161489c80e50d7222840d840e5820a086c2c294530bbe516c072800081a7161410d802701a6465c36494530bbe5a040fb80e52692001c08481c9028e00aa084c02701ca04140269139008a0424a22811322fe063a072c10502e20394089c521031104260d78109016e170c0899383031104260d7876b026a04da072c105009a01140d781710b461b0c15b818881a7009c0829139009a16140d780d3040a026428686b9287605dc2e19929031214841d740d3a272009c026821b008a07dc04281a307f6533c2dc821d037a1a3c25286f52852042475b80e507d2034cbe2811702c2565404b90ea81a7072432780c9049e034a082c04d043644e4022851b24f21424015813f00d205ec0fb8085020a05fc0d183a5043a06f412e823f0956042409e80e5299e068434783f902a905de0138177080d05ee2c2804d040a086c09f91390a3606bc0bd847f0d7250ec23183ae82f76614239413fa4f200ac28d821b02321614026804501de1aa409782050b56066c9259617027e05ec849419b805603bc2d585850436516c707853482f7531c707417787ae06c20b8d139040e04320a3c44920a904f638281f3096104de48286ae826b058405283648013112c2218168800f001c004408f800e023a091c00703a5043e00381a68203001c0d240b5800e02d206fc0071529035e00389ac81ab001c55340bd800e2a72049ce3f1bc2035484740719c4a03546e5405f84d206fc0a940498af20642013c54b0a7e086c04986cd0a1a516c37080bd0b8e603c013802b003a01c4024951d016e043c1f9805f01ae07dc06f40d78892040202fc5490a7e147406b831d00be0312087c59d02a9012605e821b004e00ac2a5853f01261b34286945b0b8e603c00e876b080a101c840838303ee0f64224810100920552080c0070dc200741f980cb03a604d2049c027005604dc0498123080a086c013802b00e202e409b80bd0a7e1d640878f8d02024c4a09bc54b017a00742a4825903da009c015821b023203bc3548449211d048e05e80270056152c2a4821b003a048c0f68259026e046407786a908920dfc82941378246164c05e8027005608242124123817a009c01585490a7e086c09b8119027a045c103849b0246112407785ab0d52421a09ec0270056086c08c859b0e0203bc35480792126197c84a4137804e00ac10d80bd00e2043c989813d0096040600e80e70202042407e807d0425043e2a581d7033501c60388118817b009c01580bd021e164c049410f804e109401540bd804e05e2033c0ef0d5203c2013d279277e009c0a081e880530924b7f40278d06152c29f821b028e05dc3ac802702e2152c29f821b0a1a) (ReplayFast.packedGroup 6 0x7400d85a700d2563c001804d026242440b782490d5e01dc073800c8037000c21b866510c2024c08a963101a90046003822d02fe086c08c80ef0b561aa400886f705b20162008c007045a03bc0bf844f10f2219402c91bb0006013404a4007807e00440438007028a0002008c00f043604640568437007e02bc0c4811f029601ac03f84fd0a5620e43c780dc800f003c01183f7016e088c0d680870036001c0a7829d27ea04740a640078036021c00783f70046088c0d6805304360fd405c80b7002a0624290853d000e085c10784a3006a020c80e89112485001e011800f037e02e41fb8223035a02dc0c4801b010e086c1fa8015000e00d40ca8215001e008c05c83f7035a02dc29e801525361ae400840078946062429e852100fa020c921816d0bbe5a0404082bb000e402a041c11901de1aa40d5407d823203bc35484830355006e043800f00460fdc11181ad04360f941fa80b9016e005403e86af08da020c0c481450146120c9c1801b06121a5401094cf037e131c08d40838046088c086401580460052015c09b005501ee9df802a8007195c00140778cae042a03ac1e3005501ce03d802a8037006c01540018cae0002037c5730055007e32b801e80cf195c0e74065a92a00aa02fc65721d5014e228802a809f19ec01540498ce200aa01cc66d005500de334802a806b175c01540338cae1932017c67d005500962e7802a802f19dc015400f804a03cc011800f0bea017c05580770092114400b853f10ae00bc0e08083006900be096809900250096007802f0aea005c01185f5004a06fc096853f0c0600ca017c00f002e008c2fa8025037e04b40a9853f0c0600542c3823903c200fc45a90cf005e113c000402f886e00bc1084025804600ac00785f50a8214fc05581210af2160c07b85af0b5a07ec07787010dbe192c0e240178046005400785f5134a0dc400b8153006e0094284844f0a7e07340198239007100ce0e2802a804b008c00785f5002e054c01b80b50046003c2fa801702a600dc01980af002a05e40f2879b004a07ec042826100ea5c1c0c240258046005400b800f0bea161c012803706e21e6c10883d50c1e1b249ec8707086a1b7c00f40378066008c00785f5002e054c00a89a524f203cc024805f0312148401b80ab0a7e013c0778065032500ce011800f0bea00541b8803308a203cc024805f00a639444be968b024500ce0078023002a005c2fa815302f207947a980331bfd005e00b8023001e06fc05581c10b0615e403380f300de594c02d80fe80df03b408d40678046003c0df8179001e008c0df80ab0bea15e400a837102c2019c0bf80af031209e4b29814505fa0592033d31b0055005e0078023037e043400b845102f1005e00785470046070400a85f506e2043411b97c90316005a019c0331de2394403381ba802f048c728400f807e0064011806f0056005c007843702f20794039808900ea18141f1860703f6025c07784c10b560b1403f409782f201cc4508163012e02d611c8000812f1c1c9ec855b086a067c0a84089804600541b8879b00de05e40f280250056005c00780af00e601d4000860f028a032498986c91142058c0e240758046005400182110ca2420c44d8fb280e7081c000406f801e008c00a80f30bf21e6c4d2803700de01cc0b081af04d219cc33d80ab3036013c077855b03fe02ea037c06f0312148405580190cf608dc02780ef264a076c0c9404f8cf616c41719056806f02240c44017801e062400b819f02a200b200bc023001e005c2d38037009e03cca1780ef0b6202ac037c2690031013e108804f02f20062027c0af010a000201bc5a703f6114401585ab285e03ba00bc01708a2013c01b80f6809f005c228800f000100de11c8018802f003c0118015002e03cc2fc879b01ee19ec8ea9653012e03240274017815e084400b902b016a02140bc401783b20002007c023002a10dc93c817f089e00ac0078017005e01a407785ab006e02d470785490a9e164c2384037a4f205fc21b8023002a113c0078017005e070c065402f8056000c3288e3d2122377c84180cf0b4e01d41d08e6f0ee6032c0cb8174802f005c007803702fe01bc03a81e524f200ac2278023002a10dc02c809500061944061802f1ea1030e02c91f90232199443080d533e2035c9b480de812b01a4b7880ee806f003c22780371b9e016403480ef05ca05cc065960101ad00de93c844f000618da00bd279015605fc03b800f02f2372a007d2790056113c0bf8509086e01ac00b8605001e02ac4be85af224e199c434878d0246036a007c0170432008c303860500d649e4015844f02fe142400a8437006e003c04a80ef098216ac4008667024e05d443482e5045d00de8799127028a048c0658483003a397404a824b0d924c4a00bd2790056005c055817f0b5e00dc2848023002a1024275851b21e6050c06181792055005e01b8023002a1424a2c9279089e05fc064807d224e031c0918016806f05fc4be80c90a12008c00a840907ae49e422780368193082c1068152806f003c4be802b006e0256034855b0006194410f9032802f00ac73580170b5606a432840179cda39ac32c8e6e801f005c007998080cf02540334039807200d2061d4c707b5008e00c80d90cf2030c01180a1007d030e09280188083180429084f12776))) (q (ReplayFast.packedGroup 5 0x1e2000c019000214240018530800300140008223015609441248007000600bc20895a903250006001824703aa000400481b5010e001c0018085037900060018f5703aa02bc0428000800b00640c3800700060934039800b000a081c100822d000e000c0578111027204ac083803100c5002e00c824d045a01cc0c38007000600141038085001e101405f803900160502007c00300e6001c00c80a1020d00362258449025e01fa003c00d000e08b4046400d800e000c0068019002e012408186cf00ca12b424f8399230203040078011044602ac13593d70115004600780170436061c01d804100aa00d401280510a1a5a1a007c003121a08240c380bc801b001c006822d00060502006c15d000e01140f7807503e20034270814901de003c024802d28c204a48058339013e023a007c15d09c2052400381f100ea0114008806f001e061c00c4011800e07c4055815d0292011400186e703ba00640c38017002208dc11d826b03be1012006c007001a001c03a8045002a00742454015800e07c403a804502ba000c0a48019030e005c00786e703ba004411b823b080a07dcabb801a80231b9c2a8846b000e005c0f8818700ea07bc022815d0a42000c053813b0d260a040148199030604b402191910999003e07480b2801b01d4022815d0a42000c0248037035a00b4a3086550042055c2fd4007800e1124221800304be0044007800d2b1e0564065400d801a004400e800f000e112c00a84e3000e1124225823300fd0056ac885930006005400f80331c16019c0b380230bf6055c01088b51a6d008e284807e802b0f540ac87210c8e0054284808c802b164c00184f70a0a25e474a4011800e1124225844300060042007c0070892110c2258003001e0046097804a801f0034008800f0006009c1218404801f001c2248593001a017c0da82270066004411281b30006005404e800f262607d401e81fc802b112400181b70896031402b8071047a07549ff81a3031204040774011801a089411381b3000e112400180b9047609141208011002a164c019805f036e003c0628061041e006e13580aa801f003400384490006003c12d401580061092008c0070892000c008810331220882008c00d0482089c0d980070892000c2c9803300be06dc03696a3001f057c04e80e7262500361268018800f01e4001c019001e008c1248003015602e4003800d00b6004402781928023000c0ea400d80060242003c00f0046092400180ab03aa013c2084003800e05fc116800d000603bc02c805d01ad000e003822d089e01a4ac7800301510036003822d02fe113c0078023017202dc00a801100d2) (q (ReplayFast.packedGroup 2 0x15c007400b800600040028009045610140f3802b0016088c05e8007015600fc006800f2b521042007c00300020014004802b017a001c023832b01a21bea006c005001208ac0008003005602f4096800b0366088c20280072b1a029445a8013016201ec04c400b800a00241158003000e00ba004c003001a) (ReplayFast.packedGroup 0 0x5800300020014004802b044602f41158007015610449eb808b00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39484 : (runProg 6 (evenMask 217) (s39484,get4 s39484 0) p39484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h30 h64 h72 h78 h87 h90 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R (R Z7644 u24 24) u92 92),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z4972 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u102 Z1990 102),(R (R Z5526 u23 23) u87 87),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2726 113),(R Z6934 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z177,Z3868,(R (R Z7816 u64 64) u128 128),Z177⟩,⟨(R u93 Z1299 93),(R Z5081 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2202 u108 108),Z5756,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2889,(R Z7183 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4248,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1505 93),Z5196,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2335 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7318 u16 16),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z755,Z4618,Z755,Z755⟩,⟨(R u102 Z1774 102),(R (R Z5328 u23 23) u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2556 113),(R Z6715 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,(R Z7430 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7674 u24 24),(R u65 Z31 65)⟩,⟨(R Z1067 u29 29),Z5015,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2029,(R (R Z5555 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u102 Z2774 102),(R Z6978 u24 24),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3970,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2233 107),Z5779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2953 26),(R (R Z7226 u64 64) u128 128),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4382 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R (R Z5223 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6246 u16 16) u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7340 u16 16) u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4720,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1841,Z5379,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R (R Z6767 u16 16) u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3454,(R Z7456 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R Z7729 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1127,Z5040,Z1127,Z1127⟩,⟨(R u8 Z2058 8),(R (R Z5579 u23 23) u87 87),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2818,Z7050,Z2818,Z2818⟩⟩,⟨⟨Z341,(R (R (R Z4136 u23 23) u78 78) u87 87),Z341,Z341⟩,⟨(R u26 Z1414 26),(R Z5153 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2250 43),Z5810,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R Z7255 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z593,(R (R Z4418 u23 23) u87 87),Z593,Z593⟩,⟨(R Z1623 u87 87),Z5268,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2507 113),(R Z6312 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u128 128),(R (R Z7360 u16 16) u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z928,Z4921,Z928,Z928⟩,⟨Z1879,(R (R Z5424 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2660,Z6801,Z2660,Z2660⟩,⟨Z3498,(R Z7526 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7776 u30 30),(R u65 Z126 65)⟩,⟨Z1145,(R Z5058 u78 78),Z1145,Z1145⟩,⟨(R Z2100 u72 72),Z5679,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2863 u24 24),(R (R (R Z7136 u64 64) u92 92) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4196,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z5178 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z5861,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3033 107),(R Z7296 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4563,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1678,Z5297,Z1678,Z1678⟩,⟨(R u49 Z2524 49),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z986,Z4948,Z986,Z986⟩,⟨(R u102 Z1970 102),Z5480,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2677,(R (R Z6883 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3609,(R Z7593 u92 92),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R Z7650 u24 24) u92 92),(R u65 Z19 65)⟩,⟨Z1028,(R (R Z4976 u23 23) u87 87),Z1028,Z1028⟩,⟨(R u102 Z1994 102),(R (R Z5530 u23 23) u87 87),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2745,(R (R Z6958 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R Z189 u72 72),Z3876,(R (R Z7836 u64 64) u128 128),(R Z189 u72 72)⟩,⟨(R u26 Z1311 26),(R Z5086 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2206,Z5760,Z2206,Z2206⟩,⟨Z2893,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4260 u23 23) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1510 93),Z5203,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6168 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7323 u16 16) u30 30),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z767,Z4680,Z767,Z767⟩,⟨(R u43 Z1789 43),(R (R Z5334 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6736 u24 24),Z2575,Z2575⟩,⟨Z3394,Z7438,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7679 u24 24),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z5019,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2038,(R (R Z5566 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2778,(R Z6997 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,(R Z5128 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2237 107),Z5784,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u26 Z2959 26),(R Z7231 u24 24),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4396 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,(R (R Z5230 u23 23) u87 87),Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6256 u16 16) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3163,(R (R Z7344 u16 16) u30 30),Z3163,Z3163⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z5402,Z1856,Z1856⟩,⟨Z2640,(R Z6774 u16 16),Z2640,Z2640⟩,⟨Z3460,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R (R Z7738 u30 30) u92 92),(R u65 Z69 65)⟩,⟨Z1133,Z5044,Z1133,Z1133⟩,⟨(R u8 Z2068 8),(R (R Z5583 u23 23) u87 87),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2830,(R (R Z7056 u16 16) u24 24),Z2830,Z2830⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4152 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1418,(R Z5158 u78 78),Z1418,Z1418⟩,⟨(R u45 Z2300 45),Z5816,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2995 u90 90),(R Z7263 u30 30),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4492,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5273,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6354 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3210 u128 128),(R (R Z7366 u16 16) u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4928,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1887 u108 108),(R (R Z5428 u23 23) u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2664,(R Z6824 u24 24),Z2664,Z2664⟩,⟨Z3506,(R (R Z7545 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7782 u30 30),Z139⟩,⟨Z1240,(R Z5064 u78 78),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5692,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R (R Z7162 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z455,Z4208,Z455,Z455⟩,⟨Z1438,(R Z5182 u78 78),Z1438,Z1438⟩,⟨(R u109 Z2321 109),Z5867,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3042 107),(R Z7301 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4575,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5301,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,(R Z7402 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z992,(R (R Z4952 u23 23) u87 87),Z992,Z992⟩,⟨(R u102 Z1976 102),Z5500,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2682 49),(R Z6901 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3616,(R Z7601 u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R Z7655 u24 24) u30 30),(R u65 Z23 65)⟩,⟨(R Z1037 u92 92),Z4995,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2008,(R (R Z5545 u23 23) u87 87),Z2008,Z2008⟩,⟨(R Z2760 u38 38),Z6964,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R Z193 u72 72),Z3881,(R (R Z7847 u64 64) u128 128),(R Z193 u72 72)⟩,⟨(R u26 Z1321 26),(R Z5099 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2214 43),Z5771,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R Z7193 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4316 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1516 93),(R (R Z5208 u23 23) u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6198 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 Z3113 45),(R Z7330 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z775,Z4696,Z775,Z775⟩,⟨(R u107 Z1815 107),(R (R Z5338 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z6748 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R Z7445 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1102,Z5024,Z1102,Z1102⟩,⟨Z2046,(R (R Z5571 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2787,(R Z7006 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z258 8),Z4100,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1403,(R Z5133 u78 78),Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u108 108),Z5788,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u26 Z2964 26),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z565,(R (R Z4406 u23 23) u87 87),Z565,Z565⟩,⟨(R u93 Z1602 93),(R (R Z5234 u23 23) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6286 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7349 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,Z5411,Z1862,Z1862⟩,⟨Z2648,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3465,(R (R Z7485 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u1 Z89 1)⟩,⟨Z1137,Z5049,Z1137,Z1137⟩,⟨(R u102 Z2078 102),Z5663,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2837 u87 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4172 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1422,(R Z5162 u78 78),Z1422,Z1422⟩,⟨(R u45 Z2308 45),Z5842,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨Z1653,Z5279,Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R Z6452 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),(R Z7380 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4933,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1904 45),Z5447,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2669,(R Z6849 u30 30),Z2669,Z2669⟩,⟨Z3525,(R (R Z7568 u24 24) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3858,(R Z7787 u30 30),(R u8 Z152 8)⟩,⟨(R Z1249 u87 87),(R Z5069 u78 78),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2175,Z5697,Z2175,Z2175⟩,⟨Z2873,(R (R Z7172 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z470,Z4229,Z470,Z470⟩,⟨(R u93 Z1496 93),(R Z5186 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z5960,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),Z4584,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1752 u38 38),Z5306,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u49 Z2532 49),(R Z6590 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R Z7411 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z999,Z4960,Z999,Z999⟩,⟨(R u102 Z1982 102),Z5504,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2708 113),(R Z6918 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,(R (R Z7631 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R (R (R (R Z7659 u24 24) u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1042,Z5000,Z1042,Z1042⟩,⟨Z2021,(R (R Z5549 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2769,(R (R Z6973 u24 24) u30 30),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u43 Z2223 43),Z5775,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R Z7215 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4374 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1549 93),Z5218,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7334 u16 16) u24 24) u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z813,Z4707,Z813,Z813⟩,⟨(R u107 Z1828 107),Z5362,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R Z7451 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R Z7695 u92 92),(R u1 Z45 1)⟩,⟨Z1123,Z5028,Z1123,Z1123⟩,⟨Z2054,(R (R Z5575 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2804,(R (R Z7030 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u102 Z292 102),Z4120,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1409 u92 92),(R Z5148 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),Z5803,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2975,(R (R Z7247 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4411 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1610 93),Z5253,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3193,(R (R Z7354 u16 16) u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u26 Z894 26),(R Z4917 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1869,Z5416,Z1869,Z1869⟩,⟨Z2652,Z6788,Z2652,Z2652⟩,⟨Z3491,(R (R Z7503 u24 24) u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z116 65)⟩,⟨Z1141,Z5054,Z1141,Z1141⟩,⟨(R u102 Z2086 102),Z5671,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2841,(R (R Z7109 u24 24) u30 30),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4184 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u26 Z1426 26),(R Z5173 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2312 45),Z5855,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R (R Z7292 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4512,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5283,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z6460 u24 24) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3252,(R Z7388 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z982,(R (R Z4938 u23 23) u87 87),Z982,Z982⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5452,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2673,(R (R Z6868 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3572,(R Z7576 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3862,(R (R (R Z7793 u30 30) u64 64) u128 128),Z161⟩,⟨(R Z1253 u72 72),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2198,Z5705,Z2198,Z2198⟩,⟨Z2882,(R (R Z7176 u16 16) u24 24),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z476 26),Z4234,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1500 93),(R Z5190 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨Z2329,(R Z5992 u92 92),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R (R Z7310 u16 16) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,Z4604,Z750,Z750⟩,⟨(R u102 Z1768 102),Z5310,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2552 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R Z7423 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z1009,Z4965,Z1009,Z1009⟩,⟨(R u102 Z1986 102),Z5508,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2718 113),(R Z6925 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3639,(R Z7639 u24 24),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R (R Z7645 u24 24) u92 92),(R u1 Z4 1)⟩,⟨Z1022,(R (R Z4973 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u102 Z1991 102),(R (R Z5527 u23 23) u87 87),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2731,(R Z6936 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z181,Z3873,(R (R Z7831 u64 64) u128 128),Z181⟩,⟨(R Z1304 u90 90),(R Z5083 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2203 u108 108),Z5757,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2890 u128 128),(R Z7184 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4250,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1506 93),Z5198,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2336 45),Z6112,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z756,Z4619,Z756,Z756⟩,⟨(R u102 Z1775 102),(R (R Z5330 u23 23) u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2557 113),(R Z6719 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3380,(R Z7432 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7675 u24 24),(R u65 Z32 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5016,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2032,(R (R Z5556 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2775,(R Z6980 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z231 65),(R Z4052 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1365,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1365,Z1365⟩,⟨(R u107 Z2234 107),Z5780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2956 26),(R Z7227 u24 24),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4383 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,(R (R Z5225 u23 23) u87 87),Z1578,Z1578⟩,⟨Z2435,(R (R Z6248 u16 16) u24 24),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7341 u16 16) u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4722,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1849,Z5380,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3455,(R Z7457 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R (R Z7732 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1128,Z5041,Z1128,Z1128⟩,⟨(R u8 Z2059 8),(R (R Z5580 u23 23) u87 87),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2819,(R (R Z7052 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z344,(R Z4142 u78 78),Z344,Z344⟩,⟨(R u26 Z1415 26),(R Z5154 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2251 43),Z5811,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2989,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z596,(R (R Z4420 u23 23) u87 87),Z596,Z596⟩,⟨Z1625,Z5270,Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6332,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z930 u90 90),Z4922,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1882,(R (R Z5425 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2661,(R (R Z6805 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3500,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7777 u30 30),(R u65 Z127 65)⟩,⟨Z1146,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5687,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7139 u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4198 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,(R Z5179 u78 78),Z1431,Z1431⟩,⟨(R u109 Z2317 109),Z5862,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3035 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4568,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3262 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),Z4949,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u102 Z1972 102),Z5491,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2678,(R Z6889 u24 24),Z2678,Z2678⟩,⟨Z3613,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨Z1031,(R (R Z4977 u23 23) u87 87),Z1031,Z1031⟩,⟨(R u102 Z1995 102),(R (R Z5531 u23 23) u87 87),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2749,(R Z6959 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R (R Z7839 u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u26 Z1315 26),(R Z5087 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2210 43),Z5768,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2916,(R Z7190 u24 24),Z2916,Z2916⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4266,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1513 93),Z5205,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2358 109),(R Z6170 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,(R Z7325 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z772,Z4688,Z772,Z772⟩,⟨(R u43 Z1792 43),(R (R Z5335 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2576 49),(R Z6739 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,Z7442,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z1091 u87 87),Z5020,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,(R (R Z5567 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u102 Z2779 102),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z244,Z4084,Z244,Z244⟩,⟨Z1397,(R Z5129 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2238 107),Z5785,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u26 Z2961 26),(R Z7233 u24 24),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4400 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5231 u23 23) u87 87),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6258 u16 16) u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7345 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z5407,Z1858,Z1858⟩,⟨Z2645,(R Z6775 u16 16),Z2645,Z2645⟩,⟨Z3462,(R (R Z7467 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7739 u30 30) u92 92),(R u65 Z70 65)⟩,⟨Z1134,Z5045,Z1134,Z1134⟩,⟨(R u8 Z2069 8),(R (R Z5584 u23 23) u87 87),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2834,(R (R Z7059 u16 16) u30 30),Z2834,Z2834⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4156 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1419,(R Z5159 u78 78),Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z5839,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2996 u90 90),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4494,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5274,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6356 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R Z7368 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z934 u90 90),Z4930,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1888 u108 108),(R (R Z5429 u23 23) u87 87),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2665,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3517,(R (R Z7556 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R Z7783 u30 30),Z141⟩,⟨Z1242,(R Z5066 u78 78),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5693,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R (R Z7166 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z459,Z4218,Z459,Z459⟩,⟨(R u93 Z1493 93),(R Z5183 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z5868,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3044 107),(R Z7302 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z696 u30 30),Z4576,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,Z5302,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3322,Z7406,Z3322,Z3322⟩⟩,⟨⟨Z993,Z4954,Z993,Z993⟩,⟨(R u102 Z1979 102),Z5501,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2686 49),(R Z6905 u24 24),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3617,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R Z7656 u24 24) u30 30),(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),Z4996,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2017,(R (R Z5546 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2762,(R (R Z6970 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z194,Z3882,(R (R Z7848 u64 64) u128 128),Z194⟩,⟨(R u26 Z1322 26),(R Z5101 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2216 43),Z5772,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),Z7196,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4350,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1517 93),Z5210,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6210,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3119 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z776,Z4704,Z776,Z776⟩,⟨(R u107 Z1818 107),(R (R Z5339 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R Z6752 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R Z7447 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1105,Z5025,Z1105,Z1105⟩,⟨Z2047,(R (R Z5572 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2789,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u8 Z261 8),Z4104,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1404,(R Z5135 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z5799,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u26 Z2965 26),(R Z7238 u92 92),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z579,(R (R Z4408 u23 23) u87 87),Z579,Z579⟩,⟨Z1604,Z5249,Z1604,Z1604⟩,⟨(R Z2483 u108 108),(R Z6288 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7351 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z5412,Z1863,Z1863⟩,⟨Z2649,Z6779,Z2649,Z2649⟩,⟨Z3467,(R (R Z7487 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R Z7757 u92 92),(R u1 Z91 1)⟩,⟨Z1138,Z5050,Z1138,Z1138⟩,⟨Z2080,Z5665,Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R (R Z7081 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4173 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1423,(R Z5163 u78 78),Z1423,Z1423⟩,⟨(R u45 Z2309 45),Z5849,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R (R Z7282 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4506,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1654,Z5280,Z1654,Z1654⟩,⟨(R u113 Z2516 113),(R (R Z6454 u24 24) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z960,Z4934,Z960,Z960⟩,⟨(R u45 Z1905 45),Z5449,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2670,(R Z6850 u30 30),Z2670,Z2670⟩,⟨Z3564,(R (R Z7569 u24 24) u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3859,(R Z7788 u30 30),(R u8 Z158 8)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5070 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2176,Z5699,Z2176,Z2176⟩,⟨Z2876,(R Z7173 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u26 Z471 26),Z4230,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1497 93),(R Z5187 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z5972,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R Z7307 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4586,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1754 u38 38),Z5307,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2549 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,(R Z7413 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z1003,Z4961,Z1003,Z1003⟩,⟨(R u102 Z1983 102),Z5505,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2712 113),(R (R Z6920 u16 16) u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3632,(R (R Z7632 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7669 u24 24),(R u65 Z28 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5001,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2022,(R (R Z5550 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u102 Z2770 102),(R Z6975 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2224 43),Z5776,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,(R Z7217 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4375 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1554 93),Z5219,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7337 u16 16) u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z822,Z4708,Z822,Z822⟩,⟨(R u107 Z1830 107),Z5373,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2612 113),(R Z6764 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z62 65)⟩,⟨Z1124,Z5036,Z1124,Z1124⟩,⟨Z2055,(R (R Z5576 u23 23) u87 87),Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R (R Z7033 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4124 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1410 u92 92),(R Z5150 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),Z5804,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R (R Z7248 u30 30) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4412 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1611 93),Z5255,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2495 49),(R Z6302 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3202,(R (R Z7356 u16 16) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z906,(R Z4918 u78 78),Z906,Z906⟩,⟨Z1873,(R (R Z5419 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2653,(R (R Z6792 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3493,(R Z7507 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z1142,Z5055,Z1142,Z1142⟩,⟨(R u102 Z2087 102),Z5673,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2843,(R Z7112 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4186 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u26 Z1427 26),(R Z5174 u78 78),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2313 109),Z5857,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),(R Z7293 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4554,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5284,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6466 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,(R Z7390 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z983 u87 87),Z4940,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1930 109),Z5477,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R (R Z6873 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3575,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z165,Z3863,(R (R (R Z7795 u30 30) u64 64) u128 128),Z165⟩,⟨Z1254,(R Z5076 u78 78),Z1254,Z1254⟩,⟨Z2199,Z5707,Z2199,Z2199⟩,⟨Z2885,(R Z7177 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z478 26),Z4236,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1501 93),(R Z5191 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2330 45),Z5997,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),(R (R Z7311 u16 16) u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z751,Z4608,Z751,Z751⟩,⟨(R u102 Z1769 102),Z5312,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2553 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R (R Z7424 u24 24) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z1016,(R (R Z4967 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u102 Z1987 102),(R (R Z5522 u23 23) u87 87),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2719 113),(R Z6927 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3641,(R Z7641 u24 24),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,(R (R Z7647 u24 24) u92 92),(R u1 Z8 1)⟩,⟨Z1025,(R (R Z4974 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u102 Z1992 102),(R (R Z5528 u23 23) u87 87),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2734,(R Z6937 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z187,Z3874,(R (R Z7832 u64 64) u128 128),Z187⟩,⟨(R u26 Z1309 26),(R Z5084 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2204 u108 108),Z5758,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2891 u128 128),(R Z7185 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4252,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1507 93),Z5199,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2339 45),(R Z6132 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7320 u16 16) u24 24),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨Z1781,(R (R Z5331 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z6722 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3392,(R (R (R Z7433 u24 24) u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z5017,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2034,(R (R Z5557 u23 23) u87 87),Z2034,Z2034⟩,⟨(R u102 Z2776 102),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4068 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1371,Z1371⟩,⟨(R u107 Z2235 107),Z5781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2957,(R (R Z7228 u24 24) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4384 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R (R Z5226 u23 23) u87 87),Z1579,Z1579⟩,⟨(R Z2456 u64 64),(R Z6250 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z828 u72 72),Z4732,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1850,Z5381,Z1850,Z1850⟩,⟨Z2626,(R (R Z6770 u16 16) u30 30),Z2626,Z2626⟩,⟨Z3456,(R Z7458 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7736 u30 30) u92 92),(R u65 Z67 65)⟩,⟨Z1131,Z5042,Z1131,Z1131⟩,⟨Z2066,(R (R Z5581 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2821,(R Z7053 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4144 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1416 26),(R Z5155 u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2252 43),Z5813,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2993,(R Z7259 u30 30),Z2993,Z2993⟩⟩,⟨⟨Z602,Z4476,Z602,Z602⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5271,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2509 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u128 128),(R (R Z7363 u16 16) u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4923 u23 23) u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1884 u108 108),(R (R Z5426 u23 23) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2662,(R (R Z6819 u24 24) u92 92),Z2662,Z2662⟩,⟨Z3501,(R Z7534 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7778 u30 30),(R u65 Z128 65)⟩,⟨Z1147,(R Z5061 u78 78),Z1147,Z1147⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5688,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4200 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1432,(R Z5180 u78 78),Z1432,Z1432⟩,⟨(R u109 Z2319 109),Z5865,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3037 107),(R (R Z7298 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4572,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5299,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R Z7399 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z989,Z4950,Z989,Z989⟩,⟨(R u102 Z1973 102),Z5493,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2679,(R Z6892 u30 30),Z2679,Z2679⟩,⟨Z3614,(R Z7598 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7653 u24 24) u30 30),(R u65 Z21 65)⟩,⟨Z1034,(R (R Z4978 u23 23) u87 87),Z1034,Z1034⟩,⟨Z1996,(R (R Z5542 u23 23) u87 87),Z1996,Z1996⟩,⟨(R Z2755 u38 38),(R Z6961 u92 92),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z191,Z3879,(R (R Z7841 u64 64) u128 128),Z191⟩,⟨(R u26 Z1316 26),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),Z5769,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z7191,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4300,Z512,Z512⟩,⟨(R u93 Z1514 93),Z5206,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6172 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3108 45),(R Z7327 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z773,Z4690,Z773,Z773⟩,⟨(R u43 Z1793 43),(R (R Z5336 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),Z6745,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3397,(R (R Z7443 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7682 u24 24),(R u1 Z38 1)⟩,⟨Z1095,Z5022,Z1095,Z1095⟩,⟨Z2043,(R (R Z5569 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u102 Z2780 102),(R Z7003 u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z247,Z4086,Z247,Z247⟩,⟨Z1400,(R Z5131 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2239 107),Z5786,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u26 Z2962 26),(R Z7234 u24 24),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4402 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1599 93),(R (R Z5232 u23 23) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6278 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7347 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z5409,Z1859,Z1859⟩,⟨Z2646,(R Z6776 u16 16),Z2646,Z2646⟩,⟨Z3463,(R (R Z7478 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z71 65)⟩,⟨Z1135,Z5046,Z1135,Z1135⟩,⟨(R u102 Z2076 102),(R (R Z5585 u23 23) u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2835 u87 87),(R Z7062 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4166 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1420,(R Z5160 u78 78),Z1420,Z1420⟩,⟨(R u45 Z2306 45),Z5840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u90 90),Z7276,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4496,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5275,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4931,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1889 u108 108),(R (R Z5430 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2666,(R Z6843 u92 92),Z2666,Z2666⟩,⟨Z3519,(R (R Z7560 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3837,(R Z7784 u30 30),(R u8 Z146 8)⟩,⟨Z1245,(R Z5067 u78 78),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5695,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R (R Z7169 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u26 Z465 26),Z4220,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u93 Z1494 93),(R Z5184 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z5870,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),(R Z7303 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4580,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1745,Z5304,Z1745,Z1745⟩,⟨(R u49 Z2530 49),(R Z6552 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,Z7409,Z3325,Z3325⟩⟩,⟨⟨Z997,Z4957,Z997,Z997⟩,⟨(R u102 Z1980 102),Z5502,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2688 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3618,(R (R Z7626 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R Z7657 u24 24) u30 30),(R u65 Z25 65)⟩,⟨(R Z1040 u92 92),Z4997,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2018,(R (R Z5547 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u102 Z2763 102),(R Z6971 u24 24),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R (R Z7851 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u26 Z1323 26),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2221 43),Z5773,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),Z7200,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4352,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1518 93),Z5213,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6218,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7332 u16 16) u24 24),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z809,Z4705,Z809,Z809⟩,⟨(R u107 Z1819 107),Z5353,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z6755 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R Z7448 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨Z2048,(R (R Z5573 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2795,(R (R Z7015 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z272 u38 38),Z4108,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1407 u92 92),(R Z5136 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z5800,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2966 26),Z7242,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4409 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1605,Z5251,Z1605,Z1605⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3189,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4914 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,Z5414,Z1866,Z1866⟩,⟨Z2650,(R Z6781 u24 24),Z2650,Z2650⟩,⟨Z3488,(R (R Z7488 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u1 Z100 1)⟩,⟨Z1139,Z5052,Z1139,Z1139⟩,⟨Z2081,Z5669,Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R (R Z7094 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4175 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1424 26),(R Z5164 u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2310 45),Z5850,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3009 43),Z7285,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4508,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1659,Z5281,Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R (R Z6456 u24 24) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3237,(R Z7384 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z970,Z4935,Z970,Z970⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5450,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2671,(R Z6851 u30 30),Z2671,Z2671⟩,⟨Z3569,(R Z7571 u24 24),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3860,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u8 Z159 8)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5071 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2177,Z5700,Z2177,Z2177⟩,⟨Z2878,(R Z7174 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z472,Z4231,Z472,Z472⟩,⟨(R u93 Z1498 93),(R Z5188 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2327 109),(R Z5984 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),(R (R Z7308 u16 16) u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z5308,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R Z7414 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z1004,Z4963,Z1004,Z1004⟩,⟨(R u102 Z1984 102),Z5506,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2713 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,(R (R Z7633 u24 24) u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z5012,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2025,(R (R Z5553 u23 23) u87 87),Z2025,Z2025⟩,⟨Z2771,(R Z6976 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z225 65),Z3926,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u43 Z2225 43),Z5777,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2950 26),(R Z7218 u30 30),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4376 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1560,Z5220,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7338 u16 16) u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4716,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1833,Z5377,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6765 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,(R Z7454 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R Z7702 u30 30),(R u65 Z63 65)⟩,⟨Z1125,Z5038,Z1125,Z1125⟩,⟨(R u8 Z2056 8),(R (R Z5577 u23 23) u87 87),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2815,(R (R Z7035 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z300,(R Z4128 u78 78),Z300,Z300⟩,⟨(R Z1411 u92 92),(R Z5151 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2248 43),Z5805,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7251 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4414 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1614 93),Z5256,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2505 49),(R Z6304 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3203,(R (R Z7357 u16 16) u92 92),Z3203,Z3203⟩⟩,⟨⟨Z921,(R Z4919 u78 78),Z921,Z921⟩,⟨Z1875,(R (R Z5421 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2654,(R Z6794 u24 24),Z2654,Z2654⟩,⟨Z3495,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z118 65)⟩,⟨Z1143,Z5056,Z1143,Z1143⟩,⟨(R u102 Z2089 102),Z5674,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2846,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4188 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u26 Z1428 26),(R Z5176 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2314 109),Z5858,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3028 107),(R Z7294 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5295,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2522,(R Z6476 u24 24),Z2522,Z2522⟩,⟨(R Z3258 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z4942,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1931 109),Z5478,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,(R (R Z6877 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3578,(R (R Z7587 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z175,Z3864,(R (R (R Z7796 u30 30) u64 64) u128 128),Z175⟩,⟨(R u93 Z1292 93),(R Z5078 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2200,Z5754,Z2200,Z2200⟩,⟨(R Z2887 u128 128),(R (R Z7178 u16 16) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z489,Z4240,Z489,Z489⟩,⟨(R u93 Z1503 93),(R Z5192 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3078 u64 64),(R Z7315 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z752,Z4616,Z752,Z752⟩,⟨(R u102 Z1770 102),(R (R Z5313 u23 23) u87 87),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2554 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,(R (R Z7425 u24 24) u30 30),Z3372,Z3372⟩⟩,⟨⟨Z1018,(R (R Z4969 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u102 Z1988 102),(R (R Z5523 u23 23) u87 87),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3652,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R (R Z7648 u24 24) u92 92),(R u1 Z18 1)⟩,⟨Z1027,(R (R Z4975 u23 23) u87 87),Z1027,Z1027⟩,⟨(R u102 Z1993 102),(R (R Z5529 u23 23) u87 87),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2736,(R (R Z6945 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z188 u72 72),Z3875,Z7835,(R Z188 u72 72)⟩,⟨(R u26 Z1310 26),(R Z5085 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2205 u108 108),Z5759,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2892 u128 128),(R Z7186 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4258 u23 23) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1509 93),Z5202,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2356 109),Z6152,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7322 u16 16) u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z764,Z4676,Z764,Z764⟩,⟨Z1784,(R (R Z5333 u23 23) u87 87),Z1784,Z1784⟩,⟨Z2574,(R Z6732 u16 16),Z2574,Z2574⟩,⟨Z3393,(R Z7434 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7678 u24 24),Z35⟩,⟨(R u93 Z1077 93),Z5018,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2035,(R (R Z5558 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u102 Z2777 102),(R (R Z6991 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1372,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1372,Z1372⟩,⟨(R u107 Z2236 107),Z5783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2958,(R (R Z7229 u24 24) u30 30),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4388 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R (R Z5229 u23 23) u87 87),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R Z6252 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3158,(R (R Z7343 u16 16) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4904 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1853,Z5389,Z1853,Z1853⟩,⟨Z2628,(R Z6773 u16 16),Z2628,Z2628⟩,⟨Z3458,(R Z7459 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7737 u30 30) u92 92),(R u65 Z68 65)⟩,⟨Z1132,Z5043,Z1132,Z1132⟩,⟨(R u8 Z2067 8),(R (R Z5582 u23 23) u87 87),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2827,(R Z7054 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z348 u72 72),(R Z4150 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1417 26),(R Z5156 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2299 45),Z5814,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u90 90),(R Z7261 u30 30),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z613 u108 108),Z4480,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5272,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3209,(R (R Z7365 u16 16) u30 30),Z3209,Z3209⟩⟩,⟨⟨Z932,Z4925,Z932,Z932⟩,⟨(R Z1885 u108 108),(R (R Z5427 u23 23) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2663,(R (R Z6820 u24 24) u30 30),Z2663,Z2663⟩,⟨Z3505,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1238,(R Z5063 u78 78),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5691,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7160,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4206,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R Z5181 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2320 109),Z5866,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3041 107),(R Z7299 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4573,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5300,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z6520,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R Z7401 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z991,Z4951,Z991,Z991⟩,⟨(R u102 Z1975 102),Z5494,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,⟨Z3615,(R Z7599 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R Z7654 u24 24) u30 30),(R u65 Z22 65)⟩,⟨(R Z1036 u92 92),Z4992,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2006,(R (R Z5544 u23 23) u87 87),Z2006,Z2006⟩,⟨(R Z2757 u38 38),(R Z6962 u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z192 u72 72),Z3880,(R (R Z7842 u64 64) u128 128),(R Z192 u72 72)⟩,⟨(R u26 Z1317 26),(R Z5093 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),Z5770,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R Z7192 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4312,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1515 93),Z5207,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2361 109),(R Z6186 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3111 45),(R Z7328 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨(R u43 Z1801 43),(R (R Z5337 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2587 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3399,(R (R Z7444 u30 30) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7683 u24 24),(R u1 Z39 1)⟩,⟨Z1101,Z5023,Z1101,Z1101⟩,⟨Z2044,(R (R Z5570 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2782,(R Z7005 u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z249 8),Z4088,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1401,(R Z5132 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z5787,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2963,(R Z7236 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z559,(R (R Z4404 u23 23) u87 87),Z559,Z559⟩,⟨(R u93 Z1601 93),(R (R Z5233 u23 23) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2476,(R Z6280 u16 16),Z2476,Z2476⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7348 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,Z5410,Z1860,Z1860⟩,⟨Z2647,(R Z6777 u16 16),Z2647,Z2647⟩,⟨Z3464,(R (R Z7482 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R (R (R Z7747 u64 64) u92 92) u128 128),Z88⟩,⟨Z1136,Z5048,Z1136,Z1136⟩,⟨(R u102 Z2077 102),(R (R Z5586 u23 23) u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2836 u87 87),(R Z7064 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4168 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1421,(R Z5161 u78 78),Z1421,Z1421⟩,⟨(R u45 Z2307 45),Z5841,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2998 u90 90),(R (R Z7277 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4500,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5276,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6450 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3234 u64 64),(R Z7379 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z4932,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1890,Z5445,Z1890,Z1890⟩,⟨Z2667,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2667,Z2667⟩,⟨Z3521,(R Z7567 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3854,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u8 Z148 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5068 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2155,Z5696,Z2155,Z2155⟩,⟨Z2872,(R (R Z7171 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u26 Z469 26),Z4226,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u93 Z1495 93),(R Z5185 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z5871,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,(R Z7305 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z724,Z4582,Z724,Z724⟩,⟨Z1746,Z5305,Z1746,Z1746⟩,⟨(R u49 Z2531 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3327,(R (R Z7410 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z998,Z4959,Z998,Z998⟩,⟨(R u102 Z1981 102),Z5503,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2694 49),(R Z6917 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3619,(R (R Z7629 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7658 u24 24) u30 30),(R u65 Z26 65)⟩,⟨(R Z1041 u92 92),Z4999,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2020,(R (R Z5548 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u102 Z2768 102),(R (R Z6972 u24 24) u92 92),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R (R Z7852 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u26 Z1327 26),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2222 43),Z5774,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z7201 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4373 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u93 Z1547 93),Z5215,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6220,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7333 u16 16) u24 24) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z810,Z4706,Z810,Z810⟩,⟨(R u107 Z1827 107),Z5358,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),Z6758,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R Z7449 u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7691 u92 92),(R u1 Z44 1)⟩,⟨Z1122,Z5027,Z1122,Z1122⟩,⟨Z2049,(R (R Z5574 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2801,Z7024,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z283 102),Z4116,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1408 u92 92),(R Z5137 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),Z5801,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,Z7246,Z2973,Z2973⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4410 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1608,Z5252,Z1608,Z1608⟩,⟨(R (R Z2486 u108 108) u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3191,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3191,Z3191⟩⟩,⟨⟨Z883,(R Z4915 u78 78),Z883,Z883⟩,⟨Z1867,Z5415,Z1867,Z1867⟩,⟨Z2651,(R Z6783 u92 92),Z2651,Z2651⟩,⟨Z3489,(R (R Z7502 u24 24) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨Z1140,Z5053,Z1140,Z1140⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨Z2840,(R (R Z7106 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4176 u78 78),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u26 Z1425 26),(R Z5172 u78 78),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2311 45),Z5854,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R (R Z7291 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4510,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1665,Z5282,Z1665,Z1665⟩,⟨(R u113 Z2518 113),(R (R Z6458 u24 24) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3248,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z971,Z4936,Z971,Z971⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5451,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2672,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2672,Z2672⟩,⟨Z3570,(R Z7574 u24 24),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3861,(R Z7791 u30 30),(R u8 Z160 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5072 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2178,Z5701,Z2178,Z2178⟩,⟨Z2879,(R Z7175 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u26 Z475 26),Z4232,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1499 93),(R Z5189 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),(R Z5989 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3074 u64 64),(R Z7309 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4600,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1756 u38 38),Z5309,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2551 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R (R Z7422 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1005,Z4964,Z1005,Z1005⟩,⟨(R u102 Z1985 102),Z5507,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2714 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,(R (R Z7634 u24 24) u30 30),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7673 u24 24),(R u65 Z30 65)⟩,⟨(R Z1065 u23 23),Z5014,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2028,(R (R Z5554 u23 23) u87 87),Z2028,Z2028⟩,⟨(R u102 Z2772 102),(R Z6977 u24 24),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3934,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z5778,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,Z7223,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4381 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5221,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7339 u16 16) u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4718,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1837,Z5378,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z6766 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,(R Z7455 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1126,Z5039,Z1126,Z1126⟩,⟨Z2057,(R (R Z5578 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2816,(R (R Z7036 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1412,(R Z5152 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2249 43),Z5806,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2984,(R Z7253 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z592,(R (R Z4416 u23 23) u87 87),Z592,Z592⟩,⟨Z1617,Z5257,Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R Z6310 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3205 u128 128),(R (R Z7358 u16 16) u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z922,(R Z4920 u78 78),Z922,Z922⟩,⟨Z1876,(R (R Z5422 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2659,(R Z6796 u92 92),Z2659,Z2659⟩,⟨Z3496,(R (R Z7522 u30 30) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1144,(R Z5057 u78 78),Z1144,Z1144⟩,⟨Z2092,Z5675,Z2092,Z2092⟩,⟨Z2852,(R Z7132 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨(R u26 Z1429 26),(R Z5177 u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2315 109),Z5860,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3031 107),(R (R Z7295 u16 16) u24 24),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4561,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5296,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),(R Z6486 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z4947,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1936 109),Z5479,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2676,(R (R Z6882 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3585,(R (R Z7588 u30 30) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z176,Z3866,(R (R Z7811 u64 64) u128 128),Z176⟩,⟨(R u93 Z1293 93),(R Z5079 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2201,Z5755,Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R (R Z7179 u16 16) u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z500,Z4246,Z500,Z500⟩,⟨(R u93 Z1504 93),(R (R Z5194 u23 23) u87 87),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2333 45),Z6044,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3080,(R Z7316 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z753,Z4617,Z753,Z753⟩,⟨Z1771,Z5324,Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R Z7429 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z1019,(R (R Z4970 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u102 Z1989 102),(R (R Z5525 u23 23) u87 87),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2725 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3653,(R (R (R Z7643 u24 24) u30 30) u92 92),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39484 ok39484)
